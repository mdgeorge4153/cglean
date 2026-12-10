module

public import CGLean.Geometry.Arrangement
public import CGLean.Geometry.ConvexPolygon

/-!
# The union of convex polygons, by a sweep line

`ConvexUnion.toArrangement` turns a lazy union of convex pieces into an
`Arrangement`: its vertices and edges, with each edge's sides marked inside or
outside. It overlays all the pieces' edges with a sweep line, splitting edges
where they cross or overlap, and then drops what lies inside the union.

The sweep goes from right to left, the largest point first in the
lexicographic order of `Point`, and an edge is stored at its larger endpoint,
its source. The state is
- `events`: the points still to visit, largest first, each with the edges
  known to leave it;
- `status`: the edges crossing the sweep line, from top to bottom, each with
  the point it leaves from;
- `output`: the finished edges, to the right of the sweep line.

At each event `p`, the edges of the status that pass through `p` are cut
there. Their pieces to the right of `p` are finished; their pieces to the left
leave `p`, along with `p`'s own edges. Collinear edges leaving `p` are combined
as far as the shortest goes, and the rest requeued at its end. Wherever
edges become neighbours in the status, a crossing between them is queued as an
event. Touching edges need no such check: where one edge touches another, it
has a vertex, which is an event already.

Nothing here is proved yet; the test in `tests/SweepTest.lean` compares the
result with the lazy union.
-/

@[expose] public section

namespace CGLean

variable {k : Type} [Field k] [LinearOrder k]

namespace Sweep

/-- Edges leaving `p` towards smaller points, sorted from top to bottom. -/
def sortEdges (p : Point k) (es : List (Edge k)) : List (Edge k) :=
  es.mergeSort fun a b => orientation p a.target b.target != .cw

/-- Combines the collinear edges among `es`, which `sortEdges p` has sorted, into
one edge each, as far as the shortest of them goes, with the flags of all of
them. Also returns the rest of each longer edge, as an edge from that point. -/
def combine (p : Point k) (es : List (Edge k)) :
    List (Edge k) × List (Point k × Edge k) :=
  let groups := es.splitBy fun a b => orientation p a.target b.target == .collinear
  groups.foldr (init := ([], [])) fun g (out, extras) =>
    match g with
    | [] => (out, extras)
    | e :: es =>
      let near := es.foldl (fun t e => max t e.target) e.target
      let edge : Edge k := ⟨near, g.any (·.left_in), g.any (·.right_in)⟩
      let rest := (g.filter fun e => e.target < near).map fun e => (near, e)
      (edge :: out, rest ++ extras)

/-- Adds the edges `es` leaving `p` to the events, which are sorted largest
first. -/
def insertEvent (p : Point k) (es : List (Edge k)) :
    List (Point k × List (Edge k)) → List (Point k × List (Edge k))
  | [] => [(p, es)]
  | (q, fs) :: rest =>
    match compare p q with
    | .gt => (p, es) :: (q, fs) :: rest
    | .eq => (q, fs ++ es) :: rest
    | .lt => (q, fs) :: insertEvent p es rest

structure State (k : Type) where
  events   : List (Point k × List (Edge k))
  status   : List (Point k × Edge k)
  output   : List (Point k × Edge k)
  -- the events visited, smallest first
  vertices : List (Point k)

/-- The crossing of two edges of the status, if they cross. -/
def crossingOf : Option (Point k × Edge k) → Option (Point k × Edge k) → Option (Point k)
  | some (s₁, e₁), some (s₂, e₂) => crossing? s₁ e₁.target s₂ e₂.target
  | _, _ => none

/-- Visits the event `p`, with the edges `own` known to leave it. -/
def step (st : State k) (p : Point k) (own : List (Edge k)) : State k :=
  -- an edge `s → t` of the status is above `p` if `p` is to its left
  let (above, rest) := st.status.span fun (s, e) => orientation s e.target p == .ccw
  let (through, below) := rest.span fun (s, e) => orientation s e.target p == .collinear
  let finished := through.map fun (s, e) => (s, { e with target := p })
  let continuing := (through.filter fun (_, e) => e.target < p).map Prod.snd
  let (out, extras) := combine p (sortEdges p (own ++ continuing))
  let events := extras.foldl (fun ev (q, e) => insertEvent q [e] ev) st.events
  let outgoing := out.map (p, ·)
  let neighbours :=
    if outgoing.isEmpty then [(above.getLast?, below.head?)]
    else [(above.getLast?, outgoing.head?), (outgoing.getLast?, below.head?)]
  let events := neighbours.foldl (init := events) fun ev (a, b) =>
    match crossingOf a b with
    | some x => insertEvent x [] ev
    | none => ev
  { events, status := above ++ outgoing ++ below, output := finished ++ st.output,
    vertices := p :: st.vertices }

/-- Visits events until there are none left, or `fuel` runs out. -/
def run : Nat → State k → State k
  | 0, st => st
  | n + 1, st =>
    match st.events with
    | [] => st
    | (p, own) :: rest => run n (step { st with events := rest } p own)

/-- The events a union of convex polygons starts with: each vertex, with each
polygon edge stored at its larger endpoint. Polygons are counterclockwise, so
their insides are to the left of each edge as it is traversed. -/
def initialEvents (u : ConvexUnion k) : List (Point k × List (Edge k)) :=
  let vertices := u.pieces.flatMap (·.vertices)
  let events := vertices.foldl (fun ev v => insertEvent v [] ev) []
  u.edges.foldl (init := events) fun ev (a, b) =>
    if b < a then insertEvent a [⟨b, true, false⟩] ev
    else insertEvent b [⟨a, false, true⟩] ev

end Sweep

/-- The overlay of all the pieces' edges: every vertex and every crossing, with
each edge cut at every vertex and crossing on it, and overlapping edges
combined. -/
def ConvexUnion.overlay (u : ConvexUnion k) : Sweep.State k :=
  let events := Sweep.initialEvents u
  -- every event is a vertex or a crossing of two edges
  let fuel := events.length + u.edges.length * u.edges.length + 1
  Sweep.run fuel ⟨events, [], [], []⟩

/-- The arrangement of the boundary of `u`: the overlay, without the vertices
and edges inside `u`. -/
def ConvexUnion.toArrangement (u : ConvexUnion k) : Arrangement k :=
  let st := u.overlay
  let notInside (p : Point k) := u.locate p != .inside
  let mid (s t : Point k) : Point k := toLex ((s.x + t.x) / 2, (s.y + t.y) / 2)
  let edgesAt (v : Point k) := Sweep.sortEdges v <|
    (st.output.filter fun (s, _) => s == v).map Prod.snd
  ⟨(st.vertices.filter notInside).map fun v =>
    (v, (edgesAt v).filter fun e => notInside (mid v e.target))⟩

end CGLean

variable {k : Type} [Field k] [LinearOrder k]

open CGLean in
/-- Where `p` is, by counting the edges crossed by a ray straight down from it.
Only edges with inside on one side and outside on the other count. A ray tilted
by an infinitesimal shear, as the lexicographic order is, passes through no
vertex but `p`; so an edge counts when its endpoints are on either side of `p`
in that order, and `p` is above it. -/
def Arrangement.locate (r : Arrangement k) (p : Point k) : Location :=
  let spanning := r.edges.flatMap fun (s, es) =>
    (es.filter fun e => e.target < p && p < s).map (s, ·)
  if r.edges.any (·.1 == p) ||
      spanning.any fun (s, e) => orientation s e.target p == .collinear then .boundary
  else
    let crossed := spanning.filter fun (s, e) =>
      orientation s e.target p == .cw && e.left_in != e.right_in
    if crossed.length % 2 == 1 then .inside else .outside
