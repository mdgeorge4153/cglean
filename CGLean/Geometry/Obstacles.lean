module

public import CGLean.Geometry.Sweep

/-!
# Fast queries against a fixed union of convex polygons

`Obstacles` precomputes two structures from the arrangement of a union's
boundary (`ConvexUnion.toArrangement`), so that the queries a drag makes on every
mouse event are fast:

- **Slabs, for point location.** The plane is cut at every vertex into slabs,
  between consecutive vertices in the lexicographic order (vertical slabs,
  sheared infinitesimally). The edges crossing each slab are sorted from bottom
  to top. Locating a point is two binary searches: for its slab, then for the
  edge just below it, whose flag says whether the point is inside.
- **A tree of bounding boxes, for the nearest boundary point.** Every edge of
  the arrangement is on the boundary, so the nearest point to `p` that is not
  inside, when `p` is inside, is the nearest point on any edge. The tree splits
  the edges in halves, and a search skips any box farther than the best point
  found so far.

Both are exact: they compare squared distances and orientations, with no square
roots. Building them takes time quadratic in the arrangement; it only changes
when the obstacles do. Nothing here is proved yet; `tests/SweepTest.lean`
compares the queries with the lazy union's.
-/

@[expose] public section

namespace CGLean

variable {k : Type} [Field k] [LinearOrder k] [OrientationOps (Point k)]

/-- The least `i` in `[lo, hi)` for which `f i` holds, or `hi` if there is none.
`f` must be false and then true. -/
def lowerBound (f : Nat → Bool) (lo hi : Nat) : Nat :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    if f mid then lowerBound f lo mid else lowerBound f (mid + 1) hi
  else lo
termination_by hi - lo

/-! ## Slabs -/

/-- An edge from `source` to `edge.target`, as the arrangement stores it. -/
abbrev SourcedEdge (k : Type) := Point k × Edge k

/-- Whether `e₁` is below `e₂`, for edges crossing a common slab that don't cross
each other. Each is compared with an endpoint of the other inside its span. -/
def below (e₁ e₂ : SourcedEdge k) : Bool :=
  let ((s₁, ⟨t₁, _, _⟩), (s₂, ⟨t₂, _, _⟩)) := (e₁, e₂)
  -- a point is below an edge `s → t` exactly when it is to the edge's left
  if t₂ < t₁ then orientation s₂ t₂ t₁ == .ccw
  else if t₁ < t₂ then orientation s₁ t₁ t₂ == .cw
  else if s₁ ≤ s₂ then orientation s₂ t₂ s₁ == .ccw
  else orientation s₁ t₁ s₂ == .cw

/-- Point location by slabs. -/
structure Slabs (k : Type) [LinearOrder k] where
  /-- The vertices, smallest first. -/
  vertices : Array (Point k)
  /-- For each `i`, the edges crossing the slab between `vertices[i]` and
  `vertices[i + 1]`, from bottom to top. -/
  slabs : Array (Array (SourcedEdge k))

def Slabs.ofArrangement (r : Arrangement k) : Slabs k :=
  let vertices := r.edges.keys.toArray
  let edges := r.edges.toList.flatMap fun (s, es) => es.map (s, ·)
  let slab (lo hi : Point k) : Array (SourcedEdge k) :=
    ((edges.filter fun (s, e) => e.target ≤ lo && hi ≤ s).mergeSort fun a b =>
      !below b a).toArray
  ⟨vertices, (vertices.zip (vertices.extract 1)).map fun (lo, hi) => slab lo hi⟩

def Slabs.locate (t : Slabs k) (p : Point k) : Location :=
  let n := t.vertices.size
  let i := lowerBound (fun i => t.vertices[i]?.all (p ≤ ·)) 0 n
  if t.vertices[i]? == some p then .boundary
  else if i == 0 || i == n then .outside
  else
    -- `vertices[i - 1] < p < vertices[i]`
    let slab := t.slabs[i - 1]?.getD #[]
    -- the first edge that is not below `p`
    let j := lowerBound (fun j => slab[j]?.all fun (s, e) => orientation s e.target p != .cw)
      0 slab.size
    if slab[j]?.any fun (s, e) => orientation s e.target p == .collinear then .boundary
    else
      -- `p` is above the edge below it, so on its right, facing from source to target
      match j with
      | 0 => .outside
      | j + 1 => if slab[j]?.any (·.2.right_in) then .inside else .outside

/-! ## Nearest points on segments -/

/-- Segments, in a tree of bounding boxes. Every node stores its box, leaves
included: computing a vertical or horizontal segment's box compares equal
coordinates, which intervals can't decide, so it is done once, when building. -/
inductive SegmentTree (k : Type)
  | leaf (x₀ y₀ x₁ y₁ : k) (a b : Point k)
  | node (x₀ y₀ x₁ y₁ : k) (l r : SegmentTree k)

namespace SegmentTree

/-- The box around `t`: its least and greatest coordinates. -/
def box : SegmentTree k → k × k × k × k
  | leaf x₀ y₀ x₁ y₁ _ _ | node x₀ y₀ x₁ y₁ _ _ => (x₀, y₀, x₁, y₁)

/-- The squared distance from `p` to the box around `t`. -/
def boxDist2 (t : SegmentTree k) (p : Point k) : k :=
  let (x₀, y₀, x₁, y₁) := t.box
  let dx := max 0 (max (x₀ - p.x) (p.x - x₁))
  let dy := max 0 (max (y₀ - p.y) (p.y - y₁))
  dx * dx + dy * dy

/-- A tree of `segs`, split in halves along the longer side of their box;
`none` if there are none. -/
def build : Nat → List (Point k × Point k) → Option (SegmentTree k)
  | _, [] => none
  | _, [(a, b)] => some (leaf (min a.x b.x) (min a.y b.y) (max a.x b.x) (max a.y b.y) a b)
  | 0, _ => none
  | fuel + 1, segs =>
    let xs := segs.flatMap fun (a, b) => [a.x, b.x]
    let ys := segs.flatMap fun (a, b) => [a.y, b.y]
    let lo (l : List k) := l.foldl min (l.headD 0)
    let hi (l : List k) := l.foldl max (l.headD 0)
    let (x₀, y₀, x₁, y₁) := (lo xs, lo ys, hi xs, hi ys)
    -- twice the midpoint's coordinate along the longer side
    let key (s : Point k × Point k) :=
      if y₁ - y₀ ≤ x₁ - x₀ then s.1.x + s.2.x else s.1.y + s.2.y
    let sorted := segs.mergeSort fun s t => key s ≤ key t
    let (l, r) := sorted.splitAt (sorted.length / 2)
    match build fuel l, build fuel r with
    | some l, some r => some (node x₀ y₀ x₁ y₁ l r)
    | l, r => l <|> r

/-- The nearest point to `p` on any segment of `t`, with its squared distance,
or `best` if none is nearer. -/
def nearest (p : Point k) (best : Option (k × Point k)) : SegmentTree k → Option (k × Point k)
  | leaf _ _ _ _ a b =>
    let q := closestOnSegment a b p
    let d := Point.dist2 q p
    match best with
    | some (d', _) => if d < d' then some (d, q) else best
    | none => some (d, q)
  | t@(node _ _ _ _ l r) =>
    if best.any fun (d, _) => d ≤ t.boxDist2 p then best
    else if l.boxDist2 p ≤ r.boxDist2 p then nearest p (nearest p best l) r
    else nearest p (nearest p best r) l

end SegmentTree

/-! ## Obstacles -/

/-- A union of convex polygons, prepared for queries. -/
structure Obstacles (k : Type) [LinearOrder k] where
  slabs : Slabs k
  /-- The edges of the boundary, and any vertices with no edges. -/
  boundary : Option (SegmentTree k)

def Obstacles.ofUnion (u : ConvexUnion k) : Obstacles k :=
  let r := u.toArrangement
  let edges := r.edges.toList.flatMap fun (s, es) => es.map fun e => (s, e.target)
  let targets := edges.map (·.2)
  let isolated := r.edges.toList.filterMap fun (v, es) =>
    if es.isEmpty && !targets.contains v then some (v, v) else none
  let segs := edges ++ isolated
  ⟨.ofArrangement r, SegmentTree.build segs.length segs⟩

def Obstacles.locate (o : Obstacles k) (p : Point k) : Location := o.slabs.locate p

/-- The point nearest to `p` that is not inside: `p` itself, unless it is inside,
and then the nearest point of the boundary. -/
def Obstacles.closestNotInside (o : Obstacles k) (p : Point k) : Point k :=
  match o.locate p, o.boundary with
  | .inside, some t => ((t.nearest p none).map Prod.snd).getD p
  | _, _ => p

end CGLean
