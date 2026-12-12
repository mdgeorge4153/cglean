module

public import CGLean.Classes.Region
public import CGLean.Geometry.Segment

/-!
# Convex polygons and their unions

A convex polygon is a list of vertices in counterclockwise order. A point's
location in it is read off from its orientation with each edge, which is both
the definition and the algorithm. A union of convex polygons is kept as the
list of pieces ("lazy"): a point's location in it combines its locations in
the pieces by `union_spec`.

The closest point to `p` not inside a union is either `p` itself, the closest
point to `p` on some edge, a vertex of some piece, or a point where two edges
cross: whichever of those is nearest among those not inside. This is written to
be simple rather than fast; every query tries every candidate.

Nothing here is proved yet; see `notes/point-location.md`.
-/

@[expose] public section

namespace CGLean

variable {k : Type} [Field k] [LinearOrder k] [OrientationOps (Point k)]

/-! ## Convex polygons -/

/-- A convex polygon, given by its vertices in counterclockwise order. It is
meant to have at least three vertices and to be strictly convex
(`ConvexPolygon.isValid`), but nothing enforces this. -/
structure ConvexPolygon (k : Type) where
  vertices : List (Point k)

namespace ConvexPolygon

/-- The edges, each from a vertex to the next, counterclockwise. -/
def edges (P : ConvexPolygon k) : List (Point k × Point k) :=
  P.vertices.zip (P.vertices.rotateLeft 1)

/-- Whether `P` has at least three vertices, and every vertex is strictly
counterclockwise of every edge it is not on. -/
def isValid (P : ConvexPolygon k) : Bool :=
  let n := P.vertices.length
  -- an edge's own endpoints are collinear with it, so the rest must all be `.ccw`
  n ≥ 3 && P.edges.all fun (u, v) =>
    (P.vertices.filter fun w => orientation u v w == .ccw).length == n - 2

/-- Where `p` is: inside if it is strictly to the left of every edge, outside if
it is strictly to the right of some edge, and otherwise on the boundary. -/
def locate (P : ConvexPolygon k) (p : Point k) : Location :=
  go P.edges .inside
where
  go : List (Point k × Point k) → Location → Location
    | [], loc => loc
    | (u, v) :: es, loc =>
      match orientation u v p with
      | .cw => .outside
      | .collinear => go es .boundary
      | .ccw => go es loc

def map {l : Type} (f : k → l) (P : ConvexPolygon k) : ConvexPolygon l :=
  ⟨P.vertices.map fun p => toLex (f p.x, f p.y)⟩

end ConvexPolygon

/-! ## Unions of convex polygons -/

/-- The union of a list of convex polygons, kept as the list. -/
structure ConvexUnion (k : Type) where
  pieces : List (ConvexPolygon k)

namespace ConvexUnion

/-- Where `p` is, combining its location in each piece by `union_spec`. -/
def locate (r : ConvexUnion k) (p : Point k) : Location :=
  go r.pieces .outside
where
  go : List (ConvexPolygon k) → Location → Location
    | [], loc => loc
    | P :: Ps, loc =>
      match P.locate p with
      | .inside => .inside
      | l => go Ps (union_spec loc l)

/-- The edges of all the pieces. -/
def edges (r : ConvexUnion k) : List (Point k × Point k) :=
  r.pieces.flatMap ConvexPolygon.edges

/-- The candidates for the closest point to `p` not inside `r`: `p` itself, the
closest point to `p` on each edge, each vertex, and each point where two edges
cross. -/
def candidates (r : ConvexUnion k) (p : Point k) : List (Point k) :=
  let feet := r.edges.map fun (u, v) => closestOnSegment u v p
  let vertices := r.pieces.flatMap ConvexPolygon.vertices
  let crossings := r.edges.flatMap fun (a, b) => r.edges.filterMap fun (c, d) =>
    crossing? a b c d
  p :: feet ++ vertices ++ crossings

/-- The point nearest to `p` that is not inside `r`: the nearest of the
candidates that are not inside. When `p` is not inside, that is `p` itself. -/
def closestNotInside (r : ConvexUnion k) (p : Point k) : Point k :=
  let nearer (q q' : Point k) := if Point.dist2 q' p < Point.dist2 q p then q' else q
  match (r.candidates p).filter (r.locate · != .inside) with
  | q :: qs => qs.foldl nearer q
  | [] => p

def map {l : Type} (f : k → l) (r : ConvexUnion k) : ConvexUnion l :=
  ⟨r.pieces.map (·.map f)⟩

end ConvexUnion

end CGLean
