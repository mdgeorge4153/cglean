module

public import CGLean.Geometry.Orientation
public import Mathlib.Algebra.Field.Defs

/-!
# Closest points and crossings of segments

Constructions on segments that closest-point queries need: squared distance,
the point of a segment closest to a given point, and the point where two
segments cross. Everything stays in the field, with no square roots.
-/

@[expose] public section

namespace CGLean

variable {k : Type} [Field k] [LinearOrder k] [OrientationOps (Point k)]

/-- The squared distance between `p` and `q`. -/
def Point.dist2 (p q : Point k) : k :=
  (p.x - q.x) * (p.x - q.x) + (p.y - q.y) * (p.y - q.y)

/-- The point of the segment `uv` closest to `p`: `u + t (v - u)`, with `t` the
parameter of `p`'s projection onto the line `uv`, clamped to `[0, 1]`.
Requires `u ≠ v`. -/
def closestOnSegment (u v p : Point k) : Point k :=
  let dx := v.x - u.x
  let dy := v.y - u.y
  let t := ((p.x - u.x) * dx + (p.y - u.y) * dy) / (dx * dx + dy * dy)
  let t := max 0 (min 1 t)
  toLex (u.x + t * dx, u.y + t * dy)

/-- The point where the segments `ab` and `cd` cross, if each separates the
endpoints of the other strictly. Segments that only touch, or that overlap
along a line, have no crossing: the points they share include an endpoint. -/
def crossing? (a b c d : Point k) : Option (Point k) :=
  let opposite (o₁ o₂ : OrientationType) :=
    (o₁ == .ccw && o₂ == .cw) || (o₁ == .cw && o₂ == .ccw)
  if opposite (orientation a b c) (orientation a b d) &&
      opposite (orientation c d a) (orientation c d b) then
    -- `det c d ·` is affine, and vanishes on the line `cd` at `a + t (b - a)`.
    let α := det c d a
    let t := α / (α - det c d b)
    some (toLex (a.x + t * (b.x - a.x), a.y + t * (b.y - a.y)))
  else none

end CGLean
