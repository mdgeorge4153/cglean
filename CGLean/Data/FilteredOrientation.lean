import CGLean.Data.Filtered
import CGLean.Data.FloatInterval
import CGLean.Geometry.Orientation

/-!
# Orientation of filtered points, without allocating (experiment)

**EXPERIMENT.** The generic `orientation` on `Point (Filtered A)` builds `det`
from `Filtered` operations, each of which allocates a new value, a thunk, a
closure and an interval. Here `orientation` reads the six coordinates' float
intervals, computes the interval of `det` in local `Float`s, and returns its
sign if that decides it. Only otherwise does it compute `det` exactly, from the
coordinates' exact values.

`filteredOrientation` is defined as the generic orientation, so the instance
below is definitionally the generic one, and proofs are unaffected. The fast
version is its `implemented_by`, which reads intervals out of the quotient with
`Quot.unquot`; nothing checks that it agrees. A real version would lift through
the quotient with a proof instead.
-/

namespace CGLean

open FloatInterval

variable {A : Type} [CommRing A] [LinearOrder A] [ApproxStrategy A FloatInterval]

/-- The product of `[al, ah]` and `[bl, bh]`, pushed out by a step. A pair, to
check whether the compiler removes it. -/
@[inline] def mulRange (al ah bl bh : Float) : Float × Float :=
  let a := al * bl; let b := al * bh; let c := ah * bl; let d := ah * bh
  (nextDown (min (min a b) (min c d)), nextUp (max (max a b) (max c d)))

/-- The interval of `x`'s representative. -/
unsafe def rangeOf (x : Filtered A) : FloatInterval := (Quot.unquot x).range

unsafe def filteredOrientationImpl (p q r : Point (Filtered A)) : OrientationType :=
  let px := rangeOf p.x; let py := rangeOf p.y
  let qx := rangeOf q.x; let qy := rangeOf q.y
  let rx := rangeOf r.x; let ry := rangeOf r.y
  -- `q - p` and `r - p`
  let axl := nextDown (qx.lo - px.hi); let axh := nextUp (qx.hi - px.lo)
  let ayl := nextDown (qy.lo - py.hi); let ayh := nextUp (qy.hi - py.lo)
  let bxl := nextDown (rx.lo - px.hi); let bxh := nextUp (rx.hi - px.lo)
  let byl := nextDown (ry.lo - py.hi); let byh := nextUp (ry.hi - py.lo)
  -- `det = ax * by - ay * bx`
  let (ml, mh) := mulRange axl axh byl byh
  let (nl, nh) := mulRange ayl ayh bxl bxh
  let dl := nextDown (ml - nh); let dh := nextUp (mh - nl)
  if 0 < dl then .ccw
  else if dh < 0 then .cw
  else
    let get (s : Point (Filtered A)) : Point A := toLex (s.x.get, s.y.get)
    .ofSign (SignType.sign (det (get p) (get q) (get r)))

/-- The orientation of `p q r`; see `filteredOrientationImpl`. -/
@[implemented_by filteredOrientationImpl]
def filteredOrientation (p q r : Point (Filtered A)) : OrientationType :=
  .ofSign (SignType.sign (det p q r))

/-- Filtered points use `filteredOrientation`. -/
instance (priority := high) instOrientationOpsFiltered : OrientationOps (Point (Filtered A)) where
  orientation := filteredOrientation

end CGLean
