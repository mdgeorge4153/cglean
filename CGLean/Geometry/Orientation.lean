module

public import CGLean.Geometry.Point2D
public import CGLean.Classes.OrientationSystem
public import Mathlib.Basic.Sign.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Orientation system for points

Points with coordinates in an ordered ring form an `OrientationSystem`, the
orientation of a triple being the sign of a determinant. Since the sign is
three-valued, collinearity is reported rather than excluded, and no
general-position assumption appears anywhere below.

Two polynomial identities carry all the work, and each axiom is a law of
`SignType.sign` applied to one of them. Interiority comes from the signed areas about
a fourth point summing to the whole, together with closure of the non-negative
elements under addition; transitivity from the three-term Plücker relation,
together with the sign of a product. Cyclic symmetry
and antisymmetry are the identities themselves, under `sign_neg`.
-/

open SignType (sign)

variable {k : Type} [CommRing k]

@[expose] public section

namespace CGLean

/--
The cross product of (q - p) and (r - p), which gives the signed area of the
parallelogram, with the sign determined by the orientation. Note that this is
twice the area of the triangle `p q r`.

It is the determinant of the matrix `(px, py, 1; qx, qy, 1; rx, ry, 1)`, which
is why it is called `det`.
-/
def det (p q r : Point k) : k :=
  (q.x - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x)

/-- The orientation with sign `s`, positive being counterclockwise. -/
def OrientationType.ofSign : SignType → OrientationType
  | .pos => .ccw
  | .zero => .collinear
  | .neg => .cw

/-! ## The identities -/

/-- The determinant depends on the cyclic order of its arguments only. -/
theorem det_cyclic (p q r : Point k) : det q r p = det p q r := by
  simp only [det, Point.x, Point.y]; ring

/-- Exchanging the two points seen from the pivot negates the determinant. -/
theorem det_swap (p q r : Point k) : det p r q = -det p q r := by
  simp only [det, Point.x, Point.y]; ring

/-- The three triangles on `t` and an edge of `p q r` have signed areas summing
to that of `p q r`, for any `t` whatsoever. -/
theorem det_sum (p q r t : Point k) :
    det p q r = det t q r + det p t r + det p q t := by
  simp only [det, Point.x, Point.y]; ring

/-- The three-term Plücker relation among the determinants at a common pivot
`t`. Read with `s` fixed, it expresses `det t p r` in terms of the steps
`p → q` and `q → r`. -/
theorem det_plucker (p q r s t : Point k) :
    det t p r * det t s q = det t s p * det t q r + det t p q * det t s r := by
  simp only [det, Point.x, Point.y]; ring

/-! ## Computing orientation from determinant -/

@[simp] theorem OrientationType.ofSign_neg (s : SignType) : ofSign (-s) = -ofSign s := by
  cases s <;> rfl

@[simp] theorem OrientationType.ofSign_eq_ccw {s : SignType} : ofSign s = .ccw ↔ s = .pos := by
  cases s <;> decide

@[simp] theorem OrientationType.ofSign_eq_cw {s : SignType} : ofSign s = .cw ↔ s = .neg := by
  cases s <;> decide

variable [LinearOrder k] [IsStrictOrderedRing k]

open OrientationType in
instance : OrientationSystem (Point k) where
  orientation p q r := ofSign (sign (det p q r))
  cyclic p q r := by rw [det_cyclic]
  swap p q r := by rw [det_swap, Left.sign_neg, ofSign_neg]

  interiority {p q r t} h₁ h₂ h₃ := by
    simp [sign_eq_neg_one_iff] at *
    grind [det_sum, det_cyclic]

  transitivity {p q r s t} hp hq hr hpq hqr := by
    simp [sign_eq_neg_one_iff, sign_eq_one_iff] at *
    have : 0 ≤ det t p r * det t q s := by
      -- det t p r * det t s q = det t s p * det t q r + det t p q * det t s r := by
      rw [det_plucker]
      rw [← det_cyclic] at hpq hr
      rw [det_swap, det_cyclic] at hp hqr
      nlinarith
    rw [det_swap, det_cyclic] at ⊢ hq
    nlinarith

/-! ## The three values, on concrete points

The degenerate cases are the reason an orientation is not a `Prop`: a collinear
triple is reported rather than excluded, and so is a repeated point. -/

example : orientation (toLex (0, 0) : Point Int) (toLex (1, 0)) (toLex (0, 1)) = .ccw := by decide
example : orientation (toLex (0, 0) : Point Int) (toLex (0, 1)) (toLex (1, 0)) = .cw := by decide
example : orientation (toLex (0, 0) : Point Int) (toLex (1, 1)) (toLex (2, 2)) = .collinear := by decide
example : orientation (toLex (5, 5) : Point Int) (toLex (5, 5)) (toLex (1, 2)) = .collinear := by decide

end CGLean
