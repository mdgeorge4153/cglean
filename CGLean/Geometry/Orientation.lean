module

public import CGLean.Geometry.Point2D
public import CGLean.Classes.OrientationSystem
public import Mathlib.Basic.Sign.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Orientation system for points

We define an orientation on `Point k` in the usual way, and prove that it
satisfies the `OrientationSystem` axioms.
-/

open SignType (sign)

variable {k : Type} [CommRing k]

@[expose] public section

namespace CGLean

/--
The cross product of `q - p` and `r - p`: the signed area of the parallelogram
they span, positive when `p → q → r` turns counterclockwise. It is twice the
signed area of the triangle `pqr`.

It is also the determinant of the matrix `(px, py, 1; qx, qy, 1; rx, ry, 1)`,
which is why it is called `det`.
-/
def det (p q r : Point k) : k :=
  (q.x - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x)

/-- The orientation with sign `s`, positive being counterclockwise. -/
def OrientationType.ofSign : SignType → OrientationType
  | .pos => .ccw
  | .zero => .collinear
  | .neg => .cw

section Ops

variable [LinearOrder k]

/-- The orientation of `p q r` is the sign of `det p q r`. -/
instance : OrientationOps (Point k) where
  orientation p q r := .ofSign (sign (det p q r))

theorem orientation_eq_sign_det (p q r : Point k) :
    orientation p q r = .ofSign (sign (det p q r)) := rfl

end Ops

/-! ## The three values, on concrete points

The degenerate cases are the reason an orientation is not a `Prop`: a collinear
triple is reported rather than excluded, and so is a repeated point. -/

example : orientation (toLex (0, 0) : Point Int) (toLex (1, 0)) (toLex (0, 1)) = .ccw := by decide
example : orientation (toLex (0, 0) : Point Int) (toLex (0, 1)) (toLex (1, 0)) = .cw := by decide
example : orientation (toLex (0, 0) : Point Int) (toLex (1, 1)) (toLex (2, 2)) = .collinear := by
  decide
example : orientation (toLex (5, 5) : Point Int) (toLex (5, 5)) (toLex (1, 2)) = .collinear := by
  decide

/-! ## Properties of `det` -/

/-- The determinant depends on the cyclic order of its arguments only. -/
lemma det_cyclic (p q r : Point k) : det q r p = det p q r := by
  simp only [det, Point.x, Point.y]; ring

/-- Exchanging the two points seen from the pivot negates the determinant. -/
lemma det_swap (p q r : Point k) : det p r q = -det p q r := by
  simp only [det, Point.x, Point.y]; ring

/-- The three triangles on `t` and an edge of `p q r` have signed areas summing
to that of `p q r`, for any `t` whatsoever. -/
lemma det_sum (p q r t : Point k) :
    det p q r = det t q r + det p t r + det p q t := by
  simp only [det, Point.x, Point.y]; ring

/-- The three-term Plücker relation among the determinants at a common pivot
`t`. Read with `s` fixed, it expresses `det t p r` in terms of the steps
`p → q` and `q → r`. -/
lemma det_plucker (p q r s t : Point k) :
    det t p r * det t s q = det t s p * det t q r + det t p q * det t s r := by
  simp only [det, Point.x, Point.y]; ring

/-! ## Properties of `ofSign` -/

@[simp] lemma OrientationType.ofSign_neg (s : SignType) : ofSign (-s) = -ofSign s := by
  cases s <;> rfl

@[simp] lemma OrientationType.ofSign_eq_ccw {s : SignType} : ofSign s = .ccw ↔ s = .pos := by
  cases s <;> decide

@[simp] lemma OrientationType.ofSign_eq_cw {s : SignType} : ofSign s = .cw ↔ s = .neg := by
  cases s <;> decide

/-! ## The orientation on `Point k` is well-behaved -/

variable [LinearOrder k]

/-- A triple is counterclockwise exactly when its determinant is positive. -/
theorem orientation_eq_ccw_iff {p q r : Point k} :
    orientation p q r = .ccw ↔ 0 < det p q r := by
  simp [orientation_eq_sign_det, sign_eq_one_iff]

/-- A triple is not clockwise exactly when its determinant is non-negative. -/
theorem orientation_ne_cw_iff {p q r : Point k} :
    orientation p q r ≠ .cw ↔ 0 ≤ det p q r := by
  simp [orientation_eq_sign_det, sign_eq_neg_one_iff]

variable [IsStrictOrderedRing k]

open OrientationType in
instance : OrientationSystem (Point k) where
  toOrientationOps := inferInstance
  cyclic p q r := by rw [orientation_eq_sign_det, orientation_eq_sign_det, det_cyclic]
  swap p q r := by
    rw [orientation_eq_sign_det, orientation_eq_sign_det, det_swap, Left.sign_neg, ofSign_neg]
  interiority {p q r t} h₁ h₂ h₃ := by
    simp only [orientation_ne_cw_iff] at *
    grind [det_sum, det_cyclic]
  transitivity {p q r s t} hp hq hr hpq hqr := by
    simp only [orientation_ne_cw_iff, orientation_eq_ccw_iff] at *
    have : 0 ≤ det t p r * det t q s := by
      -- `det_plucker`: det t p r * det t s q = det t s p * det t q r + det t p q * det t s r
      rw [det_plucker]
      rw [← det_cyclic] at hpq hr
      rw [det_swap, det_cyclic] at hp hqr
      nlinarith
    rw [det_swap, det_cyclic] at ⊢ hq
    nlinarith

end CGLean
