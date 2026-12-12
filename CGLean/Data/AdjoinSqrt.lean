module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.Ring.Cone
public import CGLean.Classes.RingOps



/-! # Adjoining a square root -/

/- ----------------------------------------------------------------------------/
/-! ## Definitions -/
/- ----------------------------------------------------------------------------/

/-- Numbers of the form a₁ + aₙ√n -/
@[ext] public structure AdjoinSqrt (R : Type) (n : R) where
  a₁ : R
  aₙ : R

namespace AdjoinSqrt

variable {R : Type} {n : R}

@[simps] public instance instZero [Zero R] : Zero (AdjoinSqrt R n) where
  zero := ⟨0, 0⟩

@[simps] public instance instOne [One R] [Zero R] : One (AdjoinSqrt R n) where
  one := ⟨1, 0⟩

@[simps] public instance instAdd [Add R] : Add (AdjoinSqrt R n) where
  add x y := ⟨x.a₁ + y.a₁, x.aₙ + y.aₙ⟩

@[simps] public instance instNeg [Neg R] : Neg (AdjoinSqrt R n) where
  neg x := ⟨-x.a₁, -x.aₙ⟩

@[simps] public instance instMul [Mul R] [Add R] : Mul (AdjoinSqrt R n) where
  mul x y := ⟨x.a₁*y.a₁ + n*x.aₙ*y.aₙ, x.a₁*y.aₙ + x.aₙ*y.a₁⟩

/-- marker instance to encapsulate the above -/
public instance instRingOps [RingOps R] : RingOps (AdjoinSqrt R n) := {}

/-- `R` acting on `A[√n]` componentwise. Not an instance: for `R = ℕ`, `ℤ` or
`ℚ` it would compete with the action every semiring, ring or field already has,
which agrees with this one only up to a proof. -/
@[reducible, simps] public def componentSMul [Mul R] : SMul R (AdjoinSqrt R n) where
  smul x y := ⟨x*y.a₁, x*y.aₙ⟩

@[simps] public instance instCoe [Zero R] : Coe R (AdjoinSqrt R n) where
  coe x := ⟨x, 0⟩

/-! The casts and scalar actions below are componentwise. Mathlib's defaults
(`Nat.unaryCast`, `nsmulRec`, ...) would give the same values, but compute `k`
as `1 + 1 + ⋯ + 1`, taking time (and stack) proportional to `k`. -/

@[simps] public instance instNatCast [NatCast R] [Zero R] : NatCast (AdjoinSqrt R n) where
  natCast k := ⟨k, 0⟩

@[simps] public instance instIntCast [IntCast R] [Zero R] : IntCast (AdjoinSqrt R n) where
  intCast k := ⟨k, 0⟩

@[simps] public instance instRatCast [RatCast R] [Zero R] : RatCast (AdjoinSqrt R n) where
  ratCast q := ⟨q, 0⟩

@[simps] public instance instNNRatCast [NNRatCast R] [Zero R] : NNRatCast (AdjoinSqrt R n) where
  nnratCast q := ⟨q, 0⟩

public instance instSMulNat [SMul ℕ R] : SMul ℕ (AdjoinSqrt R n) where
  smul k x := ⟨k • x.a₁, k • x.aₙ⟩

public instance instSMulInt [SMul ℤ R] : SMul ℤ (AdjoinSqrt R n) where
  smul k x := ⟨k • x.a₁, k • x.aₙ⟩

@[simp] public lemma nsmul_a₁ [SMul ℕ R] (k : ℕ) (x : AdjoinSqrt R n) : (k • x).a₁ = k • x.a₁ := rfl
@[simp] public lemma nsmul_aₙ [SMul ℕ R] (k : ℕ) (x : AdjoinSqrt R n) : (k • x).aₙ = k • x.aₙ := rfl
@[simp] public lemma zsmul_a₁ [SMul ℤ R] (k : ℤ) (x : AdjoinSqrt R n) : (k • x).a₁ = k • x.a₁ := rfl
@[simp] public lemma zsmul_aₙ [SMul ℤ R] (k : ℤ) (x : AdjoinSqrt R n) : (k • x).aₙ = k • x.aₙ := rfl

section Ops
variable [Add R] [Mul R] [Sub R] [Neg R]

/-- `conj (a₁ + aₙ √n)` is `a₁ - aₙ√n` -/
@[simps, expose] public def conj (x : AdjoinSqrt R n) : AdjoinSqrt R n := ⟨x.a₁, -x.aₙ⟩

/-- `norm (a₁ + aₙ √n)` is `a₁² - naₙ²` -/
public def norm (x : AdjoinSqrt R n) : R := x.a₁ * x.a₁ - n * x.aₙ * x.aₙ

@[simps] public instance instInv [Inv R] [Zero R] : Inv (AdjoinSqrt R n) where
  inv x := x.conj * x.norm⁻¹
end Ops

/-- The element `√n` itself. -/
@[simp] public def root [Zero R] [One R] (n : R) : AdjoinSqrt R n := ⟨0, 1⟩

/-- `a₁ + aₙ√n ≥ 0` if either `a₁ ≥ 0` and `a₁` dominates, or `aₙ ≥ 0` and `aₙ` dominates -/
@[expose] public def IsNonneg [LE R] [Mul R] [Zero R] [Add R] [Sub R] (x : AdjoinSqrt R n) : Prop :=
  (0 ≤ x.a₁ ∧ 0 ≤ norm x) ∨ (0 ≤ x.aₙ ∧ norm x ≤ 0)

/-- Compares `x` with `0`. It looks at the signs of the parts first; only when
they differ does it compare squares, so it computes at most one product of each
part with itself, and makes no comparison when a part is zero. -/
@[expose] public def cmpZero [Ord R] [Zero R] [Mul R] (x : AdjoinSqrt R n) : Ordering :=
  match compare x.a₁ 0, compare x.aₙ 0 with
  | .eq, o => o
  | o, .eq => o
  | .gt, .gt => .gt
  | .lt, .lt => .lt
  | .gt, .lt => compare (x.a₁ * x.a₁) (n * x.aₙ * x.aₙ)
  | .lt, .gt => compare (n * x.aₙ * x.aₙ) (x.a₁ * x.a₁)

/- ----------------------------------------------------------------------------/
/-! ## Theory -/
/- ----------------------------------------------------------------------------/

public instance instAddSemigroup [AddSemigroup R] : AddSemigroup (AdjoinSqrt R n) where
  add_assoc := by intros; ext <;> apply add_assoc

public instance instAddMonoid [AddMonoid R] : AddMonoid (AdjoinSqrt R n) where
  zero_add := by intros a; ext <;> simp
  add_zero := by intros; ext <;> simp
  nsmul k x := k • x
  nsmul_zero := by intros; ext <;> simp
  nsmul_succ := by intros; ext <;> simp [succ_nsmul]

public instance instAddCommMonoid [AddCommMonoid R] : AddCommMonoid (AdjoinSqrt R n) := by
  constructor; intros; ext <;> apply add_comm

public instance instNonUnitalNonAssocSemiring [NonUnitalNonAssocSemiring R] :
    NonUnitalNonAssocSemiring (AdjoinSqrt R n) := by
  constructor <;> intros <;> ext <;> simp [left_distrib, right_distrib] <;> ac_rfl

public instance instNonUnitalSemiring [CommSemiring R] : NonUnitalSemiring (AdjoinSqrt R n) := by
  constructor; intros; ext <;> simp <;> ring

public instance instSemiring [CommSemiring R] : Semiring (AdjoinSqrt R n) where
  one_mul := by intros; ext <;> simp
  mul_one := by intros; ext <;> simp
  natCast_zero := by ext <;> simp
  natCast_succ := by intros; ext <;> simp

/-- `A[√n]` is an `A`-algebra. Not an instance, for the same reason as
`componentSMul`; bring it into scope with `letI := AdjoinSqrt.algebra`. -/
public abbrev algebra [CommSemiring R] : Algebra R (AdjoinSqrt R n) where
  toSMul := componentSMul
  algebraMap := {
    toFun (x : R) := (x : AdjoinSqrt R n)
    map_one'  := rfl
    map_mul'  := by intros; ext <;> simp
    map_zero' := rfl
    map_add'  := by intros; ext <;> simp
  }
  commutes' := by intros; ext <;> simp <;> ring
  smul_def' := by intros; ext <;> simp

public instance instRing [CommRing R] : Ring (AdjoinSqrt R n) where
  neg_add_cancel := by intros; ext <;> simp
  zsmul k x := k • x
  zsmul_zero' := by intros; ext <;> simp
  zsmul_succ' := by intros; ext <;> simp <;> ring
  zsmul_neg' := by intros; ext <;> simp <;> ring
  intCast_ofNat := by intros; ext <;> simp
  intCast_negSucc := by intros; ext <;> simp

public instance instCommRing [CommRing R] : CommRing (AdjoinSqrt R n) where
  mul_comm := by intros; ext <;> simp <;> ring

public lemma root_mul_self [CommRing R] : root n * root n = (n : AdjoinSqrt R n) := by
  ext <;> simp

public lemma norm_mul [CommRing R] (x y : AdjoinSqrt R n) :
    norm (x * y) = norm x * norm y := by
  simp [norm]; ring

/-- Negation doesn't change the norm. -/
lemma norm_neg [CommRing R] (x : AdjoinSqrt R n) : norm (-x) = norm x := by simp [norm]

/-- A nonzero element has a nonzero norm.

A field is more than this needs: an integrally closed domain, a UFD say,
would do. There `a₁ / aₙ` is integral over `R`, being a root of `X² - n`, so it
already lies in `R` and `n` is a square after all. A bare domain is not enough
--- in `k[x², x³]`, `n = x²` has no square root, yet `a₁ = x³`, `aₙ = x²` gives
`a₁² = n * aₙ²`. Every intended instance is a field, so the generality is not
worth the proof. -/
lemma eq_zero_of_norm_eq_zero [Field R] [nonsq : Fact (¬ IsSquare n)] {x : AdjoinSqrt R n}
    (h : x.norm = 0) : x = 0 := by
  simp [norm] at h
  if x.aₙ = 0 then
    ext <;> simp_all
  else
    -- here's where we need division in this proof
    exact absurd ⟨x.a₁ / x.aₙ, by field_simp; linear_combination -h⟩ nonsq.out

public instance instField [Field R] [Fact (¬ IsSquare n)] : Field (AdjoinSqrt R n) where
  mul_inv_cancel := by
    intro x xne0
    have hd : norm x ≠ 0 := fun h => xne0 (eq_zero_of_norm_eq_zero h)
    ext <;> simp <;> field_simp <;> simp [norm]; ring

  inv_zero := by
    ext <;> simp

  exists_pair_ne := by
    obtain ⟨x, y, _⟩ := exists_pair_ne R
    exact ⟨x, y, by simpa⟩

  -- `/` is still the default, `x * y⁻¹`, so `show` unfolds it.
  ratCast_def q := by
    show (q : AdjoinSqrt R n) = (q.num : AdjoinSqrt R n) * (q.den : AdjoinSqrt R n)⁻¹
    ext
    · simp [norm, Rat.cast_def]; field_simp
    · simp
  nnratCast_def q := by
    show (q : AdjoinSqrt R n) = (q.num : AdjoinSqrt R n) * (q.den : AdjoinSqrt R n)⁻¹
    ext
    · simp [norm, NNRat.cast_def]; field_simp
    · simp
  qsmul := _
  nnqsmul := _


/-! ## Order

`A[√n]` is ordered by designating its non-negative elements, the *positive
cone*, as Mathlib does for any ordered ring. Membership is decided in `A`:
`a₁ + aₙ√n ≥ 0` when a non-negative part dominates the other, which, since
`n > 0`, is a comparison of squares, i.e. the sign of the norm. -/

/-- The non-negative elements are closed under multiplication. Each case turns
on comparing `(a₁*b₁)²` with `(n*aₙ*bₙ)²`, whose difference factors
through the two norms. -/
public lemma IsNonneg.mul [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Fact (0 < n)]
    {x y : AdjoinSqrt R n}
    (hx : IsNonneg x) (hy : IsNonneg y) : IsNonneg (x*y) := by
  have ha : (x*y).a₁ = x.a₁*y.a₁ + n*x.aₙ*y.aₙ := rfl
  have hb : (x*y).aₙ = x.a₁*y.aₙ + x.aₙ*y.a₁ := rfl
  have hn : 0 < n := Fact.out
  rcases hx with ⟨hx1, hxN⟩ | ⟨hx1, hxN⟩ <;> rcases hy with ⟨hy1, hyN⟩ | ⟨hy1, hyN⟩
  · left
    refine ⟨?_, by rw [norm_mul x y]; exact mul_nonneg hxN hyN⟩
    simp only [norm] at *
    nlinarith [
      mul_nonneg hx1 hy1,
      mul_nonneg hn.le (mul_self_nonneg x.aₙ)
    ]
  · right
    refine ⟨?_, by rw [norm_mul x y]; exact mul_nonpos_of_nonneg_of_nonpos hxN hyN⟩
    simp only [norm] at *
    nlinarith [
      mul_nonneg hx1 hy1,
      mul_nonneg hxN (mul_self_nonneg y.aₙ),
      mul_nonneg (mul_self_nonneg x.aₙ) (neg_nonneg.mpr hyN)
    ]
  · right
    refine ⟨?_, by rw [norm_mul x y]; exact mul_nonpos_of_nonpos_of_nonneg hxN hyN⟩
    simp only [norm] at *
    nlinarith [
      mul_nonneg hx1 hy1,
      mul_nonneg hyN (mul_self_nonneg x.aₙ),
      mul_nonneg (mul_self_nonneg y.aₙ) (neg_nonneg.mpr hxN)
    ]
  · left
    refine ⟨?_, by rw [norm_mul x y]; exact mul_nonneg_of_nonpos_of_nonpos hxN hyN⟩
    simp only [norm] at *
    nlinarith [
      mul_nonneg (mul_nonneg hn.le hx1) hy1
    ]

section OrderRing

variable [CommRing R] [LinearOrder R]

/-- Utility for the proof of IsNonneg.add; we prove `(x + y)(multiplier x y)` is
nonnegative, and conclude that `(x+y)` is nonnegative -/
def multiplier (x y : AdjoinSqrt R n) : AdjoinSqrt R n := ⟨|x.a₁| + |y.a₁|, |x.aₙ| + |y.aₙ|⟩

/-- Values in the NE quadrant are obviously nonnegative -/
lemma nonneg_of_coeffs_nonneg {x : AdjoinSqrt R n}
    (h₁ : 0 ≤ x.a₁) (hₙ : 0 ≤ x.aₙ) : IsNonneg x := by
  rcases le_total 0 x.norm <;> unfold IsNonneg <;> aesop

/-- The nonnegative elements fall into the four wedges ENE, ESE, NNE, NNW -/
lemma IsNonneg.wedges {x : AdjoinSqrt R n} (hx : IsNonneg x) :
    (0 ≤ x.a₁ ∧ 0 ≤ x.aₙ ∧ 0 ≤ norm x) ∨ (0 ≤ x.a₁ ∧ x.aₙ ≤ 0 ∧ 0 ≤ norm x) ∨
    (0 ≤ x.a₁ ∧ 0 ≤ x.aₙ ∧ norm x ≤ 0) ∨ (x.a₁ ≤ 0 ∧ 0 ≤ x.aₙ ∧ norm x ≤ 0) := by
  rcases hx with ⟨h1, hN⟩ | ⟨hn, hN⟩
  · rcases le_total 0 x.aₙ with hn | hn <;> tauto
  · rcases le_total 0 x.a₁ with h1 | h1 <;> tauto

/-- Every element is non-negative or non-positive. -/
lemma nonneg_or_neg_nonneg [IsStrictOrderedRing R] (x : AdjoinSqrt R n) :
    IsNonneg x ∨ IsNonneg (-x) := by
  unfold IsNonneg; rw [norm_neg]
  rcases le_total 0 (norm x) with h | h
    <;> rcases le_total 0 x.a₁ with ha | ha
    <;> rcases le_total 0 x.aₙ with hb | hb
    <;> aesop

/-- If the multiplier of `x` and `y` is 0, then `x` and `y` must be 0 -/
lemma eq_zero_of_multiplier_eq_zero [IsStrictOrderedRing R] {x y : AdjoinSqrt R n}
    (h : multiplier x y = 0) : x = 0 ∧ y = 0 := by
  injection h with h1 hn
  obtain ⟨_, _⟩ : |x.a₁| = 0 ∧ |y.a₁| = 0 :=
    (add_eq_zero_iff_of_nonneg (abs_nonneg x.a₁) (abs_nonneg y.a₁)).mp h1
  obtain ⟨_, _⟩ : |x.aₙ| = 0 ∧ |y.aₙ| = 0 :=
    (add_eq_zero_iff_of_nonneg (abs_nonneg x.aₙ) (abs_nonneg y.aₙ)).mp hn
  constructor <;> ext <;> simp <;> rw [← abs_eq_zero] <;> assumption

lemma multiplier_nonneg [IsStrictOrderedRing R] {x y : AdjoinSqrt R n} :
    IsNonneg (multiplier x y) := by
  apply nonneg_of_coeffs_nonneg <;> simp [multiplier] <;> positivity

end OrderRing

section OrderField

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [Fact (¬ IsSquare n)] [pos : Fact (0 < n)]

/-- Only `0` is both non-negative and non-positive. -/
public lemma nonneg_antisymm {x : AdjoinSqrt R n}
    (hx : IsNonneg x) (hnx : IsNonneg (-x)) : x = 0 := by
  rw [← eq_zero_of_norm_eq_zero]
  rcases hx with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases hnx with ⟨r, s⟩ | ⟨r, s⟩
    <;> simp only [norm, neg_a₁, neg_aₙ] at *
    <;> nlinarith [mul_self_nonneg x.aₙ, pos.elim, mul_nonneg pos.elim.le (mul_nonneg p r)]

/-- If `x * y ≥ 0` and `y > 0` then `x ≥ 0` -/
lemma nonneg_of_mul_nonneg_left {x y : AdjoinSqrt R n}
    (hmul : IsNonneg (x * y)) (hy : IsNonneg y) (hne : y ≠ 0) : IsNonneg x := by
  rcases nonneg_or_neg_nonneg x with h | h
  · exact h
  · have hNegMul : (-(x*y)).IsNonneg := by rw [← neg_mul]; apply IsNonneg.mul <;> assumption
    have hMulZero : x*y = 0 := nonneg_antisymm hmul hNegMul
    have hZero : x = 0 := (mul_eq_zero.mp hMulZero).resolve_right hne
    simp [hZero, IsNonneg, norm]

/-- The non-negative elements are closed under addition. -/
public lemma IsNonneg.add {x y : AdjoinSqrt R n}
    (hx : IsNonneg x) (hy : IsNonneg y) : IsNonneg (x + y) := by
  -- if the multiplier is 0, x and y are 0 so we're done
  rcases eq_or_ne (x.multiplier y) 0 with h | hMultiplier
  · obtain ⟨hx, hy⟩ := eq_zero_of_multiplier_eq_zero h
    simp [hx, hy, IsNonneg, norm]

  -- now we proceed by proving (x + y)(multiplier) ≥ 0 by showing the coefficients are nonneg
  apply nonneg_of_mul_nonneg_left _ multiplier_nonneg hMultiplier
  have hn : 0 < n := pos.out
  rcases hx.wedges with ⟨hx1, hxn, hxN⟩ | ⟨hx1, hxn, hxN⟩ | ⟨hx1, hxn, hxN⟩ | ⟨hx1, hxn, hxN⟩
    <;> rcases hy.wedges with ⟨hy1, hyn, hyN⟩ | ⟨hy1, hyn, hyN⟩ | ⟨hy1, hyn, hyN⟩ | ⟨hy1, hyn, hyN⟩
    <;> apply nonneg_of_coeffs_nonneg
    <;> simp only [multiplier, mul_a₁, mul_aₙ, add_a₁, add_aₙ, norm, sub_nonneg, sub_nonpos] at *
    <;> simp only [abs_of_nonneg, abs_of_nonpos, *]

  -- now we've split into 32 cases; we add a bunch of simple facts and then crush them with linarith
  all_goals
    have := mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hxn)
    have := mul_nonneg (sub_nonneg.mpr hy1) (sub_nonneg.mpr hyn)
    have := mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1)
    have := mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hyn)
    have := mul_nonneg (sub_nonneg.mpr hxn) (sub_nonneg.mpr hy1)
    have := mul_nonneg (sub_nonneg.mpr hxn) (sub_nonneg.mpr hyn)
    have := mul_nonneg hn.le (mul_nonneg (sub_nonneg.mpr hxn) (sub_nonneg.mpr hyn))
    have := mul_nonneg hn.le (mul_self_nonneg x.aₙ)
    have := mul_nonneg hn.le (mul_self_nonneg y.aₙ)
    have := mul_self_nonneg x.a₁
    have := mul_self_nonneg y.a₁

  -- linarith closes most goals; the remaining ones need to compare
  --   n * |x.aₙ| * |y.aₙ| to |x.a₁| * |y.a₁|
  -- we could add lemmas about these cases, but nlinarith is able to figure it out.
  all_goals first | linarith | nlinarith

/-- The non-negative elements of `A[√n]`. -/
public def nonnegCone : RingCone (AdjoinSqrt R n) where
  carrier := {x | IsNonneg x}
  zero_mem' := Or.inl ⟨le_refl _, by simp [norm]⟩
  one_mem' := Or.inl ⟨zero_le_one, by simp [norm]⟩
  add_mem' := IsNonneg.add
  mul_mem' := IsNonneg.mul
  eq_zero_of_mem_of_neg_mem' := nonneg_antisymm

/-! ### The order from the cone -/

public instance : HasMemOrNegMem (nonnegCone (R := R) (n := n)) where
  mem_or_neg_mem := nonneg_or_neg_nonneg

public instance (x : AdjoinSqrt R n) : Decidable (IsNonneg x) := by unfold IsNonneg; infer_instance

public instance : DecidablePred (· ∈ nonnegCone (R := R) (n := n)) := fun x =>
  inferInstanceAs (Decidable (IsNonneg x))

/-- The order on `A[√n]`: `a ≤ b` when `b - a` is in the non-negative cone. -/
public instance instLinearOrder : LinearOrder (AdjoinSqrt R n) :=
  LinearOrder.mkOfAddGroupCone nonnegCone

public instance instIsStrictOrderedRing : IsStrictOrderedRing (AdjoinSqrt R n) :=
  haveI : IsOrderedRing (AdjoinSqrt R n) := IsOrderedRing.mkOfCone (nonnegCone (R := R) (n := n))
  IsOrderedRing.toIsStrictOrderedRing _

/-- `IsNonneg` and `≤` are compatible -/
public lemma nonneg_iff (x : AdjoinSqrt R n) : 0 ≤ x ↔ IsNonneg x := by
  show IsNonneg (x - 0) ↔ _; rw [sub_zero]

/-! ### Comparing by `cmpZero`

`instLinearOrder` decides `≤` by the cone: `IsNonneg (b - a)`, which computes
the norm of `b - a`, comparing in `R` (where, for a tower, the same happens a
level down). Its `compare` and `<` each take two such tests. `instLinearOrderCmp`
is the same order, with the same `≤`, but decides it, `<`, `=` and `compare` by
one call to `cmpZero` each. It is the default; `instLinearOrder` stays available,
to be passed explicitly, for instance to time the difference. -/

public theorem cmpZero_spec (x : AdjoinSqrt R n) :
    (cmpZero x = .lt ↔ ¬ IsNonneg x) ∧ (cmpZero x = .eq ↔ x = 0) := by
  have hn : 0 < n := pos.out
  have hzero : norm x = 0 → x = 0 := eq_zero_of_norm_eq_zero
  have hx0 : x = 0 ↔ x.a₁ = 0 ∧ x.aₙ = 0 := AdjoinSqrt.ext_iff
  have sq := mul_self_nonneg x.a₁
  have sqn : 0 ≤ n * x.aₙ * x.aₙ := by rw [mul_assoc]; exact mul_nonneg hn.le (mul_self_nonneg _)
  have sqpos : x.aₙ ≠ 0 → 0 < n * x.aₙ * x.aₙ := fun h => by
    rw [mul_assoc]; exact mul_pos hn (mul_self_pos.mpr h)
  unfold cmpZero IsNonneg
  simp only [norm, hx0] at hzero ⊢
  rcases lt_trichotomy x.a₁ 0 with h1 | h1 | h1 <;>
    rcases lt_trichotomy x.aₙ 0 with h2 | h2 | h2 <;>
    simp only [compare_lt_iff_lt.mpr, compare_eq_iff_eq.mpr, compare_gt_iff_gt.mpr, h1, h2]
  all_goals simp only [compare_lt_iff_lt, compare_eq_iff_eq, reduceCtorEq, true_iff, false_iff,
    not_or, not_and, not_le, and_true, true_and, le_refl, mul_zero]
  -- Nine cases on the signs of `a₁` and `aₙ`. When they agree, or one is zero,
  -- the answer is immediate; when they differ, `norm x` decides.
  all_goals aesop (add unsafe 50% (by linarith), unsafe 30% (by nlinarith), unsafe apply sqpos)

public theorem cmpZero_eq_lt_iff (x : AdjoinSqrt R n) : cmpZero x = .lt ↔ ¬ IsNonneg x :=
  (cmpZero_spec x).1

public theorem cmpZero_eq_eq_iff (x : AdjoinSqrt R n) : cmpZero x = .eq ↔ x = 0 :=
  (cmpZero_spec x).2

public theorem le_iff_cmpZero {a b : AdjoinSqrt R n} : a ≤ b ↔ cmpZero (b - a) ≠ .lt := by
  rw [ne_eq, cmpZero_eq_lt_iff, not_not]; rfl

public theorem lt_iff_cmpZero {a b : AdjoinSqrt R n} : a < b ↔ cmpZero (a - b) = .lt := by
  rw [lt_iff_le_not_ge, le_iff_cmpZero, le_iff_cmpZero, ne_eq, not_not, cmpZero_eq_lt_iff,
    cmpZero_eq_lt_iff]
  refine ⟨fun h => h.2, fun h => ⟨fun h' => ?_, h⟩⟩
  have := (nonneg_or_neg_nonneg (a - b)).resolve_left h
  rw [neg_sub] at this
  exact h' this

/-- The order of `instLinearOrder`, compared by `cmpZero`. -/
public instance (priority := high) instLinearOrderCmp : LinearOrder (AdjoinSqrt R n) where
  __ := instLinearOrder
  toDecidableLE a b := decidable_of_iff _ le_iff_cmpZero.symm
  toDecidableLT a b := decidable_of_iff _ lt_iff_cmpZero.symm
  toDecidableEq a b := decidable_of_iff (a.a₁ = b.a₁ ∧ a.aₙ = b.aₙ) AdjoinSqrt.ext_iff.symm
  min a b := if cmpZero (b - a) ≠ .lt then a else b
  max a b := if cmpZero (b - a) ≠ .lt then b else a
  compare a b := cmpZero (a - b)
  min_def a b := by
    show (if cmpZero (b - a) ≠ .lt then a else b) = _
    congr 1; exact propext le_iff_cmpZero.symm
  max_def a b := by
    show (if cmpZero (b - a) ≠ .lt then b else a) = _
    congr 1; exact propext le_iff_cmpZero.symm
  compare_eq_compareOfLessAndEq a b := by
    unfold compareOfLessAndEq
    split_ifs with h1 h2
    · exact lt_iff_cmpZero.mp h1
    · rw [h2, sub_self]; exact (cmpZero_eq_eq_iff 0).mpr rfl
    · cases h : cmpZero (a - b)
      · exact absurd (lt_iff_cmpZero.mpr h) h1
      · exact absurd (sub_eq_zero.mp ((cmpZero_eq_eq_iff _).mp h)) h2
      · rfl

end OrderField

end AdjoinSqrt
