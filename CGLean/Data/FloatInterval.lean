import CGLean.Classes.ApproxStrategy
import CGLean.Classes.Floatable

/-!
# Float intervals (experiment)

**EXPERIMENT, NOT SOUND AS STATED.** Intervals with `Float` endpoints, to time
against the dyadic intervals of `CGLean.Data.Interval`. The meaning of an
interval and every soundness proof are `sorry`.

Hardware rounds to nearest, not outward, so each computed endpoint is pushed one
step further out with `nextDown`/`nextUp`. That is sound for `+`, `-`, `*`, `/`
and `sqrt`, which IEEE 754 rounds correctly (to within half a step). A
conversion from `ℚ` rounds three times (numerator, denominator, quotient), so it
is pushed out by three steps. Anything that becomes NaN makes comparisons fail,
so the filter falls back on exact arithmetic.
-/

namespace CGLean

structure FloatInterval where
  lo : Float
  hi : Float
  deriving Inhabited

namespace FloatInterval

/-- The next float up from `x`: the least float greater than `x`. -/
def nextUp (x : Float) : Float :=
  if x.isNaN || (x.isInf && x > 0) then x
  else if x == 0 then Float.ofBits 1
  else if x > 0 then Float.ofBits (x.toBits + 1)
  else Float.ofBits (x.toBits - 1)

def nextDown (x : Float) : Float := -nextUp (-x)

/-- `[lo, hi]`, each pushed out by one step. -/
def out (lo hi : Float) : FloatInterval := ⟨nextDown lo, nextUp hi⟩

def ofFloat (x : Float) : FloatInterval := ⟨x, x⟩

def ofRat (q : ℚ) : FloatInterval :=
  let x := Floatable.toFloat q.num / Floatable.toFloat q.den
  if q.den == 1 && x.abs < 9007199254740992 then ofFloat x
  else ⟨nextDown (nextDown (nextDown x)), nextUp (nextUp (nextUp x))⟩

def add (I J : FloatInterval) : FloatInterval := out (I.lo + J.lo) (I.hi + J.hi)
def neg (I : FloatInterval) : FloatInterval := ⟨-I.hi, -I.lo⟩
def sub (I J : FloatInterval) : FloatInterval := out (I.lo - J.hi) (I.hi - J.lo)

def mul (I J : FloatInterval) : FloatInterval :=
  let a := I.lo * J.lo; let b := I.lo * J.hi; let c := I.hi * J.lo; let d := I.hi * J.hi
  out (min (min a b) (min c d)) (max (max a b) (max c d))

def pow (I : FloatInterval) : ℕ → FloatInterval
  | 0 => ofFloat 1
  | n + 1 => mul (pow I n) I

def inv? (I : FloatInterval) : Option FloatInterval :=
  if 0 < I.lo || I.hi < 0 then some (out (1 / I.hi) (1 / I.lo)) else none

def sqrt (I : FloatInterval) : FloatInterval :=
  ⟨if I.lo ≤ 0 then 0 else nextDown I.lo.sqrt, nextUp I.hi.sqrt⟩

/-- The order of every member of `I` and `J`, when the intervals decide it. NaN
endpoints fail every comparison, so give `none`. -/
def compare? (I J : FloatInterval) : Option Ordering :=
  if I.hi < J.lo then some .lt
  else if J.hi < I.lo then some .gt
  else if I.lo == I.hi && J.lo == J.hi && I.lo == J.lo then some .eq
  else none

/-- The reals `x` with `lo ≤ x ≤ hi`. EXPERIMENT: `sorry`, since there's no
`Float → ℝ` to say it with yet. -/
instance : Membership ℝ FloatInterval := ⟨fun _ _ => sorry⟩

instance instRealApprox : RealApprox FloatInterval where
  add := add
  neg := neg
  sub := sub
  mul := mul
  pow := pow
  inv? := inv?
  compare? := compare?
  mem_add := sorry
  mem_neg := sorry
  mem_sub := sorry
  mem_mul := sorry
  mem_pow := sorry
  mem_inv? := sorry
  compare_of_compare? := sorry

instance {A : Type} [Ring A] [Preorder A] [e : ApproxStrategy A FloatInterval] (n : A) :
    ApproxSqrt n where
  sqrt := sqrt (e.approx n)
  mem_sqrt := sorry

end FloatInterval

/-- The rationals, approximated by float intervals. EXPERIMENT. -/
@[instance_reducible]
def ApproxStrategy.ratFloat : ApproxStrategy ℚ FloatInterval where
  hom := Erased.mk (Rat.castHom ℝ)
  strictMono := by rw [Erased.out_mk]; exact Rat.cast_strictMono
  approx := FloatInterval.ofRat
  mem_approx := sorry

end CGLean
