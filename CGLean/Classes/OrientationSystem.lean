module

public import Mathlib.Algebra.Group.Defs

/-!
# Orientation systems

Knuth's axiomatisation of orientation from *Axioms and Hulls*, stated for a
three-valued orientation rather than for a relation. `orientation p q r` reports
`.ccw` for a counterclockwise turn, `.cw` for a clockwise one, and `.collinear` when
the three points are collinear, so degenerate configurations are described
rather than assumed away.

Taking a three-valued orientation as primitive buys two things:
 - Two of Knuth's five axioms become plain equations, true of collinear triples
   as well as of turns.
 - An orientation is data, so it can be computed; Knuth's relation `ccw` is a
   `Prop` and cannot be.

Knuth's third axiom, non-degeneracy, is absent. It asserts that no three points
are collinear, and assuming it would exclude exactly the configurations this is
meant to handle.

Axioms 4 and 5 are stated non-strictly, as "not clockwise", so that they also
say something when points are collinear. Knuth's strict forms follow from them
(`OrientationSystem.toKnuth`), and conversely Knuth's axioms, non-degeneracy
included, give an orientation system (`OrientationSystem.ofKnuth`).
-/

@[expose] public section

namespace CGLean

/-! ## The three orientations -/

/-- Whether a turn is counterclockwise, clockwise, or stays on the same line. -/
inductive OrientationType where
  | ccw
  | collinear
  | cw
  deriving DecidableEq, Repr

namespace OrientationType

/-- The reverse turn: `-.ccw = .cw`, `-.cw = .ccw`, and `-.collinear = .collinear`. -/
instance : InvolutiveNeg OrientationType where
  neg
    | ccw => cw
    | collinear => collinear
    | cw => ccw
  neg_neg o := by cases o <;> rfl

@[simp] lemma neg_ccw : -ccw = cw := rfl
@[simp] lemma neg_cw : -cw = ccw := rfl
@[simp] lemma neg_collinear : -collinear = collinear := rfl
@[simp] lemma neg_eq_cw {o : OrientationType} : -o = .cw ↔ o = .ccw := by cases o <;> decide
@[simp] lemma neg_eq_ccw {o : OrientationType} : -o = .ccw ↔ o = .cw := by cases o <;> decide
@[simp] lemma neg_eq_collinear {o : OrientationType} : -o = .collinear ↔ o = .collinear := by
  cases o <;> decide

end OrientationType

/-! ## The orientation operation and axioms -/

/-- A type with an orientation function. -/
class OrientationOps (P : Type) where
  /--
  `orientation p q r` is the direction that the path `p → q → r` travels around
  the triangle `pqr`.

  ```text
                 r                                           p → → → q
               ↙ ↑                                             ↖   ↻ ↓
             ↙   ↑               p → q → r                       ↖   ↓
           ↙   ↺ ↑                                                 ↖ ↓
         p → → → q                                                   r

           .ccw                  .collinear                    .cw
  ```
  -/
  orientation : P → P → P → OrientationType

export OrientationOps (orientation)

/-- The laws making `orientation` a well-behaved notion of orientation, suitable
for points in the plane. -/
class OrientationSystem (P : Type) extends OrientationOps P where
  /-- Knuth's axiom 1: the orientation of the triangle `pqr` doesn't depend on
  where you start. -/
  cyclic (p q r : P) : orientation q r p = orientation p q r
  /-- Knuth's axiom 2: visiting the points in the other order flips the
  orientation (nothing changes if they are collinear). -/
  swap (p q r : P) : orientation p r q = -orientation p q r
  /-- Knuth's axiom 4:

  ```text
            r
           ↙│↖
          ↙ │ ↖
         ↙  │  ↖
        ↙   t   ↖
       ↙  .' '.  ↖
      ↙ .'     '. ↖
     ↙.'         '.↖
    p → → → → → → → q
  ```

  Knuth's axiom 4 states that if the three inner triangles `tpq`, `tqr`, and
  `trp` are counterclockwise, then the outer triangle `pqr` is also. Here we
  state it in terms of "not clockwise" instead of "counterclockwise" to handle
  the degenerate cases. `OrientationSystem.toKnuth` gives Knuth's version.
  -/
  interiority {p q r t : P} :
    orientation t p q ≠ .cw → orientation t q r ≠ .cw → orientation t r p ≠ .cw →
    orientation p q r ≠ .cw
  /-- Knuth's axiom 5:

  ```text
            q
      p     │     r
       ╲  ↺ │ ↺  ╱
        ╲   │   ╱
         ╲  │  ╱
          ╲ │ ╱
    · · · · t ────── s
  ```

  Knuth's axiom 5 states that if `p`, `q`, and `r` are on the left of the line
  `t → s`, and `p → t → q` and `q → t → r` are counterclockwise, then so is
  `p → t → r`. Stated another way, the relation `orientation · t · = .ccw` is
  transitive for points on the same side of `t → s`.

  Here we state the axiom in terms of "not clockwise" instead of "counterclockwise"
  to handle the degenerate cases. We allow `p` and `r` to be on the `t → s` line,
  and we allow any of `t → p`, `t → q`, `t → r` to be collinear. Knuth's version
  is given by `OrientationSystem.toKnuth`.
  -/
  transitivity {p q r s t : P} :
    orientation p t s ≠ .cw → orientation q t s = .ccw → orientation r t s ≠ .cw →
    orientation p t q ≠ .cw → orientation q t r ≠ .cw →
    orientation p t r ≠ .cw

/-! ## Automation

`grind` set up to reason about orientations. `cyclic` and `swap` make every
ordering of a triple interchangeable, `orientation_cases` lets `grind` split on
the value of an orientation, and the axioms fire only when all of their premise
terms are present, which keeps the number of instances small. -/

section Automation

variable {P : Type} [OrientationOps P]

attribute [grind =] OrientationSystem.cyclic OrientationSystem.swap
  OrientationType.neg_ccw OrientationType.neg_cw OrientationType.neg_collinear

/-- Every orientation is one of the three. -/
lemma orientation_cases (a b c : P) :
    orientation a b c = .ccw ∨ orientation a b c = .collinear ∨ orientation a b c = .cw := by
  cases orientation a b c <;> simp

grind_pattern orientation_cases => orientation a b c

grind_pattern OrientationSystem.interiority =>
  orientation t p q, orientation t q r, orientation t r p

grind_pattern OrientationSystem.transitivity =>
  orientation p t s, orientation q t s, orientation r t s, orientation p t q, orientation q t r

end Automation

/-! ## Knuth's axioms

Our degeneracy-capable axioms imply Knuth's strict ones (`OrientationSystem.toKnuth`),
and conversely Knuth's axioms, together with non-degeneracy, give an orientation
system (`OrientationSystem.ofKnuth`).
-/

section Knuth

variable {P : Type}

/-- A type with a counterclockwise relation. -/
class CCWOps (P : Type) where
  /-- `ccw p q r`: the path `p → q → r` turns counterclockwise. -/
  ccw : P → P → P → Prop

open CCWOps

/-- Knuth's axioms 1, 2, 4, and 5: everything except non-degeneracy. -/
class KnuthCCW (P : Type) extends CCWOps P where
  /-- Knuth's axiom 1. -/
  cyclic {p q r} : ccw p q r → ccw q r p
  /-- Knuth's axiom 2. -/
  antisymm {p q r} : ccw p q r → ¬ ccw p r q
  /-- Knuth's axiom 4. -/
  interiority {p q r t} : ccw t p q → ccw t q r → ccw t r p → ccw p q r
  /-- Knuth's axiom 5. -/
  transitivity {p q r s t} :
    ccw p t s → ccw q t s → ccw r t s → ccw p t q → ccw q t r → ccw p t r

open KnuthCCW

/-- All of Knuth's axioms, including axiom 3, non-degeneracy. -/
class NondegenKnuth (P : Type) extends KnuthCCW P where
  /-- Knuth's axiom 3: three distinct points turn one way or the other. -/
  nondegen {p q r} : p ≠ q → q ≠ r → p ≠ r → ccw p q r ∨ ccw p r q

/-- Non-degeneracy as a case split: either two of the points coincide, or the
triangle turns one way or the other. -/
lemma NondegenKnuth.cases [NondegenKnuth P] (p q r : P) :
    p = q ∨ q = r ∨ p = r ∨ ccw p q r ∨ ccw p r q := by
  by_cases p = q <;> by_cases q = r <;> by_cases p = r <;> simp_all [NondegenKnuth.nondegen]

attribute [grind →] cyclic antisymm
grind_pattern interiority => ccw t p q, ccw t q r, ccw t r p
grind_pattern transitivity => ccw p t s, ccw q t s, ccw r t s, ccw p t q, ccw q t r
grind_pattern NondegenKnuth.cases => ccw p q r

/-- An orientation system satisfies Knuth's axioms, apart from non-degeneracy. -/
@[instance_reducible]
def OrientationSystem.toKnuth [OrientationSystem P] : KnuthCCW P where
  ccw p q r := orientation p q r = .ccw
  cyclic := by grind
  antisymm := by grind
  interiority := by grind
  transitivity := by grind

/-- The orientation determined by Knuth's relation: `.ccw` if `ccw p q r`, `.cw`
if `ccw p r q`, and `.collinear` otherwise. -/
@[instance_reducible]
def OrientationOps.ofKnuth [CCWOps P] [∀ p q r : P, Decidable (ccw p q r)] :
    OrientationOps P where
  orientation p q r := if ccw p q r then .ccw else if ccw p r q then .cw else .collinear

/-- Knuth's axioms, including non-degeneracy, make any orientation that agrees
with `OrientationOps.ofKnuth` an orientation system. -/
@[instance_reducible]
def OrientationSystem.ofKnuth [NondegenKnuth P] [∀ p q r : P, Decidable (ccw p q r)]
    [ops : OrientationOps P]
    (h : ∀ p q r : P, orientation p q r =
      if ccw p q r then .ccw else if ccw p r q then .cw else .collinear) :
    OrientationSystem P where
  toOrientationOps := ops
  cyclic p q r := by simp only [h]; grind
  swap p q r := by simp only [h]; grind
  interiority := by simp only [h]; grind
  transitivity := by simp only [h]; grind

end Knuth

/-! ## Further consequences -/

variable {P : Type} [OrientationSystem P]

/-! A triangle with a repeated point is degenerate. -/

@[simp] lemma orientation_self_left {p q : P} : orientation p p q = .collinear := by grind
@[simp] lemma orientation_self_right {p q : P} : orientation p q q = .collinear := by grind
@[simp] lemma orientation_self_outer {p q : P} : orientation p q p = .collinear := by grind

/-- Transitivity also works if `p`, `q`, and `r` are on the *right* side of `t → s`. -/
lemma OrientationSystem.transitivity_rhs {p q r s t : P}
    (hp : orientation p t s = .cw) (hq : orientation q t s = .cw) (hr : orientation r t s = .cw)
    (hpq : orientation p t q = .ccw) (hqr : orientation q t r = .ccw) :
    orientation p t r = .ccw := by
  grind

end CGLean
