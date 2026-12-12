import CGLean.App.NumberType
import CGLean.Geometry.Obstacles
import CGLean.Data.FilteredOrientation

/-!
# Building and querying obstacles

Times `Obstacles.ofUnion` (the sweep, then the slabs and box tree) and
`Obstacles.closestNotInside`, in exact and in filtered `ℚ[√2][√3]`, on scenes:
- `demo`: the drag demo's five obstacles (`CGLeanWeb/Drag.lean`);
- `grid`: a 5 × 5 grid of overlapping axis-aligned rectangles, full of equal
  coordinates, collinear edges and shared vertices, so of comparisons the
  intervals can't decide.

As in the demo, the x coordinates are multiples of √2 and the y coordinates of
√3. Queries are a scatter of rational points, as from a mouse, and for `grid`
also points lying exactly on its lines.

    lake build obstacle-bench && .lake/build/bin/obstacle-bench [rounds]

Each time is the best of `rounds` (default 3).

Building compiles every imported Mathlib module to native code, so the first
build takes several minutes.
-/

open CGLean CGLean.NumberType

section
variable {R : Type} [Field R] [LinearOrder R]

/-- Convex polygons with integer corners `(u, v)`, at `(u √2, v √3)`. -/
def scene (sqrt2 sqrt3 : R) (pieces : List (List (ℕ × ℕ))) : ConvexUnion R :=
  ⟨pieces.map fun vs => ⟨vs.map fun (u, v) => toLex (u * sqrt2, v * sqrt3)⟩⟩

def demoPieces : List (List (ℕ × ℕ)) := [
  [(30, 30), (130, 30), (130, 60), (30, 60)],
  [(30, 30), (60, 30), (60, 120), (30, 120)],
  [(163, 98), (205, 133), (163, 167), (120, 133)],
  [(40, 160), (150, 40), (240, 200)],
  [(255, 52), (240, 72), (212, 72), (198, 52), (212, 32), (240, 32)]]

/-- Rectangles `[30i, 30i + 50] × [30j, 30j + 50]`: each overlaps its
neighbours, and their sides line up along shared lines. -/
def rect (x y : ℕ) : List (ℕ × ℕ) := [(x, y), (x + 50, y), (x + 50, y + 50), (x, y + 50)]

def gridPieces : List (List (ℕ × ℕ)) :=
  (List.range 5).flatMap fun i => (List.range 5).map fun j => rect (30 * i + 20) (30 * j + 20)

/-- Rational points over a `n × n` grid of the canvas, off its lines. -/
def scatter (n : ℕ) : List (Point R) :=
  (List.range n).flatMap fun i => (List.range n).map fun j =>
    toLex (((400 * i + 7 : ℕ) : ℚ) / n, ((400 * j + 3 : ℕ) : ℚ) / n)

/-- Points on the grid's lines: `x = 30i √2` with rational `y`, and the like. -/
def linePair (sqrt2 sqrt3 : R) (c : ℕ) (t : ℚ) : List (Point R) :=
  [toLex (c * sqrt2, (t : R)), toLex ((t : R), c * sqrt3)]

def onLines (sqrt2 sqrt3 : R) : List (Point R) :=
  (List.range 12).flatMap fun i => (List.range 20).flatMap fun j =>
    linePair sqrt2 sqrt3 (30 * (i / 2) + 20 + 50 * (i % 2)) (((20 * j + 1 : ℕ) : ℚ))

end

/-- The nanoseconds `f` takes, best of `rounds`, and its result. -/
def timeIt {α : Type} (rounds : ℕ) (f : Unit → IO α) : IO (Float × α) := do
  let mut best : Nat := 0
  let mut out := none
  for r in [0:rounds] do
    let t0 ← IO.monoNanosNow
    let a ← f ()
    let dt := (← IO.monoNanosNow) - t0
    best := if r == 0 then dt else min best dt
    out := some a
  match out with
  | some a => return (best.toFloat, a)
  | none => return (0, ← f ())

section
variable {R : Type} [Field R] [LinearOrder R] [orient : OrientationOps (Point R)]

/-- Times building the obstacles and querying them, and returns the answers in
`L`, to compare across number types. -/
def run (label : String) (rounds : ℕ) (toL : R → L) (u : ConvexUnion R) (qs : List (Point R)) :
    IO (List (Location × L × L)) := do
  -- `pure ()` first, so that nothing is computed before the clock starts
  let (tb, o) ← timeIt rounds fun _ => do pure (); return Obstacles.ofUnion u
  let (tq, out) ← timeIt rounds fun _ => do
    pure (); return qs.map fun q => (o.locate q, o.closestNotInside q)
  let inside := (out.filter (·.1 == .inside)).length
  IO.println s!"  {label}: build {tb / 1e6} ms; {qs.length} queries ({inside} inside): \
    {tq / 1e3 / qs.length.toFloat} µs per query"
  return out.map fun (l, p) => (l, toL p.x, toL p.y)
end

def main (args : List String) : IO UInt32 := do
  let rounds := (args.head? >>= String.toNat?).getD 3
  -- read at run time, so that the compiler can't compute the scenes beforehand
  let one : ℚ := (args[1]? >>= String.toNat?).getD 1
  let sqrt2L : L := ⟨⟨0, one⟩, 0⟩
  let sqrt3L : L := ⟨0, (one : K)⟩
  let sqrt2F : Num := .ofValue sqrt2L
  let sqrt3F : Num := .ofValue sqrt3L
  let mut ok := true
  for (name, pieces, lines) in [("demo", demoPieces, false), ("grid", gridPieces, true)] do
    let qsL := scatter 40 ++ if lines then onLines sqrt2L sqrt3L else []
    let qsF := scatter 40 ++ if lines then onLines sqrt2F sqrt3F else []
    IO.println s!"{name}: {pieces.length} pieces"
    let e ← run "exact   " rounds id (scene sqrt2L sqrt3L pieces) qsL
    let f ← run "filtered" rounds Filtered.get (scene sqrt2F sqrt3F pieces) qsF
    -- the generic orientation, built from `Filtered` arithmetic, instead of the
    -- default `filteredOrientation`
    let g ← run (orient := instOrientationOpsPoint) "filtered, generic orientation" rounds
      Filtered.get (scene sqrt2F sqrt3F pieces) qsF
    unless e == f && e == g do
      IO.println "  DISAGREE"; ok := false
  return if ok then 0 else 1
