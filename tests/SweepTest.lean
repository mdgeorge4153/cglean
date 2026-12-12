module

import CGLean.Geometry.Obstacles
import Mathlib.Algebra.Order.Field.Rat

/-!
Tests `ConvexUnion.toArrangement` against the lazy union it is computed from.

Each case is a few random convex pieces (triangles and axis-aligned rectangles)
with small integer coordinates, so that shared vertices, collinear and vertical
edges, and edges through vertices are common. The arrangement and the union must
agree on the location of every point of a quarter-integer grid, and so must
the slabs of `Obstacles`; its nearest point not inside must be as near as the
lazy union's; the arrangement's
vertices and edges must lie on the union's boundary; and its edges must go from
larger to smaller points, between vertices.

    lake exe sweep-test [cases] [seed]
-/

open CGLean

/-- A linear congruential generator; good enough for test cases. -/
structure Rng where
  state : UInt64

def Rng.next (g : Rng) (n : Nat) : Nat × Rng :=
  let s := g.state * 6364136223846793005 + 1442695040888963407
  ((s >>> 33).toNat % n, ⟨s⟩)

def pt (x y : ℚ) : Point ℚ := toLex (x, y)

def randomPiece (g : Rng) : Option (ConvexPolygon ℚ) × Rng := Id.run do
  let mut g := g
  let mut cs : Array Nat := #[]
  for _ in [0:7] do
    let (c, g') := g.next 7
    cs := cs.push c; g := g'
  let q (i : Nat) : ℚ := cs[i]!
  if cs[6]! < 2 then
    -- an axis-aligned rectangle
    let (x0, x1) := (min (q 0) (q 1), max (q 0) (q 1))
    let (y0, y1) := (min (q 2) (q 3), max (q 2) (q 3))
    if x0 == x1 || y0 == y1 then return (none, g)
    return (some ⟨[pt x0 y0, pt x1 y0, pt x1 y1, pt x0 y1]⟩, g)
  else
    let a := pt (q 0) (q 1); let b := pt (q 2) (q 3); let c := pt (q 4) (q 5)
    match orientation a b c with
    | .ccw => return (some ⟨[a, b, c]⟩, g)
    | .cw => return (some ⟨[a, c, b]⟩, g)
    | .collinear => return (none, g)

def randomUnion (g : Rng) : ConvexUnion ℚ × Rng := Id.run do
  let (n, g) := g.next 4
  let mut g := g
  let mut ps := []
  for _ in [0:n + 1] do
    let (p, g') := randomPiece g
    g := g'
    if let some p := p then ps := p :: ps
  return (⟨ps⟩, g)

def showPt (p : Point ℚ) : String := s!"({p.x}, {p.y})"
def showPiece (P : ConvexPolygon ℚ) : String := s!"[{", ".intercalate (P.vertices.map showPt)}]"

/-- The problems with `r` as an arrangement of `u`, if any. -/
def problems (u : ConvexUnion ℚ) (r : Arrangement ℚ) : List String := Id.run do
  let mut out := []
  for (s, es) in r.edges.toList do
    for e in es do
      unless e.target < s do out := s!"edge {showPt s} → {showPt e.target} goes right" :: out
      unless r.edges.contains e.target do out := s!"target {showPt e.target} isn't a vertex" :: out
      let m := pt ((s.x + e.target.x) / 2) ((s.y + e.target.y) / 2)
      unless u.locate m == .boundary do
        out := s!"edge {showPt s} → {showPt e.target} isn't on the boundary" :: out
    unless u.locate s == .boundary do out := s!"vertex {showPt s} isn't on the boundary" :: out
  let o := Obstacles.ofUnion u
  for i in List.range 29 do
    for j in List.range 29 do
      let p := pt ((i : ℚ) / 4 - 1/2) ((j : ℚ) / 4 - 1/2)
      let want := u.locate p
      let got := r.locate p
      if want != got then
        out := s!"at {showPt p}: union says {repr want}, arrangement {repr got}" :: out
      let got := o.locate p
      if want != got then
        out := s!"at {showPt p}: union says {repr want}, slabs {repr got}" :: out
      let q := o.closestNotInside p
      let q' := u.closestNotInside p
      if u.locate q == .inside || Point.dist2 q p != Point.dist2 q' p then
        out := s!"from {showPt p}: nearest is {showPt q'}, obstacles say {showPt q}" :: out
  return out.reverse

public def main (args : List String) : IO UInt32 := do
  let cases := (args.head? >>= String.toNat?).getD 300
  let seed := (args[1]? >>= String.toNat?).getD 1
  let mut g : Rng := ⟨seed.toUInt64⟩
  let mut failures := 0
  for c in [0:cases] do
    let (u, g') := randomUnion g
    g := g'
    let ps := problems u u.toArrangement
    unless ps.isEmpty do
      failures := failures + 1
      if failures ≤ 3 then
        IO.println s!"case {c}: {", ".intercalate (u.pieces.map showPiece)}"
        for p in ps.take 5 do IO.println s!"  {p}"
  IO.println s!"{cases - failures}/{cases} cases agree"
  return if failures == 0 then 0 else 1
