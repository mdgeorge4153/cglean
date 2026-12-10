/-
Drag-and-drop test for the WebAssembly build: a point that can be dragged with
the mouse, but is kept out of a triangle. Coordinates are exact, in
`ℚ[√2][√3]`: the triangle's corners are irrational. On each move the cursor is
located relative to the triangle by the orientation of each edge with it, and
when it is inside, the dot goes to the nearest point on the boundary.

The page runs it in filtered arithmetic (`Num = Filtered L`). Each drag is
recorded, and on release replayed through both filtered and exact arithmetic
(`L`), so that the two can be timed against each other.

The state lives here, and the page's JavaScript only forwards pointer events
and displays the SVG that `render` returns (see `web/`).
-/
import CGLean.App.NumberType
import CGLean.Classes.Floatable
import CGLean.Classes.Region
import CGLean.Geometry.Orientation

namespace CGLeanWeb.Drag

open CGLean.NumberType

/-! ## The number types -/

instance {R : Type} [Floatable R] {n : R} : Floatable (AdjoinSqrt R n) where
  toFloat a := Floatable.toFloat a.a₁ + Floatable.toFloat a.aₙ * (Floatable.toFloat n).sqrt

instance : Floatable Num := ⟨fun a => Floatable.toFloat a.get⟩

-- `a₁ + aₙ√n`, leaving out the parts that are zero. The components are shown
-- with `str`, in parentheses when they have more than one part themselves.
def showSqrt {R : Type} {n : R} [Zero R] [DecidableEq R] (str : R → String) (r : String)
    (a : AdjoinSqrt R n) : String :=
  let paren (x : R) := let t := str x; if t.contains ' ' then s!"({t})" else t
  if a.aₙ = 0 then str a.a₁
  else if a.a₁ = 0 then s!"{paren a.aₙ}√{r}"
  else s!"{paren a.a₁} + {paren a.aₙ}√{r}"

instance : ToString K := ⟨showSqrt (fun q : ℚ => s!"{q}") "2"⟩
instance : ToString L := ⟨showSqrt toString "3"⟩
instance : ToString Num := ⟨fun a => toString a.get⟩

instance : Inhabited L := ⟨0⟩
instance : Inhabited Num := ⟨0⟩

/-! ## The demo, for any ordered field `R` -/

section
variable {R : Type} [Field R] [LinearOrder R] [Floatable R] [ToString R]

open CGLean (orientation)

-- Mouse positions, rounded to hundredths of a unit.
def ofFloat (f : Float) : R := (mkRat (f * 100).round.toInt64.toInt 100 : ℚ)

def toFloat (a : R) : Float := Floatable.toFloat a

def mapPoint {S : Type} (f : R → S) (p : Point R) : Point S := toLex (f p.x, f p.y)

-- The squared distance between `p` and `q`.
def dist2 (p q : Point R) : R := (p.x - q.x) * (p.x - q.x) + (p.y - q.y) * (p.y - q.y)

-- The point of the segment `uv` closest to `p`: `u + t (v - u)`, with `t` the
-- parameter of `p`'s projection onto the line, clamped to `[0, 1]`. Requires
-- `u ≠ v`.
def closestOnSegment (u v p : Point R) : Point R :=
  let dx := v.x - u.x
  let dy := v.y - u.y
  let t := ((p.x - u.x) * dx + (p.y - u.y) * dy) / (dx * dx + dy * dy)
  let t := max 0 (min 1 t)
  toLex (u.x + t * dx, u.y + t * dy)

-- A triangle, with `orientation a b c = .ccw`. The page's y axis points down,
-- so it appears clockwise on screen.
variable (R) in
structure Triangle where
  a : Point R
  b : Point R
  c : Point R

def Triangle.edges (t : Triangle R) : List (Point R × Point R) :=
  [(t.a, t.b), (t.b, t.c), (t.c, t.a)]

def Triangle.map {S : Type} (f : R → S) (t : Triangle R) : Triangle S :=
  ⟨mapPoint f t.a, mapPoint f t.b, mapPoint f t.c⟩

-- `p` is inside when it is strictly to the left of every edge, and outside
-- when it is strictly to the right of some edge.
def Triangle.locate (t : Triangle R) (p : Point R) : Location :=
  let os := t.edges.map fun (u, v) => orientation u v p
  if os.all (· == .ccw) then .inside
  else if os.any (· == .cw) then .outside
  else .boundary

-- The point of the boundary of `t` nearest to `p`: the nearest of the closest
-- points on the edges.
def Triangle.closestOnBoundary (t : Triangle R) (p : Point R) : Point R :=
  let nearer (q r : Point R) := if dist2 p r < dist2 p q then r else q
  match t.edges.map fun (u, v) => closestOnSegment u v p with
  | q :: qs => qs.foldl nearer q
  | [] => p

variable (R) in
structure State where
  triangle : Triangle R
  point    : Point R
  -- Where the cursor is, relative to the triangle, at the last move.
  cursor   : Location
  dragging : Bool

-- Coordinates are SVG user units; the page's viewBox is 0 0 400 400.
def initial (sqrt2 sqrt3 : R) : State R where
  triangle := ⟨toLex (40 * sqrt2, 160 * sqrt3), toLex (150 * sqrt2, 40 * sqrt3),
    toLex (240 * sqrt2, 200 * sqrt3)⟩
  point    := toLex (60 * sqrt2, 60 * sqrt3)
  cursor   := .outside
  dragging := false

-- Radius of the dot, in SVG units; also how close a press must be to grab it.
def radius : Float := 10

-- A cursor coordinate, held to where the whole dot is still on the canvas, so
-- that it can't be dragged off it. The triangle is well inside these bounds, so
-- the dot still goes to the nearest point not inside the triangle.
def onCanvas (c : Float) : Float := max radius (min (400 - radius) c)

inductive Event where
  | down (x y : Float)
  | move (x y : Float)
  | up

-- On a move, the dot goes to the point of the canvas nearest the cursor that
-- is not inside the triangle: the cursor itself, unless it is inside, and then
-- the nearest point of the boundary.
def State.step (s : State R) : Event → State R
  | .down x y =>
    let dx := toFloat s.point.x - x
    let dy := toFloat s.point.y - y
    { s with dragging := Float.sqrt (dx * dx + dy * dy) ≤ radius }
  | .move x y =>
    if s.dragging then
      let p : Point R := toLex (ofFloat (onCanvas x), ofFloat (onCanvas y))
      let cursor := s.triangle.locate p
      let point := match cursor with
        | .inside => s.triangle.closestOnBoundary p
        | _ => p
      { s with point, cursor }
    else s
  | .up => { s with dragging := false }

def locationName : Location → String
  | .inside => "inside"
  | .boundary => "on the boundary"
  | .outside => "outside"

def State.render (s : State R) : String :=
  let t := s.triangle
  let p := s.point
  let fill := if s.dragging then "#c33" else "#33c"
  let shade := match s.cursor with
    | .inside => "#fdd"
    | .boundary => "#dfd"
    | .outside => "#eee"
  let pt (q : Point R) := s!"{toFloat q.x},{toFloat q.y}"
  s!"<polygon points='{pt t.a} {pt t.b} {pt t.c}' \
    fill='{shade}' stroke='#888' stroke-width='2'/>\
    <circle cx='{toFloat p.x}' cy='{toFloat p.y}' r='{radius}' fill='{fill}'/>\
    <text x='10' y='370' font-size='14'>cursor {locationName s.cursor}</text>\
    <text x='10' y='390' font-size='14'>({p.x}, {p.y})</text>"

def State.map {S : Type} (f : R → S) (s : State R) : State S :=
  ⟨s.triangle.map f, mapPoint f s.point, s.cursor, s.dragging⟩

-- Runs `trace` from `s`, and shows where the point ends up.
def replay (s : State R) (trace : Array Event) : String :=
  let p := (trace.foldl State.step s).point
  s!"({p.x}, {p.y})"

end

/-! ## The live demo, and replays -/

def initialFiltered : State Num := initial (.ofValue ⟨⟨0, 1⟩, 0⟩) (.ofValue ⟨0, 1⟩)

-- A drag for the native benchmark (Bench.lean): press on the dot, then circle
-- around the triangle's centre, in and out of it.
def syntheticTrace : Array Event := Id.run do
  let mut t := #[.down 84.85 103.92]
  for i in [0:2000] do
    let a := i.toFloat / 50
    let r := 20 + 160 * (Float.sin (a / 7)).abs
    t := t.push (.move (200 + r * Float.cos a) (220 + r * Float.sin a))
  return t.push .up

structure Live where
  state : State Num
  -- The state when the last drag started, and its events since.
  start : State Num
  trace : Array Event

instance : Nonempty Live := ⟨⟨initialFiltered, initialFiltered, #[]⟩⟩

initialize live : IO.Ref Live ← IO.mkRef ⟨initialFiltered, initialFiltered, #[]⟩

-- A press that grabs the dot starts a new trace; one that misses clears it.
def handle (e : Event) : IO Unit :=
  live.modify fun l =>
    let state := l.state.step e
    match e with
    | .down .. => { state, start := l.state, trace := if state.dragging then #[e] else #[] }
    | _ => { l with state, trace := if l.trace.isEmpty then #[] else l.trace.push e }

@[export cglean_pointer_down]
def pointerDown (x y : Float) : IO Unit := handle (.down x y)

@[export cglean_pointer_move]
def pointerMove (x y : Float) : IO Unit := handle (.move x y)

@[export cglean_pointer_up]
def pointerUp : IO Unit := handle .up

@[export cglean_render]
def render : IO String := return (← live.get).state.render

-- The number of events in the last drag, or 0 if the last press missed the dot.
@[export cglean_trace_size]
def traceSize : IO UInt32 := return (← live.get).trace.size.toUInt32

-- Replays the last drag once, from where it started, in exact arithmetic or
-- filtered; returns where the point ends up.
@[export cglean_replay]
def replayTrace (exact : UInt8) : IO String := do
  let l ← live.get
  return if exact != 0 then replay (l.start.map CGLean.Filtered.get) l.trace
    else replay l.start l.trace

-- For the native benchmark: the built-in drag, from the initial state.
def useSyntheticTrace : IO Unit :=
  live.set ⟨initialFiltered, initialFiltered, syntheticTrace⟩

end CGLeanWeb.Drag
