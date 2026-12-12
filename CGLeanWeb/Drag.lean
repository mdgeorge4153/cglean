/-
Drag-and-drop test for the WebAssembly build: a point that can be dragged with
the mouse, but is kept out of some overlapping convex polygons. Coordinates are
exact, in `ℚ[√2][√3]`: the polygons' corners are irrational. On each move the
dot goes to the nearest point to the cursor that is not inside any polygon.
The polygons' union is computed once, by a sweep line, and prepared for fast
queries (`CGLean.Obstacles`).

The page runs it in filtered arithmetic (`Num = Filtered L`). Each drag is
recorded, and on release replayed through both filtered and exact arithmetic
(`L`), so that the two can be timed against each other.

The state lives here, and the page's JavaScript only forwards pointer events
and displays the SVG that `render` returns (see `web/`).
-/
import CGLean.App.NumberType
import CGLean.Classes.Floatable
import CGLean.Geometry.Obstacles
import CGLean.Data.FilteredOrientation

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
variable {R : Type} [Field R] [LinearOrder R] [CGLean.OrientationOps (Point R)] [Floatable R]
  [ToString R]

open CGLean (ConvexPolygon ConvexUnion Obstacles)

-- Mouse positions, rounded to hundredths of a unit.
def ofFloat (f : Float) : R := (mkRat (f * 100).round.toInt64.toInt 100 : ℚ)

def toFloat (a : R) : Float := Floatable.toFloat a

def mapPoint {S : Type} (f : R → S) (p : Point R) : Point S := toLex (f p.x, f p.y)

variable (R) in
structure State where
  obstacles : ConvexUnion R
  -- `obstacles`, prepared for queries
  queries   : Obstacles R
  point     : Point R
  -- Where the cursor is, relative to the obstacles, at the last move.
  cursor    : Location
  dragging  : Bool

-- Coordinates are SVG user units; the page's viewBox is 0 0 400 400. Each piece
-- is counterclockwise for `orientation`; the page's y axis points down, so they
-- appear clockwise on screen. The first two overlap in an L, sharing a corner
-- and two collinear edges; the next two overlap; the last is on its own.
def initial (sqrt2 sqrt3 : R) : State R :=
  let obstacles : ConvexUnion R := ⟨[
      [(30, 30), (130, 30), (130, 60), (30, 60)],
      [(30, 30), (60, 30), (60, 120), (30, 120)],
      [(163, 98), (205, 133), (163, 167), (120, 133)],
      [(40, 160), (150, 40), (240, 200)],
      [(255, 52), (240, 72), (212, 72), (198, 52), (212, 32), (240, 32)]
    ].map fun vs => ⟨vs.map fun ((u, v) : ℕ × ℕ) => toLex (u * sqrt2, v * sqrt3)⟩⟩
  { obstacles, queries := .ofUnion obstacles, point := toLex (20 * sqrt2, 20 * sqrt3),
    cursor := .outside, dragging := false }

-- Radius of the dot, in SVG units; also how close a press must be to grab it.
def radius : Float := 10

-- A cursor coordinate, held to where the whole dot is still on the canvas, so
-- that it can't be dragged off it. The obstacles are well inside these bounds,
-- so the dot still goes to the nearest point not inside them.
def onCanvas (c : Float) : Float := max radius (min (400 - radius) c)

inductive Event where
  | down (x y : Float)
  | move (x y : Float)
  | up

-- On a move, the dot goes to the point of the canvas nearest the cursor that
-- is not inside any obstacle (`Obstacles.closestNotInside`).
def State.step (s : State R) : Event → State R
  | .down x y =>
    let dx := toFloat s.point.x - x
    let dy := toFloat s.point.y - y
    { s with dragging := Float.sqrt (dx * dx + dy * dy) ≤ radius }
  | .move x y =>
    if s.dragging then
      let p : Point R := toLex (ofFloat (onCanvas x), ofFloat (onCanvas y))
      { s with point := s.queries.closestNotInside p, cursor := s.queries.locate p }
    else s
  | .up => { s with dragging := false }

def locationName : Location → String
  | .inside => "inside"
  | .boundary => "on the boundary"
  | .outside => "outside"

def State.render (s : State R) : String :=
  let p := s.point
  let fill := if s.dragging then "#c33" else "#33c"
  let shade := match s.cursor with
    | .inside => "#fdd"
    | .boundary => "#dfd"
    | .outside => "#eee"
  let pt (q : Point R) := s!"{toFloat q.x},{toFloat q.y}"
  let polygon (P : ConvexPolygon R) :=
    s!"<polygon points='{" ".intercalate (P.vertices.map pt)}' \
      fill='{shade}' fill-opacity='0.8' stroke='#888' stroke-width='2'/>"
  "".intercalate (s.obstacles.pieces.map polygon) ++
  s!"<circle cx='{toFloat p.x}' cy='{toFloat p.y}' r='{radius}' fill='{fill}'/>\
    <text x='10' y='370' font-size='14'>cursor {locationName s.cursor}</text>\
    <text x='10' y='390' font-size='14'>({p.x}, {p.y})</text>"

-- The obstacles are prepared again, in `S`.
def State.map {S : Type} [Field S] [LinearOrder S] (f : R → S) (s : State R) : State S :=
  let obstacles := s.obstacles.map f
  ⟨obstacles, .ofUnion obstacles, mapPoint f s.point, s.cursor, s.dragging⟩

-- Runs `trace` from `s`, and shows where the point ends up.
def replay (s : State R) (trace : Array Event) : String :=
  let p := (trace.foldl State.step s).point
  s!"({p.x}, {p.y})"

end

/-! ## The live demo, and replays -/

def initialFiltered : State Num := initial (.ofValue ⟨⟨0, 1⟩, 0⟩) (.ofValue ⟨0, 1⟩)

-- A drag for the native benchmark (Bench.lean): press on the dot, then circle
-- around the canvas, in and out of the obstacles.
def syntheticTrace : Array Event := Id.run do
  let mut t := #[.down 28.28 34.64]
  for i in [0:2000] do
    let a := i.toFloat / 50
    let r := 20 + 160 * (Float.sin (a / 7)).abs
    t := t.push (.move (200 + r * Float.cos a) (200 + r * Float.sin a))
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
