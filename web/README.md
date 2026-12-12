CGLean in the browser
=====================

An experiment in running CGLean's Lean code in a web page, compiled to
WebAssembly. Currently a drag-and-drop test: a point dragged with the mouse,
kept out of some overlapping convex polygons, with exact coordinates in CGLean's number type
`Filtered ℚ[√2][√3]` (`CGLeanWeb/Drag.lean`).


Building
--------

    brew install emscripten
    lake exe cache get
    web/build.sh
    python3 -m http.server -d web 8000     # then open http://localhost:8000

With `ccache` installed (`brew install ccache`), compiles go through it, which
helps after switching branches. The first run takes a few minutes and caches its work in
`.lake/wasm-v<version>/`; later runs take seconds.

The blueprint embeds the demo in its Applications chapter. To build both and
serve the blueprint locally, with the demo in place:

    scripts/serve-blueprint.sh              # --no-demo to reuse web/dist


Benchmark
---------

The page runs the demo in filtered arithmetic (`Filtered ℚ[√2][√3]`). Each
drag is recorded, and when it ends, replayed from where it started in filtered
arithmetic, and also in exact (`ℚ[√2][√3]`) arithmetic if the checkbox is on;
the times appear below the canvas. The exact replay is off by default, since it
freezes the page for a few seconds after a long drag.
Browsers coarsen timers to 5–100 µs, so each replay is repeated until it takes
at least 20 ms, and each arithmetic keeps its best of three rounds. The same
comparison runs natively on a built-in drag with

    lake build demo-bench && .lake/build/bin/demo-bench [replays]


Prototypes
----------

`prototypes/` holds standalone pages that the demo may later draw on. They
aren't built, and nothing links to them, but CI publishes them beside the demo,
under `demo/prototypes/`; locally, open one directly in a browser.

    prototypes/merging-texture.html   an animated WebGL texture for the
                                      draggable shapes: a dragged shape
                                      splits off from the shared texture,
                                      and merges back in when dropped


How it fits together
--------------------

    CGLeanWeb/Drag.lean   state, event handlers and SVG rendering, in Lean;
                          `@[export]` gives the handlers C names
    CGLeanWeb/Bench.lean  the benchmark, natively
    web/glue.c            starts Lean's runtime; unwraps IO results for JS
    web/main.js           forwards pointer events, displays the returned SVG
    web/build.sh          the whole pipeline (below)
    web/prune.py          chooses the modules to link
    web/borrowed.c        functions borrowed from modules prune.py cuts

`build.sh`:

1. Builds Lean's C++ runtime and libuv with Emscripten. Lean doesn't
   publish a WebAssembly build; an out-of-date WebAssembly-only stub in its
   source is patched so that it compiles.
2. Generates C for Lean's core libraries `Init` and `Std` with the installed
   `lean`.
3. Runs Lake, which builds the .olean files and emits C for this package. The
   C for Mathlib and the other dependencies comes with their build cache.
4. Runs `prune.py`, then compiles the chosen C files with `emcc` and links them.

**Pruning.** Each compiled module has an initializer, which calls those of
the modules it imports. Followed naively from `Drag`, that pulls in all of
Lean's elaborator: Mathlib's definition files `public import` tactics (for
attributes like `@[to_dual]`, and for proofs), and a tactic's implementation
is runtime code of its module. Lean's module system splits each initializer
into a runtime and a meta half, but that doesn't help here, since these are
ordinary imports.

`prune.py` follows only the runtime halves, and cuts the chain at tactic and
elaborator modules (`Lean.*`, `Mathlib.Tactic.*`, Aesop, ...), whose
initializers become no-ops and which aren't linked. That takes the build from
about 2,400 modules and a 70 MB `.wasm` (which also needed Lean's C++ kernel,
and still didn't start) to about 940 modules and under 1 MB for ℚ[√2] alone.
With `NumberType` it is about 3,000 modules and 2 MB, since LeanCert's
interval arithmetic imports much of Mathlib's analysis library.

Files outside the module system (LeanCert, and the CGLean files that import
it, `Drag` included) have only a combined initializer. `prune.py` rewrites
their C to call the runtime halves of their imports instead.

If linked code does use something from a cut module, the link fails with an
undefined symbol. So far that has happened only for specializations that
Lean's compiler shares between modules; see `borrowed.c` (empty at the
moment).

Upstream changes that would make pruning unnecessary: Mathlib using
`meta import` for tactics used only at elaboration time, or Lean running only
the initializers of imports that compiled code actually references.
