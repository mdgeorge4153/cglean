module

public import Mathlib.Data.List.Monad
public import CGLean.Classes.Region
public import CGLean.Geometry.Point2D



variable (k : Type)

/-- An edge, stored under its source, the larger of its endpoints. The flags
say which sides of it are inside the region, facing from the source towards
the target. -/
public structure Edge : Type where
  target   : Point k
  left_in  : Bool -- is the left side of the edge "inside" the region?
  right_in : Bool -- is the right side of the edge "inside" the region?

/--
A region is stored as a map; each vertex in the boundary of the region has a
corresponding key.  The values are lists of edges.  We refer to the source
of an edge as the key under which the edge is stored.

a region r is valid if
 1. the target of every edge is less than the source (in the < order)
 2. the target of every edge has a corresponding vertex in the map
 3. the edges at each source are sorted (by the compare_edges_around order)
 4. the edges and vertices are all interior-disjoint
-/
public structure Arrangement : Type where
  edges : List (Point k × List (Edge k))
  -- TODO: invariants

public def Arrangement.segments (r : Arrangement k) : List (Point k × Point k) :=
  do let (source, edges) ← r.edges
     let edge ← edges
     pure (source, edge.target)

public def Arrangement.vertices (r : Arrangement k) : List (Point k) :=
  List.map Prod.fst r.edges

variable [CommRing k] [LinearOrder k] [IsStrictOrderedRing k]

public instance: HAdd (Arrangement k) (Point k) (Arrangement k) where
  hAdd r offset := {
    edges := do
      let (source, edges) ← r.edges
      pure (source + offset,
        edges.map fun e =>
          {target := e.target + offset, left_in := e.left_in, right_in := e.right_in})
  }

public instance : Region (Arrangement k) (Point k) where
  union := sorry
  inter := sorry
  simplify := sorry
  location := sorry

  vertices := Arrangement.vertices k
  segments := Arrangement.segments k
