module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.Pi

/-! # Connected and two-connected graphs on a set of points, with weights

All graphs are graphs on one finite type `V`; a graph on a set `S` of points is a graph on `V` whose
edges join points of `S`. Each edge `e` has a weight `f e`, and the weight of a graph is the product of
the weights of its edges.

## Main definitions

* `SimpleGraph.IsConnectedOn`, `SimpleGraph.IsTwoConnectedOn`: the graphs on `S` that are connected on
  `S`, and those that remain connected when any one point is removed.
* `SimpleGraph.weight`: the product of the weights of the edges.
* `SimpleGraph.connSum`, `SimpleGraph.twoConnSum`: the sums of the weights of the connected and of the
  two-connected graphs on `S`.
* `SimpleGraph.pairProd`: the product of `1 + f e` over the pairs `e` of points of `S`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V : Type*}

/-- `G` is a graph on the points of `S`, and connects them. -/
def IsConnectedOn (G : SimpleGraph V) (S : Finset V) : Prop :=
  (∀ ⦃x y⦄, G.Adj x y → x ∈ S) ∧ S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, G.Reachable x y

/-- `G` is a graph on the points of `S`, which are at least two, and it connects them and remains
connected on the other points when any one of them is removed. The graph with one edge is
two-connected on its two points. -/
def IsTwoConnectedOn [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  2 ≤ #S ∧ G.IsConnectedOn S ∧ ∀ v ∈ S, (G.deleteIncidenceSet v).IsConnectedOn (S.erase v)

variable [Fintype V] {R : Type*} [CommRing R]

open scoped Classical in
/-- The weight of a graph: the product of the weights of its edges. -/
noncomputable def weight (f : Sym2 V → R) (G : SimpleGraph V) : R := ∏ e ∈ G.edgeFinset, f e

open scoped Classical in
/-- The sum of the weights of the connected graphs on `S` (the Ursell function of the points of
`S`). -/
noncomputable def connSum (f : Sym2 V → R) (S : Finset V) : R :=
  ∑ G : SimpleGraph V with G.IsConnectedOn S, G.weight f

variable [DecidableEq V]

open scoped Classical in
/-- The sum of the weights of the two-connected graphs on `S`. -/
noncomputable def twoConnSum (f : Sym2 V → R) (S : Finset V) : R :=
  ∑ G : SimpleGraph V with G.IsTwoConnectedOn S, G.weight f

/-- The product of `1 + f e` over the pairs `e` of two different points of `S`. -/
def pairProd (f : Sym2 V → R) (S : Finset V) : R := ∏ e ∈ S.sym2 with ¬ e.IsDiag, (1 + f e)

/-- The maps that send each point of `S` to a point of `B`, fix the points of `B`, and, so that each
is counted once, fix the points outside `S`. For `B ⊆ S` they are the retractions of `S` onto `B`. -/
def retractions (S B : Finset V) : Finset (V → V) :=
  {r | (∀ x ∈ S, r x ∈ B) ∧ (∀ b ∈ B, r b = b) ∧ ∀ x ∉ S, r x = x}

end SimpleGraph
