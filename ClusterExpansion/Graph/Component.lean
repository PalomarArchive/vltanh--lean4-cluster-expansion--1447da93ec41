module

public import ClusterExpansion.Graph.Basic

/-! # Graphs and their connected components

The product of `1 + f e` over the pairs of points is the sum of the weights of all graphs. Splitting off
the component of a point expresses it by the sums over connected graphs, and splitting off the component
of a point after a root has been removed expresses the sum over the connected graphs by sums over
connected graphs on fewer points. -/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

open scoped Classical in
/-- The product of `1 + f e` over the pairs of points of `S` is the sum of the weights of the graphs
on `S`. -/
theorem pairProd_eq_sum_weight (f : Sym2 V → R) (S : Finset V) :
    pairProd f S = ∑ G : SimpleGraph V with ∀ x y, G.Adj x y → x ∈ S, G.weight f := by
  sorry

@[simp]
theorem connSum_empty (f : Sym2 V → R) : connSum f ∅ = 0 := by
  sorry

@[simp]
theorem connSum_singleton (f : Sym2 V → R) (i : V) : connSum f {i} = 1 := by
  sorry

/-- **Splitting off a component.** For a point `i` of `S`, a graph on `S` is a connected graph on the
component `T` of `i` and a graph on the other points. -/
theorem pairProd_eq_sum_connSum_mul (f : Sym2 V → R) {S : Finset V} {i : V} (hi : i ∈ S) :
    pairProd f S = ∑ T ∈ S.powerset with i ∈ T, connSum f T * pairProd f (S \ T) := by
  sorry

/-- **Splitting off a branch at a root.** Let `o` be a point outside `S` and `j` a point of `S`. A
connected graph on `S` with the root `o` is a connected graph on the component `T` of `j` after the
removal of `o`, at least one edge from `o` to `T`, and a connected graph on `o` and the points outside
`T`. -/
theorem connSum_insert (f : Sym2 V → R) {S : Finset V} {o j : V} (ho : o ∉ S) (hj : j ∈ S) :
    connSum f (insert o S) = ∑ T ∈ S.powerset with j ∈ T,
      connSum f T * (∏ i ∈ T, (1 + f s(o, i)) - 1) * connSum f (insert o (S \ T)) := by
  sorry

/-- The sum over the connected graphs is unchanged when the points are renamed. -/
theorem connSum_map {W : Type*} [Fintype W] [DecidableEq W] (φ : V ↪ W) (f : Sym2 W → R)
    (S : Finset V) : connSum f (S.map φ) = connSum (fun e ↦ f (e.map φ)) S := by
  sorry

/-- The sum over the two-connected graphs is unchanged when the points are renamed. -/
theorem twoConnSum_map {W : Type*} [Fintype W] [DecidableEq W] (φ : V ↪ W) (f : Sym2 W → R)
    (S : Finset V) : twoConnSum f (S.map φ) = twoConnSum (fun e ↦ f (e.map φ)) S := by
  sorry

/-- The product over the pairs is unchanged when the points are renamed. -/
theorem pairProd_map {W : Type*} [Fintype W] [DecidableEq W] (φ : V ↪ W) (f : Sym2 W → R)
    (S : Finset V) : pairProd f (S.map φ) = pairProd (fun e ↦ f (e.map φ)) S := by
  sorry

end SimpleGraph
