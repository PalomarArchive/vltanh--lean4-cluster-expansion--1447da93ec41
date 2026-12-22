module

public import ClusterExpansion.Graph.Basic

/-! # The block of a root

Let `G` be a connected graph on a root `o` and a nonempty set `T` of other points, such that `T` remains
connected when `o` is removed. The *block* of `o` is the set `B` of the points that no single other point
separates from `o`, with `o`. A point outside the block hangs from the point of `B` that separates it
from `o` and is not itself separated from `o`. So `G` consists of a two-connected graph on `o` and `B`
and, for each `b ∈ B`, a connected graph on `b` and the points that hang from it. -/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

/-- **Decomposition at the block of a root.** The left side is the sum of the weights of the connected
graphs on `o` and `T` that remain connected on `T` without `o`. -/
theorem connSum_mul_prod_sub_one (f : Sym2 V → R) {T : Finset V} {o : V} (ho : o ∉ T)
    (hT : T.Nonempty) :
    connSum f T * (∏ i ∈ T, (1 + f s(o, i)) - 1) =
      ∑ B ∈ T.powerset with B.Nonempty, ∑ r ∈ retractions T B,
        twoConnSum f (insert o B) * ∏ b ∈ B, connSum f {x ∈ T | r x = b} := by
  sorry

end SimpleGraph
