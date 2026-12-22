module

public import ClusterExpansion.Defs

/-! # Retractions of a set of points

The maps that attach the points of a set to the points of a subset. They describe how the parts of a
graph hang from a two-connected graph. -/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The maps that send each point of `S` to a point of `B`, fix the points of `B`, and, so that each
is counted once, fix the points outside `S`. For `B ⊆ S` they are the retractions of `S` onto `B`.
-/
def retractions (S B : Finset V) : Finset (V → V) :=
  {r | (∀ x ∈ S, r x ∈ B) ∧ (∀ b ∈ B, r b = b) ∧ ∀ x ∉ S, r x = x}

end SimpleGraph
