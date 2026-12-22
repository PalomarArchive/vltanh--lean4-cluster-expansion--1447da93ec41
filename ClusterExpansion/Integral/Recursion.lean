module

public import ClusterExpansion.Graph.Block
public import ClusterExpansion.Graph.Component
public import ClusterExpansion.Integral.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Recursions for the cluster integrals

The identities between sums over graphs, integrated over the positions of the particles. The integral of
the sum over the connected graphs on a set of particles, one of them fixed, does not depend on the
position of that one, because the interaction and the measure are invariant under translations. So the
integrals of products over graphs that share one particle are products of integrals. -/

@[expose] public section

open Finset MeasureTheory

namespace RepulsiveInteraction

variable {X : Type*} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X]
  (h : RepulsiveInteraction X) (μ : Measure X) [SigmaFinite μ] [μ.IsAddLeftInvariant]

@[simp] theorem clusterIntegral_zero : h.clusterIntegral μ 0 = 1 := by
  sorry

@[simp] theorem irreducibleIntegral_zero : h.irreducibleIntegral μ 0 = 0 := by
  sorry

/-- The integral of the sum over the connected graphs on a finite set `S` of particles, one of which is
at the point `a`, depends only on the number of the others. -/
theorem integral_connSum_eq {V : Type*} [Fintype V] [DecidableEq V] (o : V) (a : X) :
    ∫ y : {i // i ≠ o} → X,
        SimpleGraph.connSum (h.edge fun i ↦ if hi : i = o then a else y ⟨i, hi⟩) univ
          ∂Measure.pi (fun _ ↦ μ) = h.clusterIntegral μ (Fintype.card V - 1) := by
  sorry

/-- The same for the sum over the two-connected graphs. -/
theorem integral_twoConnSum_eq {V : Type*} [Fintype V] [DecidableEq V] (o : V) (a : X) :
    ∫ y : {i // i ≠ o} → X,
        SimpleGraph.twoConnSum (h.edge fun i ↦ if hi : i = o then a else y ⟨i, hi⟩) univ
          ∂Measure.pi (fun _ ↦ μ) = h.irreducibleIntegral μ (Fintype.card V - 1) := by
  sorry

/-- **The bound for the cluster integrals.** The integral of the absolute value of the sum over the
connected graphs on `n + 1` particles is at most `(n + 1)^{n - 1} Cⁿ`, with `C` the integral of `|h|`:
the number of the trees on `n + 1` points times `Cⁿ`. -/
theorem integral_abs_connSum_le (hh : Integrable h μ) (n : ℕ) :
    Integrable (fun y : Fin n → X ↦
        SimpleGraph.connSum (h.edge (Fin.cons 0 y : Fin (n + 1) → X)) univ)
        (Measure.pi fun _ ↦ μ) ∧
      ∫ y : Fin n → X, |SimpleGraph.connSum (h.edge (Fin.cons 0 y : Fin (n + 1) → X)) univ|
        ∂Measure.pi (fun _ ↦ μ) ≤ ((n : ℝ) + 1) ^ (n - 1) * h.strength μ ^ n := by
  sorry

theorem abs_clusterIntegral_le (hh : Integrable h μ) (n : ℕ) :
    |h.clusterIntegral μ n| ≤ ((n : ℝ) + 1) ^ (n - 1) * h.strength μ ^ n := by
  sorry

/-- The recursion for the configuration integrals: the particle `0` is in a cluster of `k + 1`
particles, and the others are free. -/
theorem configIntegral_succ [IsFiniteMeasure μ] (n : ℕ) :
    h.configIntegral μ (n + 1) = μ.real Set.univ * ∑ k ∈ range (n + 1),
      (n.choose k : ℝ) * h.clusterIntegral μ k * h.configIntegral μ (n - k) := by
  sorry

/-- The integral of the sum over the connected graphs on the origin and `n` other particles that remain
connected when the origin is removed. -/
noncomputable def branchIntegral (n : ℕ) : ℝ :=
  ∫ y : Fin n → X, SimpleGraph.connSum (h.edge y) univ * (∏ i, (1 + h (y i)) - 1)
    ∂Measure.pi fun _ ↦ μ

/-- The recursion for the cluster integrals: the branch at the origin that has the particle `1` has
`k + 1` particles, and the other particles form a cluster with the origin. -/
theorem clusterIntegral_succ (hh : Integrable h μ) (n : ℕ) :
    h.clusterIntegral μ (n + 1) = ∑ k ∈ range (n + 1),
      (n.choose k : ℝ) * h.branchIntegral μ (k + 1) * h.clusterIntegral μ (n - k) := by
  sorry

/-- A branch at the origin is a two-connected graph on the origin and a set `B` of other particles, with
a cluster at each particle of `B`. -/
theorem branchIntegral_eq (hh : Integrable h μ) {n : ℕ} (hn : n ≠ 0) :
    h.branchIntegral μ n = ∑ B : Finset (Fin n) with B.Nonempty, ∑ r ∈ SimpleGraph.retractions univ B,
      h.irreducibleIntegral μ #B * ∏ b ∈ B, h.clusterIntegral μ (#{x | r x = b} - 1) := by
  sorry

end RepulsiveInteraction
