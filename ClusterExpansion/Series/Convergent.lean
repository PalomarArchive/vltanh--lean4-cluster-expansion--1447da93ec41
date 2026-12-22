module

public import ClusterExpansion.Series.Formal
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The pressure and the density as functions of the activity

For a repulsive interaction with `C = ∫ |h|`, the series in powers of the activity `z` converge for
`e C z < 1`. At small activities the density increases with the activity, and the pressure is given by
the virial expansion in powers of the density, with a remainder of the next order. -/

@[expose] public section

open Finset MeasureTheory Filter Topology

namespace RepulsiveInteraction

variable {X : Type*} [AddCommGroup X] [MeasurableSpace X] (h : RepulsiveInteraction X)
  (μ : Measure X)

/-- The pressure divided by `kT`, as a function of the activity. -/
noncomputable def pressure (z : ℝ) : ℝ :=
  ∑' n : ℕ, h.clusterIntegral μ n / (n + 1).factorial * z ^ (n + 1)

/-- The density, as a function of the activity. -/
noncomputable def density (z : ℝ) : ℝ :=
  ∑' n : ℕ, h.clusterIntegral μ n / n.factorial * z ^ (n + 1)

/-- The grand partition function `∑ Z_N z^N / N!` in a finite volume. -/
noncomputable def partitionFunction (z : ℝ) : ℝ :=
  ∑' N : ℕ, h.configIntegral μ N / N.factorial * z ^ N

variable [MeasurableAdd₂ X] [MeasurableNeg X] [SigmaFinite μ] [μ.IsAddLeftInvariant]

/-- The series of the density and of the pressure converge absolutely for `e C |z| < 1`. -/
theorem summable_density (hh : Integrable h μ) {z : ℝ} (hz : Real.exp 1 * h.strength μ * |z| < 1) :
    Summable (fun n : ℕ ↦ |h.clusterIntegral μ n / n.factorial * z ^ (n + 1)|) ∧
      Summable (fun n : ℕ ↦ |h.clusterIntegral μ n / (n + 1).factorial * z ^ (n + 1)|) := by
  sorry

/-- The derivative of the pressure with respect to the logarithm of the activity is the density. -/
theorem hasDerivAt_pressure (hh : Integrable h μ) {z : ℝ} (hz0 : 0 < z)
    (hz : Real.exp 1 * h.strength μ * z < 1) :
    HasDerivAt (h.pressure μ) (h.density μ z / z) z := by
  sorry

/-- **Mayer's first theorem** for a finite volume: the logarithm of the grand partition function is the
volume times the series of the pressure. -/
theorem log_partitionFunction [IsFiniteMeasure μ] {z : ℝ} (hz0 : 0 ≤ z)
    (hz : Real.exp 1 * h.strength μ * z < 1) :
    0 < h.partitionFunction μ z ∧
      Real.log (h.partitionFunction μ z) = μ.real Set.univ * h.pressure μ z := by
  sorry

/-- At small activities the density is a strictly increasing function of the activity with a positive
derivative, between `z / 2` and `2 z`. -/
theorem exists_density_strictMono (hh : Integrable h μ) :
    ∃ r > 0, Real.exp 1 * h.strength μ * r < 1 ∧ StrictMonoOn (h.density μ) (Set.Icc 0 r) ∧
      ∀ z ∈ Set.Icc 0 r, z / 2 ≤ h.density μ z ∧ h.density μ z ≤ 2 * z ∧
        ∃ ρ' > 0, HasDerivAt (h.density μ) ρ' z := by
  sorry

/-- **The virial expansion** with its remainder: at small activities the pressure is
`ρ - ∑_{k=2}^m (k - 1) / k! D_k ρ^k` up to a multiple of `ρ^{m+1}`, with `ρ` the density and `D_k` the
integral over the two-connected graphs on `k` points, one of them fixed. -/
theorem exists_virial_remainder (hh : Integrable h μ) (m : ℕ) :
    ∃ r > 0, ∃ K, ∀ z ∈ Set.Icc 0 r,
      |h.pressure μ z - (h.density μ z - ∑ k ∈ Icc 2 m,
        (k - 1 : ℝ) / k.factorial * h.irreducibleIntegral μ (k - 1) * h.density μ z ^ k)| ≤
        K * h.density μ z ^ (m + 1) := by
  sorry

end RepulsiveInteraction
