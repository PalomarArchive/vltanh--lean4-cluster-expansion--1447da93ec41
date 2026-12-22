module

public import ClusterExpansion.Integral.Recursion
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution

/-! # Mayer's two theorems for formal power series

In powers of the activity `z`, the logarithm of the grand partition function has the integrals over
connected graphs as its coefficients (Mayer's first theorem). In powers of the density `ρ`, the pressure
has the integrals over two-connected graphs as its coefficients (Mayer's second theorem):

`p = ρ - ∑_{k ≥ 2} (k - 1) / k! D_k ρ^k`,

with `D_k` the integral over the two-connected graphs on `k` points, one of them fixed.
-/

@[expose] public section

open Finset MeasureTheory PowerSeries

namespace RepulsiveInteraction

variable {X : Type*} [AddCommGroup X] [MeasurableSpace X] (h : RepulsiveInteraction X)
  (μ : Measure X)

/-- The grand partition function `∑ Z_N z^N / N!`, as a formal power series in the activity. -/
noncomputable def partitionSeries : ℝ⟦X⟧ := .mk fun N ↦ h.configIntegral μ N / N.factorial

/-- The series `∑_{n ≥ 1} c_n z^n / n!` of the pressure in powers of the activity, with `c_n` the
integral over the connected graphs on `n` points, one of them fixed. -/
noncomputable def pressureSeries : ℝ⟦X⟧ :=
  .mk fun n ↦ if n = 0 then 0 else h.clusterIntegral μ (n - 1) / n.factorial

/-- The series `∑_{n ≥ 1} n c_n z^n / n!` of the density in powers of the activity. -/
noncomputable def densitySeries : ℝ⟦X⟧ :=
  .mk fun n ↦ if n = 0 then 0 else h.clusterIntegral μ (n - 1) / (n - 1).factorial

/-- The virial series `ρ - ∑_{k ≥ 2} (k - 1) / k! D_k ρ^k` of the pressure in powers of the density. -/
noncomputable def virialSeries : ℝ⟦X⟧ :=
  .mk fun k ↦ if k = 0 then 0 else if k = 1 then 1 else
    -((k - 1 : ℝ) / k.factorial * h.irreducibleIntegral μ (k - 1))

variable [MeasurableAdd₂ X] [MeasurableNeg X] [SigmaFinite μ] [μ.IsAddLeftInvariant]

/-- **Mayer's first theorem**, for a finite volume: `Ξ' = |X| p' Ξ` as formal power series in the
activity, with `|X|` the volume. Together with `Ξ (0) = 1` this says `Ξ = exp (|X| p)`. -/
theorem derivative_partitionSeries [IsFiniteMeasure μ] :
    derivative (h.partitionSeries μ) =
      PowerSeries.C (μ.real Set.univ) * derivative (h.pressureSeries μ) * h.partitionSeries μ := by
  sorry

/-- The density divided by the activity is `exp (∑_{m ≥ 1} D_{m+1} ρ^m / m!)`. -/
theorem densitySeries_eq (hh : Integrable h μ) :
    h.densitySeries μ = PowerSeries.X * (PowerSeries.exp ℝ).subst
      ((PowerSeries.mk fun m ↦ h.irreducibleIntegral μ m / m.factorial).subst (h.densitySeries μ)) := by
  sorry

/-- **Mayer's second theorem**: the virial series of the pressure, evaluated at the series of the
density, is the series of the pressure. -/
theorem pressureSeries_eq (hh : Integrable h μ) :
    h.pressureSeries μ = (h.virialSeries μ).subst (h.densitySeries μ) := by
  sorry

end RepulsiveInteraction
