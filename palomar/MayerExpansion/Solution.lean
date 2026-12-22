module

public import ClusterExpansion

/-! # Solution: Mayer's cluster and virial expansions

Each theorem of `MayerExpansion.Challenge`, word for word, with its proof from the library. The two
modules have the same definitions, those of `ClusterExpansion.Defs`. -/

@[expose] public section

namespace MayerExpansionChallenge

open Finset MeasureTheory Filter Topology RepulsiveInteraction

section Graphs

/-- **The sum over all graphs**: the product of `1 + f e` over the pairs of points of `S` is the sum
of the weights of the graphs whose edges join points of `S`. -/
theorem pairProd_eq_sum_weight {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]
    (f : Sym2 V → R) (S : Finset V)
    [DecidablePred fun G : SimpleGraph V ↦ ∀ ⦃x y⦄, G.Adj x y → x ∈ S] :
    SimpleGraph.pairProd f S =
      ∑ G : SimpleGraph V with ∀ ⦃x y⦄, G.Adj x y → x ∈ S, G.weight f := by
  convert SimpleGraph.pairProd_eq_sum_weight f S

end Graphs

section Series

variable {X : Type*} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X]
  (h : RepulsiveInteraction X) (μ : Measure X) [SigmaFinite μ] [μ.IsAddLeftInvariant]

/-- **Mayer's first theorem**, for a finite volume: `Ξ' = |X| p' Ξ` as formal power series in the
activity, with `|X|` the volume. Together with `Ξ (0) = 1` this says `Ξ = exp (|X| p)`. -/
theorem mayer_first [IsFiniteMeasure μ] :
    PowerSeries.derivative (h.partitionSeries μ) =
      PowerSeries.C (μ.real Set.univ) * PowerSeries.derivative (h.pressureSeries μ) *
        h.partitionSeries μ :=
  h.derivative_partitionSeries μ

/-- **Mayer's second theorem**: the virial series of the pressure, evaluated at the series of the
density, is the series of the pressure. -/
theorem mayer_second (hh : Integrable h μ) :
    h.pressureSeries μ = (h.virialSeries μ).subst (h.densitySeries μ) :=
  h.pressureSeries_eq μ hh

/-- **Convergence** for `0 ≤ z` and `e C z < 1`, with `C = ∫ |h|`: in a finite volume the logarithm
of the grand partition function is the volume times the pressure. -/
theorem log_partitionFunction [IsFiniteMeasure μ] {z : ℝ} (hz0 : 0 ≤ z)
    (hz : Real.exp 1 * h.strength μ * z < 1) :
    0 < h.partitionFunction μ z ∧
      Real.log (h.partitionFunction μ z) = μ.real Set.univ * h.pressure μ z :=
  h.log_partitionFunction μ hz0 hz

/-- **The virial expansion with its remainder**: at small activities the pressure is the virial
polynomial of the density of any degree `m`, up to a multiple of the power `m + 1` of the density.
The range of activities does not depend on `m`. -/
theorem virial_remainder (hh : Integrable h μ) :
    ∃ r > 0, ∀ m : ℕ, ∃ K, ∀ z ∈ Set.Icc 0 r,
      |h.pressure μ z - (h.density μ z - ∑ k ∈ Icc 2 m,
        (k - 1 : ℝ) / k.factorial * h.irreducibleIntegral μ (k - 1) * h.density μ z ^ k)| ≤
        K * h.density μ z ^ (m + 1) :=
  h.exists_virial_remainder μ hh

/-- **Convergence of the virial series**: at small activities the virial series converges absolutely
at the density, and its sum is the pressure. -/
theorem virial_convergence (hh : Integrable h μ) :
    ∃ r > 0, ∀ z ∈ Set.Icc 0 r,
      Summable (fun k ↦ |PowerSeries.coeff k (h.virialSeries μ) * h.density μ z ^ k|) ∧
      h.pressure μ z = ∑' k, PowerSeries.coeff k (h.virialSeries μ) * h.density μ z ^ k :=
  h.exists_hasSum_virial μ hh

end Series

section Limit

variable {D : ℕ} {h : RepulsiveInteraction (Fin D → ℝ)} {a : ℝ}

/-- **Periodizations exist**: an interaction of range `a` on the space has a periodization on every
periodic cube of side more than `2 a`, so the hypotheses of the next two theorems can be satisfied.
-/
theorem exists_periodization (ha : ∀ x : Fin D → ℝ, (∃ k, a ≤ |x k|) → h x = 0) :
    ∃ h' : ∀ L : ℝ, RepulsiveInteraction (Fin D → AddCircle L),
      ∀ L, 2 * a < L → IsPeriodization h (h' L) :=
  RepulsiveInteraction.exists_periodization ha

/-- **The thermodynamic limit of the grand canonical ensemble**, for an interaction of finite range
in a periodic cube of side `L`, as `L → ∞`. -/
theorem grandCanonical_limit (ha : ∀ x : Fin D → ℝ, (∃ k, a ≤ |x k|) → h x = 0)
    (h' : ∀ L : ℝ, RepulsiveInteraction (Fin D → AddCircle L))
    (hh' : ∀ L, 2 * a < L → IsPeriodization h (h' L))
    {z : ℝ} (hz0 : 0 ≤ z) (hz : Real.exp 1 * h.strength volume * z < 1)
    {L : ℕ → ℝ} [∀ k, Fact (0 < L k)] (hL : Tendsto L atTop atTop) :
    Tendsto (fun k ↦ Real.log ((h' (L k)).partitionFunction volume z) / L k ^ D) atTop
      (𝓝 (h.pressure volume z)) :=
  tendsto_log_partitionFunction ha h' hh' hz0 hz hL

/-- **The virial expansion of the equation of state.** For `N` particles in a periodic cube of
volume `N v`, the logarithm of `Z_N / N!` divided by `N` tends, for every large enough volume `v`
per particle, to a limit `F (v)` as `N → ∞`. The derivative `P` of `F` is the pressure divided by
`kT`, and `P (v) v = 1 - ∑_{k ≥ 2} (k - 1) / k! D_k v^{-(k-1)}`, where the series converges
absolutely; in the statement its index is `k - 2`. For every `m`, the sum of the terms with `k ≤ m`
gives `P (v) v` up to a multiple of `v^{-m}`. -/
theorem virial_expansion (hD : 0 < D)
    (ha : ∀ x : Fin D → ℝ, (∃ k, a ≤ |x k|) → h x = 0)
    (h' : ∀ L : ℝ, RepulsiveInteraction (Fin D → AddCircle L))
    (hh' : ∀ L, 2 * a < L → IsPeriodization h (h' L)) :
    ∃ v₀ > 0, ∃ F P : ℝ → ℝ,
      (∀ v > v₀, ∀ (L : ℕ → ℝ) [∀ N, Fact (0 < L N)], (∀ᶠ N in atTop, L N ^ D = N * v) →
        Tendsto (fun N : ℕ ↦ Real.log ((h' (L N)).configIntegral volume N / N.factorial) / N) atTop
          (𝓝 (F v))) ∧
      (∀ v > v₀, HasDerivAt F (P v) v) ∧
      (∀ v > v₀,
        Summable (fun k : ℕ ↦ |(k + 1 : ℝ) / (k + 2).factorial *
          h.irreducibleIntegral volume (k + 1) * (v⁻¹) ^ (k + 1)|) ∧
        P v * v = 1 - ∑' k : ℕ, (k + 1 : ℝ) / (k + 2).factorial *
          h.irreducibleIntegral volume (k + 1) * (v⁻¹) ^ (k + 1)) ∧
      ∀ m : ℕ, ∃ K, ∀ v > v₀, |P v * v - (1 - ∑ k ∈ Icc 2 m,
        (k - 1 : ℝ) / k.factorial * h.irreducibleIntegral volume (k - 1) * (v⁻¹) ^ (k - 1))| ≤
          K * (v⁻¹) ^ m :=
  exists_virial_expansion hD ha h' hh'

end Limit

end MayerExpansionChallenge
