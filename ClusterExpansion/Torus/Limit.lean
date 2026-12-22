module

public import ClusterExpansion.Series.Convergent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # The thermodynamic limit

A gas in a periodic cube of side `L` in dimension `D`, with a repulsive interaction of finite range. In
the limit of large `L` the logarithm of the grand partition function, divided by the volume, tends to the
pressure as a function of the activity. In the limit of a large number `N` of particles with a fixed
volume per particle, the logarithm of the configuration integral, divided by `N`, tends to a function of
the volume per particle, and the derivative of this function, the pressure, has the virial expansion. -/

@[expose] public section

open Finset MeasureTheory Filter Topology

namespace RepulsiveInteraction

variable {D : ℕ}

/-- `hL` is the interaction `h` on the periodic cube of side `L`: its value at a point of the cube of
side `L` centred at the origin is that of `h`. -/
def IsPeriodization {L : ℝ} (h : RepulsiveInteraction (Fin D → ℝ))
    (hL : RepulsiveInteraction (Fin D → AddCircle L)) : Prop :=
  ∀ x : Fin D → ℝ, (∀ k, |x k| ≤ L / 2) → hL (fun k ↦ (x k : AddCircle L)) = h x

variable {h : RepulsiveInteraction (Fin D → ℝ)} {a : ℝ}

/-- In a cube that is large compared with the range `a` of the interaction and the number of the
particles, the cluster integrals are those of the space. -/
theorem clusterIntegral_periodization (ha : ∀ x : Fin D → ℝ, (∃ k, a ≤ |x k|) → h x = 0) (n : ℕ)
    {L : ℝ} [Fact (0 < L)] (hL : 4 * (n + 1) * a < L)
    {h' : RepulsiveInteraction (Fin D → AddCircle L)} (hh' : IsPeriodization h h') :
    h'.clusterIntegral volume n = h.clusterIntegral volume n := by
  sorry

/-- **The thermodynamic limit of the grand canonical ensemble.** -/
theorem tendsto_log_partitionFunction (hD : 0 < D) (ha0 : 0 < a)
    (ha : ∀ x : Fin D → ℝ, (∃ k, a ≤ |x k|) → h x = 0)
    (h' : ∀ L : ℝ, RepulsiveInteraction (Fin D → AddCircle L))
    (hh' : ∀ L, 2 * a < L → IsPeriodization h (h' L))
    {z : ℝ} (hz0 : 0 ≤ z) (hz : Real.exp 1 * h.strength volume * z < 1)
    {L : ℕ → ℝ} [∀ k, Fact (0 < L k)] (hL : Tendsto L atTop atTop) :
    Tendsto (fun k ↦ Real.log ((h' (L k)).partitionFunction volume z) / L k ^ D) atTop
      (𝓝 (h.pressure volume z)) := by
  sorry

/-- **The thermodynamic limit of the canonical ensemble**, at small activities: when the number of the
particles divided by the volume tends to the density `ρ (z)`, the logarithm of `Z_N / N!` divided by the
volume tends to `p (z) - ρ (z) log z`. -/
theorem exists_tendsto_log_configIntegral (hD : 0 < D) (ha0 : 0 < a)
    (ha : ∀ x : Fin D → ℝ, (∃ k, a ≤ |x k|) → h x = 0)
    (h' : ∀ L : ℝ, RepulsiveInteraction (Fin D → AddCircle L))
    (hh' : ∀ L, 2 * a < L → IsPeriodization h (h' L)) :
    ∃ r > 0, ∀ z ∈ Set.Ioo 0 r, ∀ (N : ℕ → ℕ) (L : ℕ → ℝ) [∀ k, Fact (0 < L k)],
      Tendsto L atTop atTop →
      Tendsto (fun k ↦ (N k : ℝ) / L k ^ D) atTop (𝓝 (h.density volume z)) →
      Tendsto (fun k ↦ Real.log ((h' (L k)).configIntegral volume (N k) / (N k).factorial) / L k ^ D)
        atTop (𝓝 (h.pressure volume z - h.density volume z * Real.log z)) := by
  sorry

/-- **The virial expansion of the equation of state.** For `N` particles in a periodic cube of volume
`N v`, the logarithm of `Z_N / N!` divided by `N` tends, for every large enough volume `v` per particle,
to a limit `F (v)` as `N → ∞`. The derivative of `F` is the pressure `P` divided by `kT`, and
`P v / kT = 1 - ∑_{k=2}^m (k - 1) / k! D_k v^{-(k-1)}` up to a multiple of `v^{-m}`. -/
theorem exists_virial_expansion (hD : 0 < D) (ha0 : 0 < a)
    (ha : ∀ x : Fin D → ℝ, (∃ k, a ≤ |x k|) → h x = 0)
    (h' : ∀ L : ℝ, RepulsiveInteraction (Fin D → AddCircle L))
    (hh' : ∀ L, 2 * a < L → IsPeriodization h (h' L)) :
    ∃ v₀ > 0, ∃ F P : ℝ → ℝ,
      (∀ v > v₀, ∀ (L : ℕ → ℝ) [∀ N, Fact (0 < L N)], (∀ᶠ N in atTop, L N ^ D = N * v) →
        Tendsto (fun N : ℕ ↦ Real.log ((h' (L N)).configIntegral volume N / N.factorial) / N) atTop
          (𝓝 (F v))) ∧
      (∀ v > v₀, HasDerivAt F (P v) v) ∧
      ∀ m : ℕ, ∃ K, ∀ v > v₀, |P v * v - (1 - ∑ k ∈ Icc 2 m,
        (k - 1 : ℝ) / k.factorial * h.irreducibleIntegral volume (k - 1) * (v⁻¹) ^ (k - 1))| ≤
          K * (v⁻¹) ^ m := by
  sorry

end RepulsiveInteraction
