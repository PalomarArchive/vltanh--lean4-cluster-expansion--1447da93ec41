module

public import ClusterExpansion.Series.Convergent
public import ClusterExpansion.Torus.Periodization
public import Mathlib.Analysis.Normed.Group.Tannery

/-! # The thermodynamic limit of the grand canonical ensemble

By Mayer's first theorem, the logarithm of the grand partition function of a gas in a periodic cube,
divided by the volume, is a series whose terms are cluster integrals. Each of them is equal to that
of the space when the cube is large, and the bound by the number of trees dominates the series
uniformly in the side of the cube. -/

@[expose] public section

open Finset MeasureTheory Filter Topology

namespace RepulsiveInteraction

variable {D : ℕ} {h : RepulsiveInteraction (Fin D → ℝ)} {a : ℝ}

/-- The bound for the terms of the series of the pressure is summable. -/
private theorem summable_tree_bound {C z : ℝ} (hC : 0 ≤ C) (hz0 : 0 ≤ z)
    (hz : Real.exp 1 * C * z < 1) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (n - 1) * C ^ n / (n + 1).factorial * z ^ (n + 1) := by
  have hgeom : Summable fun n : ℕ ↦ Real.exp 1 * z * (Real.exp 1 * C * z) ^ n :=
    (summable_geometric_of_lt_one (by positivity) hz).mul_left _
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hgeom
  have h1 : ((n : ℝ) + 1) ^ (n - 1) / (n + 1).factorial ≤ Real.exp 1 ^ (n + 1) := by
    calc ((n : ℝ) + 1) ^ (n - 1) / (n + 1).factorial
        ≤ ((n : ℝ) + 1) ^ (n + 1) / (n + 1).factorial := by
          gcongr
          · linarith [n.cast_nonneg (α := ℝ)]
          · lia
      _ ≤ Real.exp ((n : ℝ) + 1) := Real.pow_div_factorial_le_exp _ (by positivity) _
      _ = _ := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
  calc ((n : ℝ) + 1) ^ (n - 1) * C ^ n / (n + 1).factorial * z ^ (n + 1)
      = ((n : ℝ) + 1) ^ (n - 1) / (n + 1).factorial * (C ^ n * z ^ (n + 1)) := by ring
    _ ≤ Real.exp 1 ^ (n + 1) * (C ^ n * z ^ (n + 1)) := by gcongr
    _ = _ := by ring

set_option linter.unusedVariables false in
/-- **The thermodynamic limit of the grand canonical ensemble.** -/
theorem tendsto_log_partitionFunction (hD : 0 < D) (ha0 : 0 < a)
    (ha : ∀ x : Fin D → ℝ, (∃ k, a ≤ |x k|) → h x = 0)
    (h' : ∀ L : ℝ, RepulsiveInteraction (Fin D → AddCircle L))
    (hh' : ∀ L, 2 * a < L → IsPeriodization h (h' L))
    {z : ℝ} (hz0 : 0 ≤ z) (hz : Real.exp 1 * h.strength volume * z < 1)
    {L : ℕ → ℝ} [∀ k, Fact (0 < L k)] (hL : Tendsto L atTop atTop) :
    Tendsto (fun k ↦ Real.log ((h' (L k)).partitionFunction volume z) / L k ^ D) atTop
      (𝓝 (h.pressure volume z)) := by
  have hC : 0 ≤ h.strength volume := integral_nonneg fun x ↦ abs_nonneg _
  have hlim : Tendsto (fun k ↦ (h' (L k)).pressure volume z) atTop (𝓝 (h.pressure volume z)) := by
    unfold pressure
    refine tendsto_tsum_of_dominated_convergence (summable_tree_bound hC hz0 hz) (fun n ↦ ?_) ?_
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hL.eventually_gt_atTop (4 * (n + 1) * a), hL.eventually_gt_atTop (2 * a)]
        with k hk hk'
      rw [clusterIntegral_periodization ha n hk (hh' _ hk')]
    · filter_upwards [hL.eventually_gt_atTop (2 * a)] with k hk n
      have hb := (h' (L k)).abs_clusterIntegral_le volume (integrable_of_isFiniteMeasure _ _) n
      rw [(hh' _ hk).strength_eq ha hk.le] at hb
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (pow_nonneg hz0 _), Nat.abs_cast]
      gcongr
  refine hlim.congr' ?_
  filter_upwards [hL.eventually_gt_atTop (2 * a)] with k hk
  have hpos : 0 < L k := Fact.out
  rw [((h' (L k)).log_partitionFunction volume hz0
    (by rwa [(hh' _ hk).strength_eq ha hk.le])).2, volume_real_torus]
  field_simp

end RepulsiveInteraction
