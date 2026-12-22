module

public import ClusterExpansion.Series.Convergent
public import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! # Convergence of the virial series

The virial series converges at small densities, and its sum at the density is the pressure. The
density is an analytic function of the activity near zero, with a nonzero derivative there, so the
activity is an analytic function of the density, and so is the pressure. The virial expansion with a
remainder of every order identifies the coefficients of its power series.

## Main results

* `RepulsiveInteraction.exists_hasSum_virial`: the virial series converges absolutely at the density
  of a small activity, and its sum is the pressure.
-/

@[expose] public section

open Asymptotics Finset MeasureTheory Filter Topology

/-! ### Real power series -/

/-- The sum of a power series that converges absolutely at some `r > 0` is analytic at zero. -/
private theorem analyticAt_tsum_mul_pow {b : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hb : Summable fun n ↦ |b n * r ^ n|) : AnalyticAt ℝ (fun z ↦ ∑' n, b n * z ^ n) 0 := by
  set p := FormalMultilinearSeries.ofScalars ℝ b with hp
  let r' : NNReal := ⟨r, hr.le⟩
  have hrad : (r' : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_summable_norm (hb.congr fun n ↦ ?_)
    rw [hp, FormalMultilinearSeries.ofScalars_norm, abs_mul, abs_of_nonneg (pow_nonneg hr.le n),
      Real.norm_eq_abs]
    rfl
  have h0 : 0 < p.radius := (ENNReal.coe_pos.mpr (show 0 < r' from hr)).trans_le hrad
  refine (p.hasFPowerSeriesOnBall h0).analyticAt.congr (Eventually.of_forall fun z ↦ ?_)
  simp [FormalMultilinearSeries.sum, hp, mul_comm]

/-- The coefficients of the power series of `f` at zero are determined by an expansion of `f` with a
remainder of every order along a filter that tends to zero. -/
private theorem coeff_eq_of_isBigO {f : ℝ → ℝ} {q v : ℕ → ℝ} {l : Filter ℝ} [l.NeBot]
    (hl : l ≤ 𝓝[≠] 0) (hq : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ q) 0)
    (hv : ∀ m, (fun y ↦ f y - ∑ j ∈ range (m + 1), v j * y ^ j) =O[l] fun y ↦ y ^ (m + 1)) :
    q = v := by
  have hl0 : l ≤ 𝓝 0 := hl.trans nhdsWithin_le_nhds
  ext k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  have h1 : (fun y ↦ f y - ∑ j ∈ range (k + 1), q j * y ^ j) =O[l] fun y ↦ y ^ (k + 1) := by
    refine .of_norm_right <| ((hq.isBigO_sub_partialSum_pow (k + 1)).mono hl0).congr
      (fun y ↦ ?_) fun y ↦ (norm_pow y _).symm
    simp [FormalMultilinearSeries.partialSum, mul_comm]
  -- the terms of degree less than `k` cancel
  have h2 : (fun y ↦ (q k - v k) * y ^ k) =O[l] fun y ↦ y ^ (k + 1) := by
    refine ((hv k).sub h1).congr_left fun y ↦ ?_
    have : ∑ j ∈ range k, q j * y ^ j = ∑ j ∈ range k, v j * y ^ j :=
      sum_congr rfl fun j hj ↦ by rw [ih j (mem_range.mp hj)]
    rw [sum_range_succ, sum_range_succ, this]
    ring
  have h3 : ∀ᶠ y in l, y ^ k ≠ 0 := by
    filter_upwards [hl self_mem_nhdsWithin] with y hy using pow_ne_zero k hy
  by_contra hne
  exact ((isBigO_const_mul_left_iff (sub_ne_zero.mpr hne)).mp h2).not_isLittleO h3.frequently
    ((isLittleO_pow_pow k.lt_succ_self).mono hl0)

/-! ### The virial series -/

namespace RepulsiveInteraction

variable {X : Type*} [AddCommGroup X] [MeasurableSpace X] (h : RepulsiveInteraction X)
  (μ : Measure X)

/-- The virial series, truncated after the degree `m + 1`. -/
private theorem sum_range_coeff_virialSeries (m : ℕ) (y : ℝ) :
    ∑ j ∈ range (m + 2), PowerSeries.coeff j (h.virialSeries μ) * y ^ j =
      y - ∑ k ∈ Icc 2 (m + 1),
        (k - 1 : ℝ) / k.factorial * h.irreducibleIntegral μ (k - 1) * y ^ k := by
  induction m with
  | zero => simp [sum_range_succ, virialSeries]
  | succ m ih =>
    rw [sum_range_succ _ (m + 2), ih, sum_Icc_succ_top (show 2 ≤ m + 1 + 1 by lia)]
    simp only [virialSeries, PowerSeries.coeff_mk]
    rw [ite_eq_right (by lia), ite_eq_right (by lia)]
    ring

variable [MeasurableAdd₂ X] [MeasurableNeg X] [SigmaFinite μ] [μ.IsAddLeftInvariant]

/-- The pressure and the density are analytic functions of the activity at zero. -/
private theorem analyticAt_pressure_density (hh : Integrable h μ) :
    AnalyticAt ℝ (h.pressure μ) 0 ∧ AnalyticAt ℝ (h.density μ) 0 := by
  obtain ⟨r, hr, hrC, -⟩ := h.exists_density_strictMono μ hh
  obtain ⟨h1, h2⟩ := h.summable_density μ hh (z := r) (by rwa [abs_of_pos hr])
  have key : ∀ b : ℕ → ℝ, Summable (fun n ↦ |b n * r ^ (n + 1)|) →
      AnalyticAt ℝ (fun z ↦ ∑' n, b n * z ^ (n + 1)) 0 := by
    intro b hb
    have hb' : Summable fun n ↦ |b n * r ^ n| := by
      refine (hb.div_const r).congr fun n ↦ ?_
      rw [pow_succ, ← mul_assoc, abs_mul _ r, abs_of_pos hr, mul_div_cancel_right₀ _ hr.ne']
    refine (analyticAt_id.mul (analyticAt_tsum_mul_pow hr hb')).congr
      (Eventually.of_forall fun z ↦ ?_)
    rw [Pi.mul_apply, id, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by ring
  exact ⟨key _ h2, key _ h1⟩

/-- **Convergence of the virial series**: at small activities the series
`ρ - ∑_{k ≥ 2} (k - 1) / k! D_k ρ^k` converges absolutely at the density `ρ`, and its sum is the
pressure. -/
theorem exists_hasSum_virial (hh : Integrable h μ) :
    ∃ r > 0, ∀ z ∈ Set.Icc 0 r,
      Summable (fun k ↦ |PowerSeries.coeff k (h.virialSeries μ) * h.density μ z ^ k|) ∧
      h.pressure μ z = ∑' k, PowerSeries.coeff k (h.virialSeries μ) * h.density μ z ^ k := by
  obtain ⟨hp, hρ⟩ := h.analyticAt_pressure_density μ hh
  set p := h.pressure μ with hpdef
  set ρ := h.density μ with hρdef
  set v : ℕ → ℝ := fun k ↦ PowerSeries.coeff k (h.virialSeries μ)
  have hρ0 : ρ 0 = 0 := by simp [hρdef, density]
  obtain ⟨r, hr, -, -, hbound⟩ := h.exists_density_strictMono μ hh
  have hd : deriv ρ 0 ≠ 0 := by
    obtain ⟨-, -, d, hd, hder⟩ := hbound 0 ⟨le_rfl, hr.le⟩
    rw [hder.deriv]
    exact hd.ne'
  -- the activity as an analytic function `g` of the density
  set g := hρ.hasStrictDerivAt.localInverse ρ (deriv ρ 0) 0 hd
  have hg : AnalyticAt ℝ g 0 := hρ0 ▸ hρ.analyticAt_localInverse hd
  have hgρ : ∀ᶠ z in 𝓝 0, g (ρ z) = z := hρ.hasStrictDerivAt.eventually_left_inverse hd
  have hg0 : g 0 = 0 := by simpa [hρ0] using hgρ.self_of_nhds
  have hq := (AnalyticAt.comp (by rwa [hg0]) hg : AnalyticAt ℝ (p ∘ g) 0).hasFPowerSeriesAt
  -- its coefficients are those of the virial series
  have hρt : Tendsto ρ (𝓝[>] 0) (𝓝[≠] 0) := by
    have := hρ.differentiableAt.hasDerivAt.tendsto_nhdsNE hd
    rw [hρ0] at this
    exact this.mono_left (nhdsWithin_mono _ fun z hz ↦ ne_of_gt hz)
  have hcoeff := coeff_eq_of_isBigO (v := v) hρt hq fun m ↦ by
    obtain ⟨s, hs, hrem⟩ := h.exists_virial_remainder μ hh
    obtain ⟨K, hK⟩ := hrem m
    rw [isBigO_map]
    refine .of_bound (K + 1) ?_
    filter_upwards [hgρ.filter_mono nhdsWithin_le_nhds, Ioc_mem_nhdsGT hs, Ioc_mem_nhdsGT hr]
      with z hz hzs hzr
    have h1 := hK z ⟨hzs.1.le, hzs.2⟩
    have h2 : 0 ≤ ρ z := by linarith [(hbound z ⟨hzr.1.le, hzr.2⟩).1, hzr.1]
    rw [← hpdef, ← hρdef] at h1
    simp only [Function.comp_apply, hz, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h2 _)]
    rcases m with _ | m
    · simp [v, virialSeries] at h1 ⊢
      linarith [abs_sub_abs_le_abs_sub (p z) (ρ z), abs_of_nonneg h2]
    · rw [h.sum_range_coeff_virialSeries μ m]
      exact h1.trans (by gcongr; linarith)
  rw [hcoeff] at hq
  obtain ⟨R, hR⟩ := hq
  have hnear : ∀ᶠ z in 𝓝 0, g (ρ z) = z ∧ ρ z ∈ Metric.eball 0 R :=
    hgρ.and (hρ.continuousAt.eventually_mem (by rw [hρ0]; exact Metric.eball_mem_nhds _ hR.r_pos))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨δ / 2, half_pos hδ, fun z hz ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hδ' (y := z) (by rw [Real.dist_0_eq_abs, abs_of_nonneg hz.1]; linarith [hz.2])
  constructor
  · refine ((FormalMultilinearSeries.ofScalars ℝ v).summable_norm_apply
      (Metric.eball_subset_eball hR.r_le h2)).congr fun k ↦ ?_
    simp [v, mul_comm]
  · have := (hR.hasSum h2).tsum_eq
    rw [zero_add, Function.comp_apply, h1] at this
    rw [← this]
    exact tsum_congr fun k ↦ by simp [v, mul_comm]

end RepulsiveInteraction
