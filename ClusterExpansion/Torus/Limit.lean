module

public import ClusterExpansion.Torus.Canonical
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The thermodynamic limit

A gas in a periodic cube of side `L` in dimension `D`, with a repulsive interaction of finite range.
In the limit of large `L` the logarithm of the grand partition function, divided by the volume,
tends to the pressure as a function of the activity. In the limit of a large number `N` of particles
with a fixed volume per particle, the logarithm of the configuration integral, divided by `N`, tends
to a function of the volume per particle, and the derivative of this function, the pressure, has the
virial expansion.

## Main results

* `RepulsiveInteraction.clusterIntegral_periodization`: the cluster integrals in a large periodic
  cube.
* `RepulsiveInteraction.tendsto_log_partitionFunction`: the limit of the grand canonical ensemble.
* `RepulsiveInteraction.exists_tendsto_log_configIntegral`: the limit of the canonical ensemble.
* `RepulsiveInteraction.exists_virial_expansion`: the virial expansion of the equation of state.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology

namespace RepulsiveInteraction

variable {D : ℕ} {h : RepulsiveInteraction (Fin D → ℝ)} {a : ℝ}

/-- A strictly increasing function `f` with a positive derivative on `[0, r]` and `f 0 = 0` has an
inverse that is differentiable on `(0, f r)`. -/
private theorem exists_inverse_of_strictMonoOn {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : StrictMonoOn f (Set.Icc 0 r)) (hf0 : f 0 = 0)
    (hd : ∀ z ∈ Set.Icc 0 r, ∃ f' > 0, HasDerivAt f f' z) :
    ∃ g : ℝ → ℝ, ∀ y ∈ Set.Ioo 0 (f r), g y ∈ Set.Ioo 0 r ∧ f (g y) = y ∧
      ∃ g', HasDerivAt g g' y := by
  have hcont : ContinuousOn f (Set.Icc 0 r) := fun z hz ↦
    (hd z hz).choose_spec.2.continuousAt.continuousWithinAt
  have hsurj : ∀ y ∈ Set.Ioo 0 (f r), ∃ z ∈ Set.Ioo 0 r, f z = y := fun y hy ↦
    intermediate_value_Ioo hr.le hcont (by rwa [hf0])
  choose! g hg hfg using hsurj
  refine ⟨g, fun y hy ↦ ⟨hg y hy, hfg y hy, ?_⟩⟩
  have hnhds : ∀ᶠ x in 𝓝 y, x ∈ Set.Ioo 0 (f r) := Ioo_mem_nhds hy.1 hy.2
  have hIcc : ∀ x ∈ Set.Ioo 0 (f r), g x ∈ Set.Icc 0 r := fun x hx ↦
    Set.Ioo_subset_Icc_self (hg x hx)
  have hgc : ContinuousAt g y := by
    refine tendsto_order.mpr ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · rcases lt_or_ge u 0 with h0 | h0
      · filter_upwards [hnhds] with x hx using h0.trans (hg x hx).1
      · have hu' : u ∈ Set.Icc 0 r := ⟨h0, hu.le.trans (hg y hy).2.le⟩
        have h1 : f u < y := by simpa [hfg y hy] using hf hu' (hIcc y hy) hu
        filter_upwards [hnhds, lt_mem_nhds h1] with x hx hx'
        exact (hf.lt_iff_lt hu' (hIcc x hx)).mp (by rwa [hfg x hx])
    · rcases lt_or_ge r u with h0 | h0
      · filter_upwards [hnhds] with x hx using (hg x hx).2.trans h0
      · have hu' : u ∈ Set.Icc 0 r := ⟨(hg y hy).1.le.trans hu.le, h0⟩
        have h1 : y < f u := by simpa [hfg y hy] using hf (hIcc y hy) hu' hu
        filter_upwards [hnhds, gt_mem_nhds h1] with x hx hx'
        exact (hf.lt_iff_lt (hIcc x hx) hu').mp (by rwa [hfg x hx])
  obtain ⟨f', hf', hder⟩ := hd _ (hIcc y hy)
  exact ⟨f'⁻¹, hder.of_local_left_inverse hgc hf'.ne' (hnhds.mono hfg)⟩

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
  have hint := integrable_of_range ha
  obtain ⟨r₁, hr₁, hr₁C, hmono, hdens⟩ := h.exists_density_strictMono volume hint
  obtain ⟨r₂, hr₂, hcan⟩ := exists_tendsto_log_configIntegral hD ha0 ha h' hh'
  have hC : 0 ≤ h.strength volume := integral_nonneg fun x ↦ abs_nonneg _
  set r := min r₁ r₂ with hr
  have hr0 : 0 < r := lt_min hr₁ hr₂
  have hsub : Set.Icc 0 r ⊆ Set.Icc 0 r₁ := Set.Icc_subset_Icc_right (min_le_left _ _)
  set ρ := h.density volume with hρ
  set p := h.pressure volume with hp
  have hρ0 : ρ 0 = 0 := by
    have := hdens 0 ⟨le_rfl, hr₁.le⟩
    linarith [this.1, this.2.1]
  have hρr : 0 < ρ r := by linarith [(hdens r (hsub ⟨hr0.le, le_rfl⟩)).1]
  obtain ⟨g, hg⟩ := exists_inverse_of_strictMonoOn hr0 (hmono.mono hsub) hρ0
    fun z hz ↦ (hdens z (hsub hz)).2.2
  have hinv : ∀ v > (ρ r)⁻¹, v⁻¹ ∈ Set.Ioo 0 (ρ r) := fun v hv ↦
    ⟨inv_pos.mpr ((inv_pos.mpr hρr).trans hv), inv_lt_of_inv_lt₀ hρr hv⟩
  have hpder : ∀ z ∈ Set.Ioc 0 r, HasDerivAt p (ρ z / z) z := fun z hz ↦
    h.hasDerivAt_pressure volume hint hz.1
      (lt_of_le_of_lt (by gcongr; exact hz.2.trans (min_le_left _ _)) hr₁C)
  refine ⟨(ρ r)⁻¹, inv_pos.mpr hρr, fun v ↦ v * p (g v⁻¹) - Real.log (g v⁻¹), fun v ↦ p (g v⁻¹),
    fun v hv L _ hL ↦ ?_, fun v hv ↦ ?_, fun m ↦ ?_⟩
  · obtain ⟨hz, hρz, -⟩ := hg _ (hinv v hv)
    have hv0 : 0 < v := (inv_pos.mpr hρr).trans hv
    have hLD : Tendsto (fun N ↦ L N ^ D) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const hv0).congr' (hL.mono fun N hN ↦ hN.symm)
    have hLtop : Tendsto L atTop atTop := by
      refine tendsto_atTop.mpr fun B ↦ ?_
      filter_upwards [hLD.eventually_gt_atTop (|B| ^ D)] with N hN
      exact (le_abs_self B).trans (lt_of_pow_lt_pow_left₀ D (Fact.out (p := 0 < L N)).le hN).le
    have hlim := hcan (g v⁻¹) ⟨hz.1, hz.2.trans_le (min_le_right _ _)⟩ (fun N ↦ N) L hLtop (by
      rw [hρz]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hL, eventually_gt_atTop 0] with N hN hN0
      have : (0 : ℝ) < N := by exact_mod_cast hN0
      rw [hN]
      field_simp)
    have hlim' := hlim.const_mul v
    rw [hρz, mul_sub, ← mul_assoc, mul_inv_cancel₀ hv0.ne', one_mul] at hlim'
    refine hlim'.congr' ?_
    filter_upwards [hL, eventually_gt_atTop 0] with N hN hN0
    have : (0 : ℝ) < N := by exact_mod_cast hN0
    rw [hN]
    field_simp
  · obtain ⟨hz, hρz, g', hg'⟩ := hg _ (hinv v hv)
    have hv0 : 0 < v := (inv_pos.mpr hρr).trans hv
    have hz' : HasDerivAt (fun v ↦ g v⁻¹) (g' * -(v ^ 2)⁻¹) v := hg'.comp v (hasDerivAt_inv hv0.ne')
    have hF := ((hasDerivAt_id v).mul ((hpder _ ⟨hz.1, hz.2.le⟩).comp v hz')).sub
      (hz'.log hz.1.ne')
    refine hF.congr_deriv ?_
    have hz1 := hz.1.ne'
    rw [hρz]
    simp only [id, Function.comp_apply]
    field_simp
    ring
  · obtain ⟨s, hs, K, hK⟩ := h.exists_virial_remainder volume hint m
    set R : ℝ → ℝ := fun z ↦ p z - (ρ z - ∑ k ∈ Icc 2 m,
      (k - 1 : ℝ) / k.factorial * h.irreducibleIntegral volume (k - 1) * ρ z ^ k) with hR
    have hcontρ : ContinuousOn ρ (Set.Icc (min s r) r) := fun z hz ↦
      (hdens z (hsub ⟨(lt_min hs hr0).le.trans hz.1, hz.2⟩)).2.2.choose_spec.2.continuousAt
        |>.continuousWithinAt
    have hcontp : ContinuousOn p (Set.Icc (min s r) r) := fun z hz ↦
      (hpder z ⟨(lt_min hs hr0).trans_le hz.1, hz.2⟩).continuousAt.continuousWithinAt
    have hposρ : ∀ z ∈ Set.Ioc 0 r, 0 < ρ z := fun z hz ↦ by
      linarith [(hdens z (hsub ⟨hz.1.le, hz.2⟩)).1, hz.1]
    have hcontR : ContinuousOn (fun z ↦ R z / ρ z ^ (m + 1)) (Set.Icc (min s r) r) := by
      refine ContinuousOn.div ?_ (hcontρ.pow _) fun z hz ↦
        (pow_pos (hposρ z ⟨(lt_min hs hr0).trans_le hz.1, hz.2⟩) _).ne'
      exact hcontp.sub (hcontρ.sub (continuousOn_finsetSum _ fun k _ ↦
        continuousOn_const.mul (hcontρ.pow k)))
    obtain ⟨K', hK'⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontR
    have hbound : ∀ z ∈ Set.Ioc 0 r, |R z| ≤ max K K' * ρ z ^ (m + 1) := by
      intro z hz
      have hρz := pow_pos (hposρ z hz) (m + 1)
      rcases le_total z (min s r) with hzs | hzs
      · exact (hK z ⟨hz.1.le, hzs.trans (min_le_left _ _)⟩).trans (by gcongr; exact le_max_left _ _)
      · have := hK' z ⟨hzs, hz.2⟩
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hρz, div_le_iff₀ hρz] at this
        exact this.trans (by gcongr; exact le_max_right _ _)
    refine ⟨max K K', fun v hv ↦ ?_⟩
    obtain ⟨hz, hρz, -⟩ := hg _ (hinv v hv)
    have hv0 : 0 < v := (inv_pos.mpr hρr).trans hv
    have hb := hbound _ ⟨hz.1, hz.2.le⟩
    simp only [hR, hρz] at hb
    have hsum : (∑ k ∈ Icc 2 m, (k - 1 : ℝ) / k.factorial * h.irreducibleIntegral volume (k - 1) *
        (v⁻¹) ^ (k - 1)) = v * ∑ k ∈ Icc 2 m, (k - 1 : ℝ) / k.factorial *
          h.irreducibleIntegral volume (k - 1) * (v⁻¹) ^ k := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk ↦ ?_
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (mem_Icc.mp hk).1
      rw [show 2 + j - 1 = 1 + j by lia, show 2 + j = 1 + j + 1 by lia, pow_succ (v⁻¹) (1 + j)]
      field_simp
    rw [hsum]
    calc _ = |v * (p (g v⁻¹) - (v⁻¹ - ∑ k ∈ Icc 2 m, (k - 1 : ℝ) / k.factorial *
          h.irreducibleIntegral volume (k - 1) * (v⁻¹) ^ k))| := by
          congr 1
          rw [mul_sub, mul_sub, mul_inv_cancel₀ hv0.ne', mul_comm v (p _)]
      _ ≤ v * (max K K' * (v⁻¹) ^ (m + 1)) := by
          rw [abs_mul, abs_of_pos hv0]; gcongr
      _ = _ := by rw [pow_succ]; field_simp

end RepulsiveInteraction
