module

public import ClusterExpansion.Series.Formal
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # The pressure and the density as functions of the activity

For a repulsive interaction with `C = ∫ |h|`, the series in powers of the activity `z` converge for
`e C z < 1`. At small activities the density increases with the activity, and the pressure is given by
the virial expansion in powers of the density, with a remainder of the next order. -/

@[expose] public section

open Finset MeasureTheory Filter Topology

/-! ### Absolutely convergent power series -/

open PowerSeries in
/-- The power series `a` converges absolutely at `z`. -/
private def AbsConv (a : ℝ⟦X⟧) (z : ℝ) : Prop := Summable fun n ↦ ‖coeff n a * z ^ n‖

open PowerSeries in
/-- The sum of the power series `a` at `z`. -/
private noncomputable def evalSum (a : ℝ⟦X⟧) (z : ℝ) : ℝ := ∑' n, coeff n a * z ^ n

namespace AbsConv

open PowerSeries

variable {a b : ℝ⟦X⟧} {z r : ℝ}

private theorem mono (ha : AbsConv a r) (hz : |z| ≤ |r|) : AbsConv a z := by
  refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_) ha
  simp only [norm_mul, norm_pow, Real.norm_eq_abs]
  gcongr

private theorem sub (ha : AbsConv a z) (hb : AbsConv b z) :
    AbsConv (a - b) z ∧ evalSum (a - b) z = evalSum a z - evalSum b z := by
  refine ⟨Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_) (Summable.add ha hb), ?_⟩
  · rw [map_sub, sub_mul]
    exact norm_sub_le _ _
  · rw [evalSum, evalSum, evalSum, ← ha.of_norm.tsum_sub hb.of_norm]
    simp only [map_sub, sub_mul]

private theorem mul (ha : AbsConv a z) (hb : AbsConv b z) :
    AbsConv (a * b) z ∧ evalSum (a * b) z = evalSum a z * evalSum b z := by
  have key : ∀ n, ∑ kl ∈ antidiagonal n, coeff kl.1 a * z ^ kl.1 * (coeff kl.2 b * z ^ kl.2) =
      coeff n (a * b) * z ^ n := fun n ↦ by
    rw [coeff_mul, sum_mul]
    refine sum_congr rfl fun kl hkl ↦ ?_
    rw [← mem_antidiagonal.1 hkl, pow_add]
    ring
  constructor
  · have := summable_norm_sum_mul_antidiagonal_of_summable_norm ha hb
    simpa only [key, AbsConv] using this
  · rw [evalSum, evalSum, evalSum, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha hb]
    simp only [key]

private theorem const (c : ℝ) : AbsConv (C c) z ∧ evalSum (C c) z = c := by
  have h0 : ∀ n ≠ 0, coeff n (C c) * z ^ n = 0 := fun n hn ↦ by simp [coeff_C, hn]
  constructor
  · exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      rw [h0 n (by simpa using hn), norm_zero]
  · rw [evalSum, tsum_eq_single 0 h0]
    simp

private theorem pow (ha : AbsConv a z) (k : ℕ) :
    AbsConv (a ^ k) z ∧ evalSum (a ^ k) z = evalSum a z ^ k := by
  induction k with
  | zero => simpa using const (z := z) 1
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih.2]
    exact ih.1.mul ha

private theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℝ⟦X⟧} (hf : ∀ i ∈ s, AbsConv (f i) z) :
    AbsConv (∑ i ∈ s, f i) z ∧ evalSum (∑ i ∈ s, f i) z = ∑ i ∈ s, evalSum (f i) z := by
  constructor
  · refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_) (summable_sum hf)
    rw [map_sum, sum_mul]
    exact norm_sum_le _ _
  · simp only [evalSum]
    rw [← Summable.tsum_finsetSum fun i hi ↦ (hf i hi).of_norm]
    simp only [map_sum, sum_mul]

/-- A power series that converges absolutely at `r` can be differentiated term by term at the points
of absolute value less than `r`. -/
private theorem hasDerivAt (ha : AbsConv a r) (hz : |z| < r) :
    AbsConv (derivative a) z ∧ HasDerivAt (evalSum a) (evalSum (derivative a) z) z := by
  obtain ⟨s, hzs, hsr⟩ := exists_between hz
  have hs0 : 0 < s := (abs_nonneg z).trans_lt hzs
  have hr0 : 0 < r := hs0.trans hsr
  -- the terms `n |a_n| s ^ (n - 1)` are bounded by a multiple of `|a_n| r ^ n`
  have hgeom : Tendsto (fun n : ℕ ↦ (n : ℝ) * (s / r) ^ n) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one (by positivity) ((div_lt_one hr0).2 hsr)
  have hu : Summable fun n : ℕ ↦ ‖coeff n a‖ * ((n : ℝ) * s ^ (n - 1)) := by
    obtain ⟨M, hM⟩ := hgeom.bddAbove_range
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) (ha.mul_left (M / s))
    have hMn : (n : ℝ) * (s / r) ^ n ≤ M := hM ⟨n, rfl⟩
    have hn : (n : ℝ) * s ^ (n - 1) = (n : ℝ) * (s / r) ^ n / s * r ^ n := by
      rcases n with _ | n
      · simp
      · rw [Nat.add_sub_cancel, div_pow]
        field_simp
        rw [pow_succ]
    rw [hn, norm_mul, norm_pow, Real.norm_of_nonneg hr0.le]
    calc ‖coeff n a‖ * ((n : ℝ) * (s / r) ^ n / s * r ^ n)
        ≤ ‖coeff n a‖ * (M / s * r ^ n) := by gcongr
      _ = M / s * (‖coeff n a‖ * r ^ n) := by ring
  have hd : ∀ y ∈ Metric.ball (0 : ℝ) s, HasDerivAt (evalSum a)
      (∑' n, coeff n a * ((n : ℝ) * y ^ (n - 1))) y := by
    intro y hy
    refine hasDerivAt_tsum_of_isPreconnected (g := fun n y ↦ coeff n a * y ^ n)
      (y₀ := 0) hu Metric.isOpen_ball (convex_ball 0 s).isPreconnected
      (fun n y _ ↦ (hasDerivAt_pow n y).const_mul _) (fun n y hy ↦ ?_)
      (Metric.mem_ball_self (by linarith [abs_nonneg z, hzs]))
      (ha.mono (by simp)).of_norm hy
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hy
    simp only [norm_mul, norm_pow, Real.norm_eq_abs, Nat.abs_cast]
    gcongr
  have hsum : AbsConv (derivative a) z := by
    refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_nat_add_iff 1).2 hu)
    rw [coeff_derivative, norm_mul, norm_mul, norm_pow, Real.norm_eq_abs z, mul_assoc]
    rw [show ‖(n : ℝ) + 1‖ = n + 1 by rw [Real.norm_of_nonneg (by positivity)]]
    push_cast
    gcongr
  refine ⟨hsum, ?_⟩
  have h1 := hd z (by simpa using hzs)
  have h2 : Summable fun n ↦ coeff n a * ((n : ℝ) * z ^ (n - 1)) := by
    refine (summable_nat_add_iff 1).1 (hsum.of_norm.congr fun n ↦ ?_)
    rw [coeff_derivative]
    push_cast
    simp [mul_assoc]
  rw [h2.tsum_eq_zero_add] at h1
  convert h1 using 1
  simp only [CharP.cast_eq_zero, zero_mul, mul_zero, zero_add, evalSum]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_derivative]
  push_cast
  simp [mul_assoc]

/-- A power series whose coefficients of degree less than `m` vanish is `O (z ^ m)`. -/
private theorem exists_abs_le (ha : AbsConv a r) (hr : 0 < r) {m : ℕ}
    (hm : ∀ n < m, coeff n a = 0) :
    ∃ K, 0 ≤ K ∧ ∀ z, |z| ≤ r → |evalSum a z| ≤ K * |z| ^ m := by
  refine ⟨(∑' n, ‖coeff n a * r ^ n‖) / r ^ m, by positivity, fun z hz ↦ ?_⟩
  have hz' : AbsConv a z := ha.mono (by rwa [abs_of_pos hr])
  have hle : ∀ n, ‖coeff n a * z ^ n‖ ≤ ‖coeff n a * r ^ n‖ / r ^ m * |z| ^ m := fun n ↦ by
    rcases lt_or_ge n m with h | h
    · simp [hm n h]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos hr, pow_add]
      calc |coeff (m + k) a| * (|z| ^ m * |z| ^ k)
          ≤ |coeff (m + k) a| * (|z| ^ m * r ^ k) := by gcongr
        _ = _ := by field_simp
  calc |evalSum a z| ≤ ∑' n, ‖coeff n a * z ^ n‖ := norm_tsum_le_tsum_norm hz'
    _ ≤ ∑' n, ‖coeff n a * r ^ n‖ / r ^ m * |z| ^ m :=
        Summable.tsum_le_tsum hle hz' ((ha.div_const _).mul_right _)
    _ = _ := by rw [tsum_mul_right, tsum_div_const]

end AbsConv

/-! ### The pressure, the density and the partition function -/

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

open PowerSeries in
private theorem coeff_succ_pressureSeries (n : ℕ) :
    coeff (n + 1) (h.pressureSeries μ) = h.clusterIntegral μ n / (n + 1).factorial := by
  simp [pressureSeries]

open PowerSeries in
private theorem coeff_succ_densitySeries (n : ℕ) :
    coeff (n + 1) (h.densitySeries μ) = h.clusterIntegral μ n / n.factorial := by
  simp [densitySeries]

open PowerSeries in
private theorem X_mul_derivative_pressureSeries :
    PowerSeries.X * derivative (h.pressureSeries μ) = h.densitySeries μ := by
  ext n
  rcases n with _ | n
  · simp [densitySeries]
  · rw [coeff_succ_X_mul, coeff_derivative, coeff_succ_pressureSeries, coeff_succ_densitySeries,
      Nat.factorial_succ]
    push_cast
    field_simp

private theorem evalSum_partitionSeries (z : ℝ) :
    evalSum (h.partitionSeries μ) z = h.partitionFunction μ z := by
  simp [evalSum, partitionSeries, partitionFunction]

private theorem strength_nonneg : 0 ≤ h.strength μ := integral_nonneg fun _ ↦ abs_nonneg _

variable [MeasurableAdd₂ X] [MeasurableNeg X] [SigmaFinite μ] [μ.IsAddLeftInvariant]

/-- The coefficients of the density decrease at least as fast as a geometric sequence. -/
private theorem abs_clusterIntegral_div_factorial_le (hh : Integrable h μ) (n : ℕ) :
    |h.clusterIntegral μ n / n.factorial| ≤ Real.exp 1 * (Real.exp 1 * h.strength μ) ^ n := by
  have hC := h.strength_nonneg μ
  have hexp : ((n : ℝ) + 1) ^ (n - 1) / n.factorial ≤ Real.exp 1 ^ (n + 1) := by
    have h1 := Real.pow_div_factorial_le_exp (x := (n : ℝ) + 1) (by positivity) (n + 1)
    rw [show Real.exp ((n : ℝ) + 1) = Real.exp 1 ^ (n + 1) by
      rw [← Real.exp_natCast_mul]; push_cast; ring_nf] at h1
    refine le_trans ?_ h1
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    rw [mul_comm ((n : ℝ) + 1) (n.factorial : ℝ), mul_div_mul_right _ _ (by positivity)]
    gcongr
    · linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · omega
  rw [abs_div, Nat.abs_cast]
  calc |h.clusterIntegral μ n| / n.factorial
      ≤ ((n : ℝ) + 1) ^ (n - 1) * h.strength μ ^ n / n.factorial := by
        gcongr; exact h.abs_clusterIntegral_le μ hh n
    _ = ((n : ℝ) + 1) ^ (n - 1) / n.factorial * h.strength μ ^ n := by ring
    _ ≤ Real.exp 1 ^ (n + 1) * h.strength μ ^ n := by gcongr
    _ = _ := by rw [mul_pow, pow_succ]; ring

/-- The series of the density and of the pressure converge absolutely for `e C |z| < 1`. -/
theorem summable_density (hh : Integrable h μ) {z : ℝ} (hz : Real.exp 1 * h.strength μ * |z| < 1) :
    Summable (fun n : ℕ ↦ |h.clusterIntegral μ n / n.factorial * z ^ (n + 1)|) ∧
      Summable (fun n : ℕ ↦ |h.clusterIntegral μ n / (n + 1).factorial * z ^ (n + 1)|) := by
  have hC := h.strength_nonneg μ
  have h1 : Summable (fun n : ℕ ↦ |h.clusterIntegral μ n / n.factorial * z ^ (n + 1)|) := by
    refine Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) hz).mul_left (Real.exp 1 * |z|))
    rw [abs_mul, abs_pow]
    calc _ ≤ Real.exp 1 * (Real.exp 1 * h.strength μ) ^ n * |z| ^ (n + 1) := by
          gcongr; exact h.abs_clusterIntegral_div_factorial_le μ hh n
      _ = _ := by rw [mul_pow _ |z|]; ring
  refine ⟨h1, Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) (fun n ↦ ?_) h1⟩
  rw [abs_mul, abs_mul, abs_div, abs_div, Nat.abs_cast, Nat.abs_cast]
  gcongr
  exact n.le_succ

private theorem absConv_densitySeries (hh : Integrable h μ) {z : ℝ}
    (hz : Real.exp 1 * h.strength μ * |z| < 1) : AbsConv (h.densitySeries μ) z := by
  refine (summable_nat_add_iff 1).1 ((h.summable_density μ hh hz).1.congr fun n ↦ ?_)
  rw [coeff_succ_densitySeries, Real.norm_eq_abs]

private theorem absConv_pressureSeries (hh : Integrable h μ) {z : ℝ}
    (hz : Real.exp 1 * h.strength μ * |z| < 1) : AbsConv (h.pressureSeries μ) z := by
  refine (summable_nat_add_iff 1).1 ((h.summable_density μ hh hz).2.congr fun n ↦ ?_)
  rw [coeff_succ_pressureSeries, Real.norm_eq_abs]

omit [MeasurableAdd₂ X] [MeasurableNeg X] [SigmaFinite μ] [μ.IsAddLeftInvariant] in
private theorem evalSum_densitySeries {z : ℝ} (hz : AbsConv (h.densitySeries μ) z) :
    evalSum (h.densitySeries μ) z = h.density μ z := by
  rw [evalSum, hz.of_norm.tsum_eq_zero_add]
  simp only [coeff_succ_densitySeries]
  simp [densitySeries, density]

omit [MeasurableAdd₂ X] [MeasurableNeg X] [SigmaFinite μ] [μ.IsAddLeftInvariant] in
private theorem evalSum_pressureSeries {z : ℝ} (hz : AbsConv (h.pressureSeries μ) z) :
    evalSum (h.pressureSeries μ) z = h.pressure μ z := by
  rw [evalSum, hz.of_norm.tsum_eq_zero_add]
  simp only [coeff_succ_pressureSeries]
  simp [pressureSeries, pressure]

/-- The condition for convergence at `z` also holds at some larger activity. -/
private theorem exists_gt_mul_lt_one {c z : ℝ} (hz : c * z < 1) : ∃ r > z, c * r < 1 := by
  have h1 : ∀ᶠ r in 𝓝[>] z, c * r < 1 :=
    ((continuous_const.mul continuous_id).tendsto z).eventually_lt_const hz |>.filter_mono
      nhdsWithin_le_nhds
  obtain ⟨r, hr, hzr⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨r, hzr, hr⟩

/-- The derivatives of the pressure and of the density inside the disc of convergence. -/
private theorem hasDerivAt_pressure_density (hh : Integrable h μ) {z : ℝ}
    (hz : Real.exp 1 * h.strength μ * |z| < 1) :
    (AbsConv (PowerSeries.derivative (h.pressureSeries μ)) z ∧
      HasDerivAt (h.pressure μ) (evalSum (PowerSeries.derivative (h.pressureSeries μ)) z) z) ∧
    (AbsConv (PowerSeries.derivative (h.densitySeries μ)) z ∧
      HasDerivAt (h.density μ) (evalSum (PowerSeries.derivative (h.densitySeries μ)) z) z) := by
  obtain ⟨r, hzr, hr⟩ := exists_gt_mul_lt_one hz
  have hr0 : 0 < r := (abs_nonneg z).trans_lt hzr
  have hr' : Real.exp 1 * h.strength μ * |r| < 1 := by rwa [abs_of_pos hr0]
  have hnear : ∀ᶠ y in 𝓝 z, |y| < r := continuous_abs.continuousAt.eventually_lt_const hzr
  have hP := h.absConv_pressureSeries μ hh hr'
  have hD := h.absConv_densitySeries μ hh hr'
  refine ⟨⟨(hP.hasDerivAt hzr).1, (hP.hasDerivAt hzr).2.congr_of_eventuallyEq ?_⟩,
    ⟨(hD.hasDerivAt hzr).1, (hD.hasDerivAt hzr).2.congr_of_eventuallyEq ?_⟩⟩
  · filter_upwards [hnear] with y hy
    exact (h.evalSum_pressureSeries μ (hP.mono (hy.le.trans (le_abs_self r)))).symm
  · filter_upwards [hnear] with y hy
    exact (h.evalSum_densitySeries μ (hD.mono (hy.le.trans (le_abs_self r)))).symm

/-- The derivative of the pressure with respect to the logarithm of the activity is the density. -/
theorem hasDerivAt_pressure (hh : Integrable h μ) {z : ℝ} (hz0 : 0 < z)
    (hz : Real.exp 1 * h.strength μ * z < 1) :
    HasDerivAt (h.pressure μ) (h.density μ z / z) z := by
  have hz' : Real.exp 1 * h.strength μ * |z| < 1 := by rwa [abs_of_pos hz0]
  obtain ⟨h1, h2⟩ := (h.hasDerivAt_pressure_density μ hh hz').1
  convert h2 using 1
  have hX : AbsConv PowerSeries.X z ∧ evalSum PowerSeries.X z = z := by
    have h0 : ∀ n ≠ 1, PowerSeries.coeff n (PowerSeries.X : PowerSeries ℝ) * z ^ n = 0 :=
      fun n hn ↦ by simp [PowerSeries.coeff_X, hn]
    exact ⟨summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
      rw [h0 n (by simpa using hn), norm_zero], by rw [evalSum, tsum_eq_single 1 h0]; simp⟩
  rw [← h.evalSum_densitySeries μ (h.absConv_densitySeries μ hh hz'),
    ← X_mul_derivative_pressureSeries, (hX.1.mul h1).2, hX.2]
  field_simp

omit [MeasurableAdd₂ X] [MeasurableNeg X] [SigmaFinite μ] [μ.IsAddLeftInvariant] in
/-- The configuration integral is at most the volume to the power of the number of particles. -/
private theorem abs_configIntegral_le [IsFiniteMeasure μ] (N : ℕ) :
    |h.configIntegral μ N| ≤ μ.real Set.univ ^ N := by
  have hbound : ∀ x : Fin N → X, ‖SimpleGraph.pairProd (h.edge x) univ‖ ≤ 1 := fun x ↦ by
    rw [SimpleGraph.pairProd, norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun e _ ↦ ?_
    induction e with
    | _ i j =>
      rw [edge_mk, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [h.neg_one_le (x i - x j), h.nonpos (x i - x j)]
  have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin N ↦ μ)
    (Eventually.of_forall hbound)
  simpa [configIntegral, Measure.real, Measure.pi_univ] using this

omit [MeasurableAdd₂ X] [MeasurableNeg X] [SigmaFinite μ] [μ.IsAddLeftInvariant] in
private theorem absConv_partitionSeries [IsFiniteMeasure μ] (z : ℝ) :
    AbsConv (h.partitionSeries μ) z := by
  refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    (Real.summable_pow_div_factorial (μ.real Set.univ * |z|))
  rw [partitionSeries, PowerSeries.coeff_mk, norm_mul, norm_div, norm_pow, Real.norm_eq_abs,
    Real.norm_natCast, Real.norm_eq_abs, mul_pow, mul_div_right_comm]
  gcongr
  exact h.abs_configIntegral_le μ n

/-- **Mayer's first theorem** for a finite volume: the logarithm of the grand partition function is the
volume times the series of the pressure. -/
theorem log_partitionFunction [IsFiniteMeasure μ] {z : ℝ} (hz0 : 0 ≤ z)
    (hz : Real.exp 1 * h.strength μ * z < 1) :
    0 < h.partitionFunction μ z ∧
      Real.log (h.partitionFunction μ z) = μ.real Set.univ * h.pressure μ z := by
  have hC := h.strength_nonneg μ
  have hh : Integrable h μ := by
    refine Integrable.of_bound h.measurable.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨h.neg_one_le x, (h.nonpos x).trans zero_le_one⟩
  set V := μ.real Set.univ
  have hderiv : ∀ t ∈ Set.Icc 0 z,
      HasDerivAt (fun t ↦ h.partitionFunction μ t * Real.exp (-(V * h.pressure μ t))) 0 t := by
    intro t ht
    have ht' : Real.exp 1 * h.strength μ * |t| < 1 := by
      rw [abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans_lt hz
    obtain ⟨hp1, hp2⟩ := (h.hasDerivAt_pressure_density μ hh ht').1
    have hX := ((h.absConv_partitionSeries μ (|t| + 1)).hasDerivAt (lt_add_one |t|)).2
    have hc := AbsConv.const (z := t) V
    rw [derivative_partitionSeries, ((hc.1.mul hp1).1.mul (h.absConv_partitionSeries μ t)).2,
      (hc.1.mul hp1).2, hc.2, h.evalSum_partitionSeries μ t,
      funext (h.evalSum_partitionSeries μ)] at hX
    convert hX.mul ((hp2.const_mul V).neg.exp) using 1
    ring
  have hconst := constant_of_has_deriv_right_zero
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) z ⟨hz0, le_rfl⟩
  have hX0 : h.partitionFunction μ 0 = 1 := by
    rw [partitionFunction, tsum_eq_single 0 fun n hn ↦ by simp [hn]]
    simp [configIntegral, SimpleGraph.pairProd, Measure.real]
  have hp0 : h.pressure μ 0 = 0 := by simp [pressure]
  have hexp : h.partitionFunction μ z = Real.exp (V * h.pressure μ z) := by
    simp only [hX0, hp0, mul_zero, neg_zero, Real.exp_zero, mul_one] at hconst
    rwa [Real.exp_neg, mul_inv_eq_one₀ (Real.exp_ne_zero _)] at hconst
  rw [hexp]
  exact ⟨Real.exp_pos _, Real.log_exp _⟩

/-- At small activities the density is a strictly increasing function of the activity with a positive
derivative, between `z / 2` and `2 z`. -/
theorem exists_density_strictMono (hh : Integrable h μ) :
    ∃ r > 0, Real.exp 1 * h.strength μ * r < 1 ∧ StrictMonoOn (h.density μ) (Set.Icc 0 r) ∧
      ∀ z ∈ Set.Icc 0 r, z / 2 ≤ h.density μ z ∧ h.density μ z ≤ 2 * z ∧
        ∃ ρ' > 0, HasDerivAt (h.density μ) ρ' z := by
  have hC := h.strength_nonneg μ
  obtain ⟨s, hs0, hs⟩ := exists_gt_mul_lt_one (c := Real.exp 1 * h.strength μ) (z := 0) (by simp)
  have hs' : Real.exp 1 * h.strength μ * |s| < 1 := by rwa [abs_of_pos hs0]
  set ρ' : ℝ → ℝ := evalSum (PowerSeries.derivative (h.densitySeries μ))
  have hcont : ContinuousAt ρ' 0 :=
    ((h.hasDerivAt_pressure_density μ hh hs').2.1.hasDerivAt (by simpa using hs0)).2.continuousAt
  have hρ0 : ρ' 0 = 1 := by
    simp only [ρ', evalSum]
    rw [tsum_eq_single 0 fun n hn ↦ by simp [hn], PowerSeries.coeff_derivative,
      coeff_succ_densitySeries]
    simp
  have hnear : ∀ᶠ z in 𝓝 0, ρ' z ∈ Set.Ioo (1 / 2) 2 :=
    hcont.eventually_mem (by rw [hρ0]; exact Ioo_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.1 hnear
  have hr0 : 0 < min s (δ / 2) := lt_min hs0 (half_pos hδ0)
  have hder : ∀ z ∈ Set.Icc 0 (min s (δ / 2)),
      ρ' z ∈ Set.Ioo (1 / 2) 2 ∧ HasDerivAt (h.density μ) (ρ' z) z := by
    intro z hz
    have hzs := hz.2.trans (min_le_left _ _)
    have hzδ := hz.2.trans (min_le_right _ _)
    refine ⟨hδ (by rw [Real.dist_0_eq_abs, abs_of_nonneg hz.1]; linarith),
      (h.hasDerivAt_pressure_density μ hh ?_).2.2⟩
    rw [abs_of_nonneg hz.1]
    exact (mul_le_mul_of_nonneg_left hzs (by positivity)).trans_lt hs
  have hcontOn : ContinuousOn (h.density μ) (Set.Icc 0 (min s (δ / 2))) := fun z hz ↦
    (hder z hz).2.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (h.density μ) (interior (Set.Icc 0 (min s (δ / 2)))) := fun z hz ↦
    (hder z (interior_subset hz)).2.differentiableAt.differentiableWithinAt
  have hd0 : h.density μ 0 = 0 := by simp [density]
  refine ⟨min s (δ / 2), hr0, ?_, ?_, fun z hz ↦ ⟨?_, ?_, ρ' z, ?_, (hder z hz).2⟩⟩
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_lt hs
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcontOn fun z hz ↦ ?_
    have := hder z (interior_subset hz)
    rw [this.2.deriv]
    linarith [this.1.1]
  · have := (convex_Icc 0 (min s (δ / 2))).mul_sub_le_image_sub_of_le_deriv hcontOn hdiff
      (C := 1 / 2) (fun x hx ↦ by
        have := hder x (interior_subset hx)
        rw [this.2.deriv]; exact this.1.1.le) 0 ⟨le_rfl, hr0.le⟩ z hz hz.1
    rw [hd0] at this
    linarith
  · have := (convex_Icc 0 (min s (δ / 2))).image_sub_le_mul_sub_of_deriv_le hcontOn hdiff
      (C := 2) (fun x hx ↦ by
        have := hder x (interior_subset hx)
        rw [this.2.deriv]; exact this.1.2.le) 0 ⟨le_rfl, hr0.le⟩ z hz hz.1
    rw [hd0] at this
    linarith
  · linarith [(hder z hz).1.1]

open PowerSeries in
/-- The difference of the series of the pressure and of the truncated virial series, evaluated at
the series of the density, has no terms of degree at most `m`. -/
private theorem coeff_pressureSeries_sub (hh : Integrable h μ) (m : ℕ) :
    ∀ n < m + 1, coeff n (h.pressureSeries μ - (h.densitySeries μ - ∑ k ∈ Icc 2 m,
      PowerSeries.C ((k - 1 : ℝ) / k.factorial * h.irreducibleIntegral μ (k - 1)) *
        h.densitySeries μ ^ k)) = 0 := by
  have h0 : constantCoeff (h.densitySeries μ) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [densitySeries]
  have hs : HasSubst (h.densitySeries μ) := .of_constantCoeff_zero' h0
  set a : ℕ → ℝ := fun k ↦ (k - 1 : ℝ) / k.factorial * h.irreducibleIntegral μ (k - 1) with ha
  -- the truncated virial series
  set Q : ℝ⟦X⟧ := PowerSeries.X - ∑ k ∈ Icc 2 m, a k • PowerSeries.X ^ k with hQ
  have hQs : Q.subst (h.densitySeries μ) =
      h.densitySeries μ - ∑ k ∈ Icc 2 m, PowerSeries.C (a k) * h.densitySeries μ ^ k := by
    rw [← coe_substAlgHom hs, hQ]
    simp only [map_sub, map_sum, map_smul, map_pow, substAlgHom_X]
    simp only [smul_eq_C_mul]
  have hdvd : PowerSeries.X ^ (m + 1) ∣ h.virialSeries μ - Q := by
    rw [X_pow_dvd_iff]
    intro n hn
    have hsum : coeff n (∑ k ∈ Icc 2 m, a k • (PowerSeries.X : ℝ⟦X⟧) ^ k) =
        if n ∈ Icc 2 m then a n else 0 := by
      simp only [map_sum, map_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
    rw [map_sub, hQ, map_sub, hsum, virialSeries, coeff_mk, coeff_X]
    rcases n with _ | _ | n
    · simp
    · simp
    · have hmem : n + 1 + 1 ∈ Icc 2 m := mem_Icc.2 ⟨by omega, by omega⟩
      simp [ha, hmem]
  obtain ⟨R, hR⟩ := hdvd
  rw [← hQs, h.pressureSeries_eq μ hh, ← subst_sub hs, hR, subst_mul hs, subst_pow hs, subst_X hs]
  exact X_pow_dvd_iff.1 (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (X_dvd_iff.2 h0) _) _)

/-- **The virial expansion** with its remainder: at small activities the pressure is
`ρ - ∑_{k=2}^m (k - 1) / k! D_k ρ^k` up to a multiple of `ρ^{m+1}`, with `ρ` the density and `D_k` the
integral over the two-connected graphs on `k` points, one of them fixed. -/
theorem exists_virial_remainder (hh : Integrable h μ) (m : ℕ) :
    ∃ r > 0, ∃ K, ∀ z ∈ Set.Icc 0 r,
      |h.pressure μ z - (h.density μ z - ∑ k ∈ Icc 2 m,
        (k - 1 : ℝ) / k.factorial * h.irreducibleIntegral μ (k - 1) * h.density μ z ^ k)| ≤
        K * h.density μ z ^ (m + 1) := by
  have hC := h.strength_nonneg μ
  obtain ⟨r, hr0, hr, -, hbound⟩ := h.exists_density_strictMono μ hh
  have hconv : ∀ z ∈ Set.Icc 0 r, Real.exp 1 * h.strength μ * |z| < 1 := fun z hz ↦ by
    rw [abs_of_nonneg hz.1]
    exact (mul_le_mul_of_nonneg_left hz.2 (by positivity)).trans_lt hr
  set a : ℕ → ℝ := fun k ↦ (k - 1 : ℝ) / k.factorial * h.irreducibleIntegral μ (k - 1)
  -- the difference is the sum of a power series in the activity
  have hg : ∀ z ∈ Set.Icc 0 r,
      AbsConv (h.pressureSeries μ - (h.densitySeries μ - ∑ k ∈ Icc 2 m,
        PowerSeries.C (a k) * h.densitySeries μ ^ k)) z ∧
      evalSum (h.pressureSeries μ - (h.densitySeries μ - ∑ k ∈ Icc 2 m,
        PowerSeries.C (a k) * h.densitySeries μ ^ k)) z =
      h.pressure μ z - (h.density μ z - ∑ k ∈ Icc 2 m, a k * h.density μ z ^ k) := by
    intro z hz
    have hP := h.absConv_pressureSeries μ hh (hconv z hz)
    have hD := h.absConv_densitySeries μ hh (hconv z hz)
    have hterm := fun k ↦ (AbsConv.const (z := z) (a k)).1.mul (hD.pow k).1
    have hS := AbsConv.sum (Icc 2 m) fun k _ ↦ (hterm k).1
    refine ⟨(hP.sub (hD.sub hS.1).1).1, ?_⟩
    rw [(hP.sub (hD.sub hS.1).1).2, (hD.sub hS.1).2, hS.2, h.evalSum_pressureSeries μ hP,
      h.evalSum_densitySeries μ hD]
    congr 2
    refine sum_congr rfl fun k _ ↦ ?_
    rw [(hterm k).2, (hD.pow k).2, (AbsConv.const (a k)).2, h.evalSum_densitySeries μ hD]
  obtain ⟨K, hK0, hK⟩ := (hg r ⟨hr0.le, le_rfl⟩).1.exists_abs_le hr0
    (h.coeff_pressureSeries_sub μ hh m)
  refine ⟨r, hr0, K * 2 ^ (m + 1), fun z hz ↦ ?_⟩
  have hz2 : z ≤ 2 * h.density μ z := by linarith [(hbound z hz).1]
  calc _ = |evalSum _ z| := by rw [(hg z hz).2]
    _ ≤ K * |z| ^ (m + 1) := hK z (by rw [abs_of_nonneg hz.1]; exact hz.2)
    _ ≤ K * (2 * h.density μ z) ^ (m + 1) := by
        rw [abs_of_nonneg hz.1]
        have := hz.1
        gcongr
    _ = _ := by rw [mul_pow, mul_assoc]

end RepulsiveInteraction
