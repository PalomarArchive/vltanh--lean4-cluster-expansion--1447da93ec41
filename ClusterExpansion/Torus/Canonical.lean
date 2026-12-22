module

public import ClusterExpansion.Torus.GrandCanonical
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The thermodynamic limit of the canonical ensemble

The terms `Z_N z^N / N!` of the grand partition function are concentrated at the numbers `N` close
to the density times the volume, by Chernoff's bound and the limit of the grand canonical ensemble.
One more particle changes `Z_N / N!` by a bounded factor, so the terms at all such `N` are, on the
logarithmic scale of the volume, as large as the grand partition function.

## Main results

* `RepulsiveInteraction.configIntegral_succ_mem`: the bounds for the configuration integral with one
  more particle.
* `RepulsiveInteraction.exists_tendsto_log_configIntegral`: the limit of the logarithm of `Z_N / N!`
  divided by the volume.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology

namespace SimpleGraph

/-- The product over the pairs of `n + 1` points is the product over the pairs that contain the
point `0` times the product over the pairs of the other points. -/
theorem pairProd_univ_succ {R : Type*} [CommRing R] {n : ℕ} (f : Sym2 (Fin (n + 1)) → R) :
    pairProd f univ = (∏ i : Fin n, (1 + f s(0, i.succ))) *
      pairProd (fun e ↦ f (e.map Fin.succ)) univ := by
  have hu : (univ : Finset (Fin (n + 1))) = cons 0 (univ.map (Fin.succEmb n)) (by simp) := by
    ext i; refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp
  have h1 : pairProd f univ = (∏ i : Fin n, (1 + f s(0, i.succ))) *
      pairProd f (univ.map (Fin.succEmb n)) := by
    unfold pairProd
    rw [hu, sym2_cons, filter_disjUnion, prod_disjUnion]
    congr 1
    rw [prod_filter, prod_map, prod_cons, prod_map]
    simp [(Fin.succ_ne_zero _).symm]
  rw [h1, pairProd_map]
  rfl

end SimpleGraph

namespace RepulsiveInteraction

/-- The product of factors `1 + f i` between `0` and `1` is at least `1 + ∑ f i` and at most `1`. -/
private theorem prod_one_add_mem {ι : Type*} (s : Finset ι) {f : ι → ℝ} (h1 : ∀ i, -1 ≤ f i)
    (h0 : ∀ i, f i ≤ 0) : 1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) ∧ 0 ≤ ∏ i ∈ s, (1 + f i) ∧
      ∏ i ∈ s, (1 + f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have := h1 i
    have := h0 i
    have := ih.2.1
    have := ih.2.2
    exact ⟨by nlinarith [ih.1], mul_nonneg (by linarith) ih.2.1, by nlinarith⟩

variable {X : Type*} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X]
  (h : RepulsiveInteraction X) (μ : Measure X)

omit [MeasurableAdd₂ X] [MeasurableNeg X] in
/-- The product over the pairs of particles is between `0` and `1`. -/
private theorem pairProd_edge_mem {V : Type*} [DecidableEq V] (x : V → X) (S : Finset V) :
    0 ≤ SimpleGraph.pairProd (h.edge x) S ∧ SimpleGraph.pairProd (h.edge x) S ≤ 1 := by
  refine (prod_one_add_mem _ (fun e ↦ ?_) fun e ↦ ?_).2 <;> induction e with | _ i j => ?_
  exacts [h.neg_one_le _, h.nonpos _]

omit [MeasurableAdd₂ X] [MeasurableNeg X] in
/-- The configuration integrals are nonnegative. -/
theorem configIntegral_nonneg (N : ℕ) : 0 ≤ h.configIntegral μ N :=
  integral_nonneg fun x ↦ (h.pairProd_edge_mem x _).1

/-- The product over the pairs of particles is a measurable function of the positions. -/
private theorem measurable_pairProd_edge {V : Type*} [DecidableEq V] (S : Finset V) :
    Measurable fun x : V → X ↦ SimpleGraph.pairProd (h.edge x) S := by
  unfold SimpleGraph.pairProd
  refine Finset.measurable_fun_prod _ fun e _ ↦ Measurable.const_add ?_ 1
  induction e with
  | _ i j =>
    simp only [edge_mk, sub_eq_add_neg]
    exact h.measurable.comp ((measurable_pi_apply i).add (measurable_pi_apply j).neg)

variable [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]

omit [MeasurableNeg X] in
/-- The integral over the position of one particle of its interactions with `n` other particles. -/
private theorem integral_prod_one_add_mem {n : ℕ} (y : Fin n → X) :
    μ.real Set.univ - n * h.strength μ ≤ ∫ x, ∏ i, (1 + h (x - y i)) ∂μ ∧
      ∫ x, ∏ i, (1 + h (x - y i)) ∂μ ≤ μ.real Set.univ := by
  have hm : ∀ i, Measurable fun x ↦ h (x - y i) := fun i ↦ by
    simp only [sub_eq_add_neg]
    exact h.measurable.comp (measurable_id.add_const _)
  have hint : ∀ i, Integrable (fun x ↦ h (x - y i)) μ := fun i ↦
    Integrable.of_bound (hm i).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨h.neg_one_le _, (h.nonpos _).trans zero_le_one⟩)
  have hmem := fun x ↦ prod_one_add_mem univ (f := fun i ↦ h (x - y i))
    (fun i ↦ h.neg_one_le _) (fun i ↦ h.nonpos _)
  have hintp : Integrable (fun x ↦ ∏ i, (1 + h (x - y i))) μ :=
    Integrable.of_bound (Finset.measurable_fun_prod _ fun i _ ↦
      (hm i).const_add 1).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hmem x).2.1]; exact (hmem x).2.2)
  have hstr : ∀ i, ∫ x, h (x - y i) ∂μ = - h.strength μ := by
    intro i
    simp only [sub_eq_add_neg, strength, abs_of_nonpos (h.nonpos _), integral_neg, neg_neg]
    simp only [add_comm _ (-y i)]
    exact integral_add_left_eq_self (fun x ↦ h x) (-y i)
  constructor
  · calc μ.real Set.univ - n * h.strength μ = ∫ x, (1 + ∑ i, h (x - y i)) ∂μ := by
          rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ ↦ hint i),
            integral_finsetSum _ fun i _ ↦ hint i]
          rw [sum_congr rfl fun i _ ↦ hstr i]
          simp [sub_eq_add_neg]
      _ ≤ _ := integral_mono ((integrable_const _).add (integrable_finsetSum _ fun i _ ↦ hint i))
          hintp fun x ↦ (hmem x).1
  · calc _ ≤ ∫ x, (1 : ℝ) ∂μ := integral_mono hintp (integrable_const _) fun x ↦ (hmem x).2.2
      _ = _ := by simp

/-- One more particle multiplies the configuration integral by at most the volume, and by at least
the volume less the integral of `|h|` for each particle present. -/
theorem configIntegral_succ_mem (N : ℕ) :
    h.configIntegral μ N * (μ.real Set.univ - N * h.strength μ) ≤ h.configIntegral μ (N + 1) ∧
      h.configIntegral μ (N + 1) ≤ h.configIntegral μ N * μ.real Set.univ := by
  have hint : ∀ N, Integrable (fun x : Fin N → X ↦ SimpleGraph.pairProd (h.edge x) univ)
      (Measure.pi fun _ ↦ μ) := fun N ↦
    Integrable.of_bound (h.measurable_pairProd_edge univ).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (h.pairProd_edge_mem x _).1]
        exact (h.pairProd_edge_mem x _).2)
  have hsplit : ∀ (x : X) (y : Fin N → X),
      SimpleGraph.pairProd (h.edge (Fin.cons x y : Fin (N + 1) → X)) univ =
        SimpleGraph.pairProd (h.edge y) univ * ∏ i, (1 + h (x - y i)) := by
    intro x y
    rw [SimpleGraph.pairProd_univ_succ, mul_comm]
    congr 2
    ext e
    induction e with | _ i j => simp
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ μ) 0).symm
  have hcons : ∀ z : X × (Fin N → X), (MeasurableEquiv.piFinSuccAbove (fun _ ↦ X) 0).symm z =
      (Fin.cons z.1 z.2 : Fin (N + 1) → X) := fun z ↦ Fin.insertNth_zero' _ _
  have hF : Integrable (fun z : X × (Fin N → X) ↦ SimpleGraph.pairProd (h.edge z.2) univ *
      ∏ i, (1 + h (z.1 - z.2 i))) (μ.prod (Measure.pi fun _ ↦ μ)) := by
    refine ((hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr
      (hint (N + 1))).congr (ae_of_all _ fun z ↦ ?_)
    rw [Function.comp_apply, hcons, hsplit]
  have key : h.configIntegral μ (N + 1) = ∫ y : Fin N → X, SimpleGraph.pairProd (h.edge y) univ *
      ∫ x, ∏ i, (1 + h (x - y i)) ∂μ ∂Measure.pi fun _ ↦ μ := by
    unfold configIntegral
    rw [← hmp.integral_comp']
    simp only [hcons, hsplit]
    rw [integral_prod_symm _ hF]
    simp only [integral_const_mul]
  have hintr : Integrable (fun y : Fin N → X ↦ SimpleGraph.pairProd (h.edge y) univ *
      ∫ x, ∏ i, (1 + h (x - y i)) ∂μ) (Measure.pi fun _ ↦ μ) := by
    simpa only [integral_const_mul] using hF.integral_prod_right
  rw [key]
  unfold configIntegral
  rw [← integral_mul_const, ← integral_mul_const]
  exact ⟨integral_mono ((hint N).mul_const _) hintr fun y ↦ mul_le_mul_of_nonneg_left
      (h.integral_prod_one_add_mem μ y).1 (h.pairProd_edge_mem y _).1,
    integral_mono hintr ((hint N).mul_const _) fun y ↦ mul_le_mul_of_nonneg_left
      (h.integral_prod_one_add_mem μ y).2 (h.pairProd_edge_mem y _).1⟩

section Coefficients

/-- A sequence with `b (N + 1) / b N` at least `(A - N C) / (N + 1)` is positive as long as
`N C ≤ A / 2`. -/
private theorem coeff_pos {b : ℕ → ℝ} {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C) (hb0 : 0 < b 0)
    (hlow : ∀ N : ℕ, b N * (A - N * C) ≤ (N + 1) * b (N + 1)) :
    ∀ N : ℕ, (N : ℝ) * C ≤ A / 2 → 0 < b N := by
  intro N
  induction N with
  | zero => exact fun _ ↦ hb0
  | succ N ih =>
    intro hN
    push_cast at hN
    have h1 : (N : ℝ) * C ≤ A / 2 := by nlinarith
    have h2 : 0 < b N * (A - N * C) := mul_pos (ih h1) (by linarith)
    exact pos_of_mul_pos_right (h2.trans_le (hlow N)) (by positivity)

/-- When `N` moves between `ρ A / 2` and `2 ρ A`, each step changes `log (b N)` by a bounded
amount. -/
private theorem log_coeff_le {b : ℕ → ℝ} {A C ρ q : ℝ} (hA : 0 < A) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hρC : 2 * ρ * C ≤ 1 / 2) (hq0 : 0 < q) (hq2 : 2 / ρ ≤ q) (hq3 : 4 * ρ ≤ q) (hb0 : 0 < b 0)
    (hlow : ∀ N : ℕ, b N * (A - N * C) ≤ (N + 1) * b (N + 1))
    (hup : ∀ N : ℕ, (N + 1) * b (N + 1) ≤ b N * A) {M N : ℕ} (hM : ρ * A / 2 ≤ M)
    (hM' : M ≤ 2 * ρ * A) (hN : ρ * A / 2 ≤ N) (hN' : N ≤ 2 * ρ * A) :
    Real.log (b M) ≤ Real.log (b N) + |(N : ℝ) - M| * Real.log q := by
  have hpos : ∀ N : ℕ, (N : ℝ) ≤ 2 * ρ * A → 0 < b N := fun N hN ↦
    coeff_pos hA hC hb0 hlow N (by nlinarith [mul_le_mul_of_nonneg_right hN hC])
  have hstep : ∀ N : ℕ, ρ * A / 2 ≤ N → ((N : ℝ) + 1) ≤ 2 * ρ * A →
      Real.log (b (N + 1)) ≤ Real.log (b N) + Real.log q ∧
        Real.log (b N) ≤ Real.log (b (N + 1)) + Real.log q := by
    intro N h1 h2
    have hbN := hpos N (by linarith)
    have hbN' := hpos (N + 1) (by exact_mod_cast h2)
    rw [← Real.log_mul hbN.ne' hq0.ne', ← Real.log_mul hbN'.ne' hq0.ne']
    constructor <;> refine Real.log_le_log (by assumption) ?_
    · rw [div_le_iff₀ hρ] at hq2
      have h3 : b (N + 1) * (ρ * A / 2) ≤ b N * A := by nlinarith [hup N]
      have h4 : b (N + 1) * ρ ≤ b N * 2 := by
        refine le_of_mul_le_mul_right ?_ hA
        linarith
      refine le_of_mul_le_mul_right (h4.trans ?_) hρ
      nlinarith
    · have h3 : b N * (A / 2) ≤ b N * (A - N * C) := by
        refine mul_le_mul_of_nonneg_left ?_ hbN.le
        nlinarith [mul_le_mul_of_nonneg_right h2 hC]
      have h4 : b N * A ≤ b (N + 1) * (4 * ρ) * A := by nlinarith [hlow N]
      exact (le_of_mul_le_mul_right h4 hA).trans (mul_le_mul_of_nonneg_left hq3 hbN'.le)
  have hmain : ∀ M : ℕ, ρ * A / 2 ≤ M → ∀ N : ℕ, M ≤ N → (N : ℝ) ≤ 2 * ρ * A →
      Real.log (b N) ≤ Real.log (b M) + ((N : ℝ) - M) * Real.log q ∧
        Real.log (b M) ≤ Real.log (b N) + ((N : ℝ) - M) * Real.log q := by
    intro M hM N hMN
    induction N, hMN using Nat.le_induction with
    | base => simp
    | succ N hMN ih =>
      intro hN
      push_cast at hN ⊢
      have hMN' : (M : ℝ) ≤ N := by exact_mod_cast hMN
      obtain ⟨h1, h2⟩ := ih (by linarith)
      obtain ⟨h3, h4⟩ := hstep N (hM.trans hMN') hN
      constructor <;> linarith
  rcases le_total M N with hMN | hMN
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hMN))]
    exact (hmain M hM N hMN hN').2
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hMN))]
    exact (hmain N hN M hMN hM').1

/-- For a function `p` with the derivative `ρ / z` at `z`, the difference `p (z eᵗ) - p z` is less
than `t σ` for some `t` of the sign of `σ - ρ`. -/
private theorem exists_lt_mul_of_hasDerivAt {p : ℝ → ℝ} {r z ρ σ : ℝ} (hz : z ∈ Set.Ioo 0 r)
    (hp : HasDerivAt p (ρ / z) z) (hσ : σ ≠ ρ) :
    ∃ t : ℝ, 0 < t * (σ - ρ) ∧ z * Real.exp t ∈ Set.Ioo 0 r ∧
      p (z * Real.exp t) - p z < t * σ := by
  have hexp : HasDerivAt (fun t ↦ z * Real.exp t) z 0 := by
    simpa using (Real.hasDerivAt_exp 0).const_mul z
  have hcomp : HasDerivAt (fun t ↦ p (z * Real.exp t)) ρ 0 := by
    have h1 : HasDerivAt p (ρ / z) (z * Real.exp 0) := by simpa using hp
    have := h1.comp (0 : ℝ) hexp
    rwa [div_mul_cancel₀ _ hz.1.ne'] at this
  have hdom : ∀ᶠ t in 𝓝 (0 : ℝ), z * Real.exp t ∈ Set.Ioo 0 r :=
    hexp.continuousAt.eventually_mem (Ioo_mem_nhds (by simpa using hz.1) (by simpa using hz.2))
  have hslope := hasDerivAt_iff_tendsto_slope.mp hcomp
  rcases hσ.lt_or_gt with hlt | hlt
  · have h1 := (hslope.mono_left (nhdsLT_le_nhdsNE 0)).eventually (lt_mem_nhds hlt)
    obtain ⟨t, h1, h2, h3⟩ := (h1.and ((hdom.filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin)).exists
    have h3 : t < 0 := h3
    refine ⟨t, mul_pos_of_neg_of_neg h3 (by linarith), h2, ?_⟩
    rw [slope_def_field, lt_div_iff_of_neg (by simpa using h3)] at h1
    simpa [mul_comm] using h1
  · have h1 := (hslope.mono_left (nhdsGT_le_nhdsNE 0)).eventually (gt_mem_nhds hlt)
    obtain ⟨t, h1, h2, h3⟩ := (h1.and ((hdom.filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin)).exists
    have h3 : 0 < t := h3
    refine ⟨t, mul_pos h3 (by linarith), h2, ?_⟩
    rw [slope_def_field, div_lt_iff₀ (by simpa using h3)] at h1
    simpa [mul_comm] using h1

variable {A : ℕ → ℝ} {b : ℕ → ℕ → ℝ} {p : ℝ → ℝ} {r z ρ : ℝ}

/-- **Chernoff's bound.** If `p w - p z < t σ` with `w = z eᵗ`, the generating function at `w`, with
the factor `exp (- t σ A)`, is at most a quarter of the generating function at `z`. -/
private theorem eventually_genFun_mul_exp_le (hA : Tendsto A atTop atTop)
    (hpos : ∀ᶠ k in atTop, ∀ w ∈ Set.Ioo 0 r, 0 < ∑' N, b k N * w ^ N)
    (hlim : ∀ w ∈ Set.Ioo 0 r,
      Tendsto (fun k ↦ Real.log (∑' N, b k N * w ^ N) / A k) atTop (𝓝 (p w)))
    (hz : z ∈ Set.Ioo 0 r) {t σ : ℝ} (ht : z * Real.exp t ∈ Set.Ioo 0 r)
    (hlt : p (z * Real.exp t) - p z < t * σ) :
    ∀ᶠ k in atTop, (∑' N, b k N * (z * Real.exp t) ^ N) * Real.exp (-(t * σ * A k)) ≤
      (∑' N, b k N * z ^ N) / 4 := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_between hlt
  have h1 := ((hlim _ ht).sub (hlim z hz)).eventually (gt_mem_nhds hδ)
  filter_upwards [h1, hpos, hA.eventually_gt_atTop 0,
    hA.eventually_ge_atTop (Real.log 4 / (t * σ - δ))] with k h1 h2 h3 h4
  have hw := h2 _ ht
  have hz' := h2 z hz
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul hw.ne'
    (Real.exp_pos _).ne', Real.log_exp, Real.log_div hz'.ne' (by norm_num)]
  rw [← sub_div, div_lt_iff₀ h3] at h1
  rw [div_le_iff₀ (by linarith)] at h4
  linarith

/-- **Concentration.** One of the terms with `N` close to `ρ A` is, up to a factor of the order of
`A`, as large as the whole generating function. -/
private theorem eventually_exists_large_term (hA : Tendsto A atTop atTop) (hb : ∀ k N, 0 ≤ b k N)
    (hpos : ∀ᶠ k in atTop, ∀ w ∈ Set.Ioo 0 r, 0 < ∑' N, b k N * w ^ N)
    (hlim : ∀ w ∈ Set.Ioo 0 r,
      Tendsto (fun k ↦ Real.log (∑' N, b k N * w ^ N) / A k) atTop (𝓝 (p w)))
    (hz : z ∈ Set.Ioo 0 r) (hρ : 0 < ρ) (hp : HasDerivAt p (ρ / z) z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ M : ℕ, |M - ρ * A k| ≤ ε * A k ∧
      ∑' N, b k N * z ^ N ≤ 2 * (ρ + ε + 2) * A k * (b k M * z ^ M) := by
  obtain ⟨t, ht0, ht, htlt⟩ := exists_lt_mul_of_hasDerivAt (σ := ρ + ε) hz hp (by linarith)
  obtain ⟨s, hs0, hs, hslt⟩ := exists_lt_mul_of_hasDerivAt (σ := ρ - ε) hz hp (by linarith)
  have ht0 : 0 < t := pos_of_mul_pos_left ht0 (by linarith)
  have hs0 : s < 0 := by nlinarith
  filter_upwards [hpos, hA.eventually_ge_atTop 1,
    eventually_genFun_mul_exp_le hA hpos hlim hz ht htlt,
    eventually_genFun_mul_exp_le hA hpos hlim hz hs hslt] with k hk hA1 h1 h2
  set Ξ : ℝ → ℝ := fun w ↦ ∑' N, b k N * w ^ N with hΞ
  have hsum : ∀ w ∈ Set.Ioo 0 r, Summable fun N ↦ b k N * w ^ N := fun w hw ↦ by
    by_contra hns
    exact (hk w hw).ne' (tsum_eq_zero_of_not_summable hns)
  have hT0 : ∀ N, 0 ≤ b k N * z ^ N := fun N ↦ mul_nonneg (hb k N) (pow_nonneg hz.1.le _)
  have hAk : 0 < A k := by linarith
  by_contra! hcon
  set S : Finset ℕ := {N ∈ range (⌊(ρ + ε) * A k⌋₊ + 1) | |(N : ℝ) - ρ * A k| ≤ ε * A k} with hS
  have hcard : (#S : ℝ) ≤ (ρ + ε + 1) * A k := by
    calc (#S : ℝ) ≤ (⌊(ρ + ε) * A k⌋₊ + 1 : ℕ) := by
          exact_mod_cast (card_filter_le _ _).trans (card_range _).le
      _ ≤ (ρ + ε) * A k + 1 := by
          push_cast
          linarith [Nat.floor_le (show 0 ≤ (ρ + ε) * A k by positivity)]
      _ ≤ _ := by linarith
  set c : ℝ := Ξ z / (2 * (ρ + ε + 2) * A k) with hc
  have hcpos : 0 < c := div_pos (hk z hz) (by positivity)
  have hSsum : ∑ N ∈ S, b k N * z ^ N < Ξ z / 2 := by
    calc ∑ N ∈ S, b k N * z ^ N ≤ #S • c := by
          refine sum_le_card_nsmul _ _ _ fun N hN ↦ ?_
          rw [hc, le_div_iff₀ (by positivity), mul_comm]
          exact (hcon N (mem_filter.mp hN).2).le
      _ ≤ (ρ + ε + 1) * A k * c := by rw [nsmul_eq_mul]; gcongr
      _ < (ρ + ε + 2) * A k * c := by gcongr; linarith
      _ = Ξ z / 2 := by rw [hc]; field_simp
  have hpt : ∀ N, b k N * z ^ N ≤ (if N ∈ S then b k N * z ^ N else 0) +
      (b k N * (z * Real.exp t) ^ N * Real.exp (-(t * (ρ + ε) * A k)) +
        b k N * (z * Real.exp s) ^ N * Real.exp (-(s * (ρ - ε) * A k))) := by
    intro N
    have hform : ∀ t σ : ℝ, b k N * (z * Real.exp t) ^ N * Real.exp (-(t * σ * A k)) =
        b k N * z ^ N * Real.exp (t * (N - σ * A k)) := by
      intro t σ
      rw [mul_pow, ← Real.exp_natCast_mul, ← mul_assoc, mul_assoc _ (Real.exp _), ← Real.exp_add]
      ring_nf
    rw [hform, hform]
    have hge : ∀ u : ℝ, 0 ≤ u → b k N * z ^ N ≤ b k N * z ^ N * Real.exp u := fun u hu ↦
      le_mul_of_one_le_right (hT0 N) (Real.one_le_exp hu)
    have hge0 : ∀ u : ℝ, 0 ≤ b k N * z ^ N * Real.exp u := fun u ↦
      mul_nonneg (hT0 N) (Real.exp_pos _).le
    by_cases hN : N ∈ S
    · rw [ite_eq_left hN]
      linarith [hge0 (t * (N - (ρ + ε) * A k)), hge0 (s * (N - (ρ - ε) * A k))]
    · rw [ite_eq_right hN, zero_add]
      by_cases hN1 : (ρ + ε) * A k ≤ N
      · linarith [hge (t * (N - (ρ + ε) * A k)) (mul_nonneg ht0.le (by linarith)),
          hge0 (s * (N - (ρ - ε) * A k))]
      · by_cases hN2 : (N : ℝ) ≤ (ρ - ε) * A k
        · linarith [hge (s * (N - (ρ - ε) * A k)) (mul_nonneg_of_nonpos_of_nonpos hs0.le
            (by linarith)), hge0 (t * (N - (ρ + ε) * A k))]
        · push Not at hN1 hN2
          refine absurd (mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩) hN
          · exact Nat.lt_succ_of_le (Nat.le_floor hN1.le)
          · rw [abs_le]; constructor <;> linarith
  have hle : Ξ z ≤ ∑ N ∈ S, b k N * z ^ N +
      (Ξ (z * Real.exp t) * Real.exp (-(t * (ρ + ε) * A k)) +
        Ξ (z * Real.exp s) * Real.exp (-(s * (ρ - ε) * A k))) := by
    have hs1 := (hsum _ ht).mul_right (Real.exp (-(t * (ρ + ε) * A k)))
    have hs2 := (hsum _ hs).mul_right (Real.exp (-(s * (ρ - ε) * A k)))
    have hs3 : Summable fun N ↦ if N ∈ S then b k N * z ^ N else 0 :=
      summable_of_ne_finset_zero (s := S) fun N hN ↦ ite_eq_right hN
    have := (hsum z hz).tsum_le_tsum hpt (hs3.add (hs1.add hs2))
    rwa [hs3.tsum_add (hs1.add hs2), hs1.tsum_add hs2, tsum_mul_right, tsum_mul_right,
      tsum_eq_sum (s := S) fun N hN ↦ ite_eq_right hN,
      sum_congr rfl fun N hN ↦ ite_eq_left hN] at this
  linarith

/-- **From the generating function to its coefficients.** Let the logarithm of `∑ b_k(N) w^N`,
divided by `A_k`, tend to `p w` as `A_k → ∞`, and let `ρ = z p'(z)`. If `N_k / A_k → ρ` and the
ratios `b_k(N + 1) / b_k(N)` are between `(A_k - N C) / (N + 1)` and `A_k / (N + 1)`, the logarithm
of `b_k(N_k)`, divided by `A_k`, tends to `p z - ρ log z`. -/
private theorem tendsto_log_coeff {C : ℝ} (hA : Tendsto A atTop atTop) (hb : ∀ k N, 0 ≤ b k N)
    (hpos : ∀ᶠ k in atTop, ∀ w ∈ Set.Ioo 0 r, 0 < ∑' N, b k N * w ^ N)
    (hlim : ∀ w ∈ Set.Ioo 0 r,
      Tendsto (fun k ↦ Real.log (∑' N, b k N * w ^ N) / A k) atTop (𝓝 (p w)))
    (hz : z ∈ Set.Ioo 0 r) (hρ : 0 < ρ) (hp : HasDerivAt p (ρ / z) z) (hC : 0 ≤ C)
    (hρC : 2 * ρ * C ≤ 1 / 2) (hb0 : ∀ k, 0 < b k 0)
    (hlow : ∀ᶠ k in atTop, ∀ N : ℕ, b k N * (A k - N * C) ≤ (N + 1) * b k (N + 1))
    (hup : ∀ᶠ k in atTop, ∀ N : ℕ, (N + 1) * b k (N + 1) ≤ b k N * A k)
    {N : ℕ → ℕ} (hN : Tendsto (fun k ↦ (N k : ℝ) / A k) atTop (𝓝 ρ)) :
    Tendsto (fun k ↦ Real.log (b k (N k)) / A k) atTop (𝓝 (p z - ρ * Real.log z)) := by
  have hnear : ∀ ε > 0, ∀ᶠ k in atTop, |N k - ρ * A k| ≤ ε * A k := by
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hN) ε hε, hA.eventually_gt_atTop 0] with k hk hAk
    rw [Real.dist_eq] at hk
    calc |N k - ρ * A k| = |(N k : ℝ) / A k - ρ| * A k := by
          rw [← abs_of_pos hAk, ← abs_mul, abs_of_pos hAk]; congr 1; field_simp
      _ ≤ _ := by gcongr
  have hposN : ∀ᶠ k in atTop, 0 < b k (N k) := by
    filter_upwards [hnear ρ hρ, hlow, hA.eventually_gt_atTop 0] with k h1 h2 hAk
    refine coeff_pos hAk hC (hb0 k) h2 _ ?_
    have h3 : (N k : ℝ) ≤ 2 * ρ * A k := by linarith [(abs_le.mp h1).2]
    nlinarith [mul_le_mul_of_nonneg_right h3 hC]
  refine tendsto_order.mpr ⟨fun ℓ hℓ ↦ ?_, fun ℓ hℓ ↦ ?_⟩
  · set q : ℝ := 1 + 2 / ρ + 4 * ρ with hq
    have hρ' : 0 < 2 / ρ := by positivity
    have hq1 : 1 ≤ q := by linarith
    set K : ℝ := |Real.log z| + 2 * Real.log q with hK
    have hK0 : 0 ≤ K := by have := Real.log_nonneg hq1; positivity
    set η : ℝ := p z - ρ * Real.log z - ℓ with hη
    have hη0 : 0 < η := by linarith
    set ε : ℝ := min (ρ / 2) (η / (2 * (K + 1))) with hε
    have hε0 : 0 < ε := by positivity
    have hεK : ε * K < η := by
      have h1 : ε * (2 * (K + 1)) ≤ η :=
        (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      nlinarith
    have hlog : Tendsto (fun k ↦ Real.log (2 * (ρ + ε + 2) * A k) / A k) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ Real.log (2 * (ρ + ε + 2)) / x + Real.log x / x) atTop
          (𝓝 (0 + 0)) :=
        (tendsto_const_nhds.div_atTop tendsto_id).add
          (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero)
      rw [add_zero] at h1
      refine (h1.comp hA).congr' ?_
      filter_upwards [hA.eventually_gt_atTop 0] with k hk
      rw [Function.comp_apply, Real.log_mul (by positivity) hk.ne', add_div]
    have hmain : Tendsto (fun k ↦ Real.log (∑' N, b k N * z ^ N) / A k -
        Real.log (2 * (ρ + ε + 2) * A k) / A k - ρ * Real.log z - ε * K) atTop
        (𝓝 (p z - 0 - ρ * Real.log z - ε * K)) :=
      (((hlim z hz).sub hlog).sub_const _).sub_const _
    filter_upwards [hmain.eventually (lt_mem_nhds (show ℓ < _ by linarith)), hposN, hpos, hlow, hup,
      hA.eventually_gt_atTop 0, hnear ε hε0,
      eventually_exists_large_term hA hb hpos hlim hz hρ hp hε0] with k h1 h2 h3 h4 h5 hAk h6 h7
    obtain ⟨M, hM, hMle⟩ := h7
    refine h1.trans_le ?_
    have hερ : ε * A k ≤ ρ / 2 * A k := mul_le_mul_of_nonneg_right (min_le_left _ _) hAk.le
    have hM' := abs_le.mp hM
    have h6' := abs_le.mp h6
    have hρA : 0 < ρ * A k := by positivity
    have hbM : 0 < b k M := coeff_pos hAk hC (hb0 k) h4 _ (by
      have h3 : (M : ℝ) ≤ 2 * ρ * A k := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h3 hC])
    have hstep := log_coeff_le hAk hC hρ hρC (by linarith) (by linarith) (by linarith) (hb0 k) h4 h5
      (q := q) (M := M) (N := N k) (by linarith) (by linarith) (by linarith) (by linarith)
    have hdist : |(N k : ℝ) - M| * Real.log q ≤ 2 * ε * A k * Real.log q := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg hq1)
      rw [abs_le]; constructor <;> linarith
    have hterm := Real.log_le_log (h3 z hz) hMle
    rw [Real.log_mul (by positivity) (mul_pos hbM (pow_pos hz.1 _)).ne',
      Real.log_mul hbM.ne' (pow_pos hz.1 _).ne', Real.log_pow] at hterm
    have hMz : M * Real.log z ≤ ρ * A k * Real.log z + ε * A k * |Real.log z| := by
      have h8 : (M - ρ * A k) * Real.log z ≤ ε * A k * |Real.log z| :=
        (le_abs_self _).trans (by rw [abs_mul]; gcongr)
      linarith
    rw [← sub_div, le_div_iff₀ hAk, sub_mul, sub_mul, div_mul_cancel₀ _ hAk.ne', hK]
    linarith
  · have hmain : Tendsto (fun k ↦ Real.log (∑' N, b k N * z ^ N) / A k - N k / A k * Real.log z)
        atTop (𝓝 (p z - ρ * Real.log z)) := (hlim z hz).sub (hN.mul_const _)
    filter_upwards [hmain.eventually (gt_mem_nhds hℓ), hposN, hpos, hA.eventually_gt_atTop 0]
      with k h1 h2 h3 hAk
    refine lt_of_le_of_lt ?_ h1
    have hsum : Summable fun N ↦ b k N * z ^ N := by
      by_contra hns
      exact (h3 z hz).ne' (tsum_eq_zero_of_not_summable hns)
    have hle := hsum.le_tsum (N k) fun N _ ↦ mul_nonneg (hb k N) (pow_nonneg hz.1.le _)
    have := Real.log_le_log (mul_pos h2 (pow_pos hz.1 _)) hle
    rw [Real.log_mul h2.ne' (pow_pos hz.1 _).ne', Real.log_pow] at this
    rw [div_mul_eq_mul_div, ← sub_div]
    gcongr
    linarith

end Coefficients

variable {D : ℕ} {h : RepulsiveInteraction (Fin D → ℝ)} {a : ℝ}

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
  have hint := integrable_of_range ha
  obtain ⟨r₀, hr₀, hr₀C, -, hdens⟩ := h.exists_density_strictMono volume hint
  set C := h.strength volume with hCdef
  have hC : 0 ≤ C := integral_nonneg fun x ↦ abs_nonneg _
  refine ⟨min r₀ (1 / (8 * (C + 1))), by positivity, fun z hz N L _ hL hN ↦ ?_⟩
  set r := min r₀ (1 / (8 * (C + 1))) with hr
  have hconv : ∀ w ∈ Set.Ioo 0 r, Real.exp 1 * C * w < 1 := fun w hw ↦
    lt_of_le_of_lt (by gcongr; exact (hw.2.trans_le (min_le_left _ _)).le) hr₀C
  obtain ⟨hd1, hd2, -⟩ := hdens z ⟨hz.1.le, (hz.2.trans_le (min_le_left _ _)).le⟩
  have hz1 := hz.1
  have hzC : z * (8 * (C + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (hz.2.trans_le (min_le_right _ _)).le
  have hfin : ∀ᶠ k in atTop, 2 * a < L k := hL.eventually_gt_atTop _
  have hform : ∀ k w, (h' (L k)).partitionFunction volume w =
      ∑' N, (h' (L k)).configIntegral volume N / N.factorial * w ^ N := fun k w ↦ rfl
  have hratio : ∀ k (N : ℕ), ((N : ℝ) + 1) *
      ((h' (L k)).configIntegral volume (N + 1) / (N + 1).factorial) =
        (h' (L k)).configIntegral volume (N + 1) / N.factorial := by
    intro k N
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  refine tendsto_log_coeff (A := fun k ↦ L k ^ D) (C := C) (r := r) (z := z)
    (b := fun k N ↦ (h' (L k)).configIntegral volume N / N.factorial) (p := h.pressure volume)
    ((tendsto_pow_atTop hD.ne').comp hL)
    (fun k N ↦ div_nonneg ((h' (L k)).configIntegral_nonneg volume N) (by positivity)) ?_ ?_ hz
    (by linarith) (h.hasDerivAt_pressure volume hint hz.1 (hconv z hz)) hC (by nlinarith)
    ?_ ?_ ?_ hN
  · filter_upwards [hfin] with k hk w hw
    exact ((h' (L k)).log_partitionFunction volume hw.1.le
      (by rw [(hh' _ hk).strength_eq ha hk.le]; exact hconv w hw)).1
  · exact fun w hw ↦ tendsto_log_partitionFunction hD ha0 ha h' hh' hw.1.le (hconv w hw) hL
  · intro k
    simp [configIntegral, SimpleGraph.pairProd]
  · filter_upwards [hfin] with k hk N
    have := ((h' (L k)).configIntegral_succ_mem volume N).1
    rw [volume_real_torus, (hh' _ hk).strength_eq ha hk.le] at this
    rw [hratio, div_mul_eq_mul_div]
    gcongr
  · filter_upwards with k N
    have := ((h' (L k)).configIntegral_succ_mem volume N).2
    rw [volume_real_torus] at this
    rw [hratio, div_mul_eq_mul_div]
    gcongr

end RepulsiveInteraction
