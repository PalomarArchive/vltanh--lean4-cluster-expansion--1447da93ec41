module

public import ClusterExpansion.Integral.Recursion
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution

/-! # Mayer's two theorems for formal power series

In powers of the activity `z`, the logarithm of the grand partition function has the integrals over
connected graphs as its coefficients (Mayer's first theorem). In powers of the density `ρ`, the
pressure has the integrals over two-connected graphs as its coefficients (Mayer's second theorem):

`p = ρ - ∑_{k ≥ 2} (k - 1) / k! D_k ρ^k`,

with `D_k` the integral over the two-connected graphs on `k` points, one of them fixed.
-/

@[expose] public section

open Finset MeasureTheory PowerSeries

/-! ### Exponential generating functions and retractions -/

/-- The derivative of a finite product. -/
private theorem derivative_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → ℝ⟦X⟧) :
    derivative (∏ j ∈ s, F j) = ∑ i ∈ s, derivative (F i) * ∏ j ∈ s.erase i, F j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, Derivation.leibniz, ih, sum_insert ha, erase_insert ha, smul_eq_mul,
      smul_eq_mul, mul_sum, add_comm, mul_comm (∏ j ∈ s, F j)]
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    have hia : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [erase_insert_of_ne hia, prod_insert fun h ↦ ha (mem_of_mem_erase h)]
    ring

/-- The derivative of an exponential generating function shifts its sequence. -/
private theorem derivative_egf (u : ℕ → ℝ) :
    derivative (.mk fun k ↦ u k / k.factorial : ℝ⟦X⟧) = .mk fun k ↦ u (k + 1) / k.factorial := by
  ext k
  rw [coeff_derivative, coeff_mk, coeff_mk, Nat.factorial_succ]
  have := k.factorial_ne_zero
  push_cast
  field_simp

/-- The product of exponential generating functions counts the maps by the sizes of their fibres. -/
private theorem sum_prod_card_fiber {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (u : ι → ℕ → ℝ) :
    ∑ g : Fin n → ι, ∏ j, u j #{x | g x = j} =
      n.factorial * coeff n (∏ j, (.mk fun k ↦ u j k / k.factorial : ℝ⟦X⟧)) := by
  induction n generalizing u with
  | zero => simp [coeff_zero_eq_constantCoeff, map_prod, ← coeff_zero_eq_constantCoeff_apply]
  | succ n ih =>
    have key (F : ℝ⟦X⟧) : ((n + 1).factorial : ℝ) * coeff (n + 1) F =
        n.factorial * coeff n (derivative F) := by
      rw [coeff_derivative, Nat.factorial_succ]
      push_cast
      ring
    rw [key, derivative_prod, map_sum, mul_sum, ← (Fin.consEquiv fun _ ↦ ι).sum_comp,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ ↦ ?_
    have hprod : derivative (.mk fun k ↦ u i k / k.factorial : ℝ⟦X⟧) *
          ∏ j ∈ univ.erase i, (.mk fun k ↦ u j k / k.factorial : ℝ⟦X⟧) =
        ∏ j, (.mk fun k ↦ (if i = j then u j (k + 1) else u j k) / k.factorial : ℝ⟦X⟧) := by
      rw [derivative_egf, ← mul_prod_erase univ _ (mem_univ i)]
      congr 1
      · simp
      · refine prod_congr rfl fun j hj ↦ ?_
        simp [(ne_of_mem_erase hj).symm]
    rw [hprod, ← ih fun j k ↦ if i = j then u j (k + 1) else u j k]
    refine sum_congr rfl fun g _ ↦ prod_congr rfl fun j _ ↦ ?_
    rw [Fin.card_filter_univ_succ]
    by_cases hij : i = j <;> simp [Fin.consEquiv, hij]

/-- Two power series with the same logarithmic derivative and the same value at `0` are equal. -/
private theorem eq_of_derivative_eq_mul {f g a : ℝ⟦X⟧} (hf : derivative f = a * f)
    (hg : derivative g = a * g) (h0 : constantCoeff f = constantCoeff g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain _ | n := n
    · simpa using h0
    · have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      refine mul_right_cancel₀ hn ?_
      rw [← coeff_derivative, ← coeff_derivative, hf, hg, coeff_mul, coeff_mul]
      refine sum_congr rfl fun p hp ↦ ?_
      rw [ih p.2 (by have := mem_antidiagonal.1 hp; lia)]

/-- The coefficients of a power of `∑_{k ≥ 1} a_{k-1} X^k / (k-1)!`: the sum over the maps
with a marked point in each fibre. -/
private theorem coeff_pow_eq_sum (a : ℕ → ℝ) (m n : ℕ) :
    n.factorial * coeff n ((.mk fun k ↦ if k = 0 then 0 else a (k - 1) / (k - 1).factorial :
        ℝ⟦X⟧) ^ m) =
      ∑ g : Fin n → Fin m, ∑ s : Fin m → Fin n with ∀ j, g (s j) = j,
        ∏ j, a (#{x | g x = j} - 1) := by
  have h1 : (.mk fun k ↦ if k = 0 then 0 else a (k - 1) / (k - 1).factorial : ℝ⟦X⟧) =
      .mk fun k ↦ (k * a (k - 1)) / k.factorial := by
    ext k
    obtain _ | k := k
    · simp
    · have := k.factorial_ne_zero
      simp only [coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      field_simp
  have h2 := sum_prod_card_fiber n fun (_ : Fin m) k ↦ (k : ℝ) * a (k - 1)
  rw [prod_const, card_univ, Fintype.card_fin] at h2
  rw [h1, ← h2]
  refine sum_congr rfl fun g _ ↦ ?_
  rw [prod_mul_distrib, sum_const, nsmul_eq_mul, ← Nat.cast_prod, ← Fintype.card_piFinset]
  congr 3
  ext s
  simp [Fintype.mem_piFinset]

/-- The sum over the retractions of a finite set onto `B`, with a factor for each fibre. -/
private noncomputable def retractionSum {V : Type*} [Fintype V] [DecidableEq V] (a : ℕ → ℝ)
    (B : Finset V) : ℝ :=
  ∑ r ∈ SimpleGraph.retractions univ B, ∏ b ∈ B, a (#{x | r x = b} - 1)

/-- The maps with the marked points `s j` in the fibres are the retractions onto the set of the
marked points. -/
private theorem sum_section_eq (a : ℕ → ℝ) {m n : ℕ} {s : Fin m → Fin n}
    (hs : Function.Injective s) :
    ∑ g : Fin n → Fin m with ∀ j, g (s j) = j, ∏ j, a (#{x | g x = j} - 1) =
      retractionSum a (univ.image s) := by
  unfold retractionSum
  refine sum_bij (fun g _ ↦ s ∘ g) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [mem_filter, mem_univ, true_and] at hg
    simp [SimpleGraph.retractions, hg]
  · intro g _ g' _ hgg
    exact hs.comp_left hgg
  · intro r hr
    simp only [SimpleGraph.retractions, mem_filter, mem_univ, true_and, mem_image, forall_const,
      forall_exists_index, forall_apply_eq_imp_iff] at hr
    choose g hg using hr.1
    refine ⟨g, ?_, funext hg⟩
    simp only [mem_filter, mem_univ, true_and]
    exact fun j ↦ hs (by rw [hg, hr.2.1 j])
  · intro g _
    rw [prod_image fun _ _ _ _ h ↦ hs h]
    simp [hs.eq_iff]

/-- A set of `m` points has `m!` numberings. -/
private theorem card_numbering {m n : ℕ} {B : Finset (Fin n)} (hB : #B = m) :
    #{s : Fin m → Fin n | univ.image s = B} = m.factorial := by
  have e : Fin m ≃ B := (B.equivFinOfCardEq hB).symm
  rw [← Fintype.card_fin m, ← Fintype.card_perm, Fintype.card_fin, ← card_univ]
  symm
  refine card_bij (fun σ _ j ↦ (e (σ j) : Fin n)) ?_ ?_ ?_
  · intro σ _
    simp only [mem_filter, mem_univ, true_and]
    ext x
    simp only [mem_image, mem_univ, true_and]
    refine ⟨?_, fun hx ↦ ⟨σ.symm (e.symm ⟨x, hx⟩), by simp⟩⟩
    rintro ⟨j, rfl⟩
    exact (e (σ j)).property
  · intro σ _ τ _ h
    ext1 j
    exact e.injective (Subtype.ext (congrFun h j))
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    have hmem : ∀ j, s j ∈ B := fun j ↦ hs ▸ mem_image_of_mem s (mem_univ j)
    have hinj : Function.Injective s := by
      rw [← Set.injOn_univ, ← coe_univ, ← card_image_iff, hs, hB, card_univ, Fintype.card_fin]
    have hbij : Function.Bijective fun j ↦ e.symm ⟨s j, hmem j⟩ :=
      Finite.injective_iff_bijective.1 fun i j h ↦ hinj (by simpa using h)
    exact ⟨Equiv.ofBijective _ hbij, mem_univ _, by ext1 j; simp⟩

/-- The coefficients of the powers of `∑_{k ≥ 1} a_{k-1} X^k / (k-1)!`, as sums over the
retractions. -/
private theorem coeff_pow_eq_retractionSum (a : ℕ → ℝ) (m n : ℕ) :
    n.factorial * coeff n ((.mk fun k ↦ if k = 0 then 0 else a (k - 1) / (k - 1).factorial :
        ℝ⟦X⟧) ^ m) =
      m.factorial * ∑ B : Finset (Fin n) with #B = m, retractionSum a B := by
  rw [coeff_pow_eq_sum]
  simp_rw [sum_filter]
  rw [sum_comm]
  have h : ∀ s : Fin m → Fin n,
      (∑ g : Fin n → Fin m, if ∀ j, g (s j) = j then ∏ j, a (#{x | g x = j} - 1) else 0) =
        ∑ B : Finset (Fin n), if univ.image s = B then if #B = m then retractionSum a B else 0
          else 0 := by
    intro s
    rw [sum_ite_eq, ite_eq_left (mem_univ _), ← sum_filter]
    by_cases hs : Function.Injective s
    · rw [sum_section_eq a hs, card_image_of_injective _ hs, card_univ, Fintype.card_fin,
        ite_eq_left rfl]
    · rw [ite_eq_right, filter_false_of_mem, sum_empty]
      · exact fun g _ hg ↦ hs (Function.LeftInverse.injective hg)
      · intro hc
        apply hs
        rw [← Set.injOn_univ, ← coe_univ, ← card_image_iff, hc, card_univ, Fintype.card_fin]
  simp_rw [h]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun B _ ↦ ?_
  split_ifs with hB
  · rw [← sum_filter, sum_const, card_numbering hB, nsmul_eq_mul]
  · simp

/-! ### The series of the partition function, the pressure and the density -/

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

/-- The virial series `ρ - ∑_{k ≥ 2} (k - 1) / k! D_k ρ^k` of the pressure in powers of the
density. -/
noncomputable def virialSeries : ℝ⟦X⟧ :=
  .mk fun k ↦ if k = 0 then 0 else if k = 1 then 1 else
    -((k - 1 : ℝ) / k.factorial * h.irreducibleIntegral μ (k - 1))

/-- The series `∑_{n ≥ 0} c_{n+1} z^n / n!`, the density divided by the activity. -/
private noncomputable def clusterSeries : ℝ⟦X⟧ :=
  .mk fun n ↦ h.clusterIntegral μ n / n.factorial

/-- The series `∑_{m ≥ 1} D_{m+1} t^m / m!`. -/
private noncomputable def irreducibleSeries : ℝ⟦X⟧ :=
  .mk fun m ↦ h.irreducibleIntegral μ m / m.factorial

private theorem densitySeries_eq_X_mul :
    h.densitySeries μ = PowerSeries.X * h.clusterSeries μ := by
  ext n
  obtain _ | n := n <;> simp [densitySeries, clusterSeries, coeff_succ_X_mul]

private theorem derivative_pressureSeries :
    derivative (h.pressureSeries μ) = h.clusterSeries μ := by
  ext n
  have := n.factorial_ne_zero
  rw [coeff_derivative]
  simp only [pressureSeries, clusterSeries, coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ite_false, Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  field_simp

private theorem constantCoeff_densitySeries : constantCoeff (h.densitySeries μ) = 0 := by
  rw [densitySeries_eq_X_mul, map_mul, constantCoeff_X, zero_mul]

private theorem hasSubst_densitySeries : HasSubst (h.densitySeries μ) :=
  .of_constantCoeff_zero' (h.constantCoeff_densitySeries μ)

private theorem constantCoeff_subst_densitySeries {f : ℝ⟦X⟧} (hf : constantCoeff f = 0) :
    constantCoeff (f.subst (h.densitySeries μ)) = 0 :=
  constantCoeff_subst_eq_zero (h.constantCoeff_densitySeries μ) f hf

/-- The derivative of the virial series is `1 - t B'' (t)`, with
`B' = ∑_{m ≥ 1} D_{m+1} t^m / m!`. -/
private theorem derivative_virialSeries :
    derivative (h.virialSeries μ) = 1 - PowerSeries.X * derivative (h.irreducibleSeries μ) := by
  ext n
  obtain _ | n := n
  · simp [coeff_derivative, virialSeries]
  · have := n.factorial_ne_zero
    rw [coeff_derivative, map_sub, coeff_succ_X_mul, coeff_derivative]
    simp only [virialSeries, irreducibleSeries, coeff_mk, coeff_one, Nat.factorial_succ,
      Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      Nat.add_eq_right]
    push_cast
    field_simp
    ring

variable [MeasurableAdd₂ X] [MeasurableNeg X] [SigmaFinite μ] [μ.IsAddLeftInvariant]

/-- **Mayer's first theorem**, for a finite volume: `Ξ' = |X| p' Ξ` as formal power series in the
activity, with `|X|` the volume. Together with `Ξ (0) = 1` this says `Ξ = exp (|X| p)`. -/
theorem derivative_partitionSeries [IsFiniteMeasure μ] :
    derivative (h.partitionSeries μ) =
      PowerSeries.C (μ.real Set.univ) * derivative (h.pressureSeries μ) * h.partitionSeries μ := by
  ext n
  have hn := n.factorial_ne_zero
  rw [derivative_pressureSeries, mul_assoc, coeff_C_mul, coeff_mul, coeff_derivative,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [partitionSeries, clusterSeries, coeff_mk]
  rw [configIntegral_succ, Nat.factorial_succ, mul_div_assoc, mul_assoc]
  congr 1
  push_cast
  rw [sum_div, sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
  rw [Nat.cast_choose ℝ hk']
  have := k.factorial_ne_zero
  have := (n - k).factorial_ne_zero
  field_simp

/-- The coefficients of `∑_{m ≥ 1} D_{m+1} ρ^m / m!` are the integrals over the branches. -/
private theorem coeff_subst_densitySeries (hh : Integrable h μ) {n : ℕ} (hn : n ≠ 0) :
    n.factorial * coeff n ((h.irreducibleSeries μ).subst (h.densitySeries μ)) =
      h.branchIntegral μ n := by
  have hsub : (Function.support fun d ↦ coeff d (h.irreducibleSeries μ) •
      coeff n (h.densitySeries μ ^ d)) ⊆ range (n + 1) := by
    intro d hd
    simp only [coe_range, Set.mem_Iio]
    by_contra! hlt
    refine hd ?_
    beta_reduce
    rw [densitySeries_eq_X_mul, mul_pow, coeff_X_pow_mul', ite_eq_right (by lia), smul_zero]
  rw [coeff_subst' (h.hasSubst_densitySeries μ), finsum_eq_sum_of_support_subset _ hsub, mul_sum,
    h.branchIntegral_eq μ hh hn]
  have h1 : ∀ m, n.factorial * (coeff m (h.irreducibleSeries μ) • coeff n (h.densitySeries μ ^ m)) =
      ∑ B : Finset (Fin n) with #B = m,
        h.irreducibleIntegral μ #B * retractionSum (h.clusterIntegral μ) B := by
    intro m
    have hm := m.factorial_ne_zero
    have h2 := coeff_pow_eq_retractionSum (h.clusterIntegral μ) m n
    rw [smul_eq_mul, mul_left_comm, densitySeries, h2, irreducibleSeries, coeff_mk, mul_sum,
      mul_sum]
    refine sum_congr rfl fun B hB ↦ ?_
    rw [(mem_filter.1 hB).2]
    field_simp
  simp_rw [h1, ← mul_sum]
  rw [sum_fiberwise_of_maps_to
    fun B _ ↦ mem_range.2 (Nat.lt_succ_of_le (card_finset_fin_le B)), sum_filter]
  refine sum_congr rfl fun B _ ↦ ?_
  split_ifs with hB
  · rfl
  · rw [not_nonempty_iff_eq_empty.1 hB, card_empty, irreducibleIntegral_zero, zero_mul]

/-- The density divided by the activity is `exp (∑_{m ≥ 1} D_{m+1} ρ^m / m!)`. -/
theorem densitySeries_eq (hh : Integrable h μ) :
    h.densitySeries μ = PowerSeries.X * (PowerSeries.exp ℝ).subst
      ((PowerSeries.mk fun m ↦ h.irreducibleIntegral μ m / m.factorial).subst
        (h.densitySeries μ)) := by
  change _ = PowerSeries.X * (PowerSeries.exp ℝ).subst
    ((h.irreducibleSeries μ).subst (h.densitySeries μ))
  have h0 : constantCoeff ((h.irreducibleSeries μ).subst (h.densitySeries μ)) = 0 :=
    h.constantCoeff_subst_densitySeries μ (by simp [irreducibleSeries])
  conv_lhs => rw [densitySeries_eq_X_mul]
  congr 1
  refine eq_of_derivative_eq_mul
    (a := derivative ((h.irreducibleSeries μ).subst (h.densitySeries μ))) ?_ ?_ ?_
  · ext n
    have hn := n.factorial_ne_zero
    rw [coeff_derivative, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [clusterSeries, coeff_mk]
    rw [h.clusterIntegral_succ μ hh, Nat.factorial_succ, sum_div, sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    rw [Nat.cast_choose ℝ hk', coeff_derivative, ← h.coeff_subst_densitySeries μ hh k.succ_ne_zero,
      Nat.factorial_succ]
    have := k.factorial_ne_zero
    have := (n - k).factorial_ne_zero
    push_cast
    field_simp
  · rw [derivative_subst (.of_constantCoeff_zero' h0), derivative_exp, mul_comm]
  · rw [show constantCoeff ((PowerSeries.exp ℝ).subst
      ((h.irreducibleSeries μ).subst (h.densitySeries μ))) = 1 from
        (constantCoeff_subst_of_constantCoeff_zero h0 _).trans (by simp)]
    simp [clusterSeries]

/-- **Mayer's second theorem**: the virial series of the pressure, evaluated at the series of the
density, is the series of the pressure. -/
theorem pressureSeries_eq (hh : Integrable h μ) :
    h.pressureSeries μ = (h.virialSeries μ).subst (h.densitySeries μ) := by
  have hρ := h.hasSubst_densitySeries μ
  have h0 : constantCoeff ((h.irreducibleSeries μ).subst (h.densitySeries μ)) = 0 :=
    h.constantCoeff_subst_densitySeries μ (by simp [irreducibleSeries])
  have hE := h.densitySeries_eq μ hh
  change _ = PowerSeries.X * (PowerSeries.exp ℝ).subst
    ((h.irreducibleSeries μ).subst (h.densitySeries μ)) at hE
  refine derivative.ext ?_ ?_
  · refine mul_left_cancel₀ (X_ne_zero (R := ℝ)) ?_
    have hD := congrArg derivative hE
    rw [Derivation.leibniz, derivative_X, derivative_subst (.of_constantCoeff_zero' h0),
      derivative_exp, derivative_subst hρ, smul_eq_mul, smul_eq_mul, mul_one] at hD
    rw [derivative_pressureSeries, ← densitySeries_eq_X_mul, derivative_subst hρ,
      derivative_virialSeries, subst_sub hρ, subst_mul hρ, subst_X hρ,
      show (1 : ℝ⟦X⟧).subst (h.densitySeries μ) = 1 by
        rw [← coe_substAlgHom hρ, map_one]]
    linear_combination (-PowerSeries.X) * hD + (1 + PowerSeries.X *
      ((derivative (h.irreducibleSeries μ)).subst (h.densitySeries μ) *
        derivative (h.densitySeries μ))) * hE
  · rw [h.constantCoeff_subst_densitySeries μ (by simp [virialSeries])]
    simp [pressureSeries]

end RepulsiveInteraction
