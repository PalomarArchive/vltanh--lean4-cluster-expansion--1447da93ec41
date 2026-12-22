module

public import ClusterExpansion.Graph.Block
public import ClusterExpansion.Graph.Component
public import ClusterExpansion.Integral.Basic
public import ClusterExpansion.Integral.Bound
public import ClusterExpansion.Integral.Measure
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Recursions for the cluster integrals

The identities between sums over graphs, integrated over the positions of the particles. The
integral of the sum over the connected graphs on a set of particles, one of them fixed, does not
depend on the position of that one, because the interaction and the measure are invariant under
translations. So the integrals of products over graphs that share one particle are products of
integrals. -/

@[expose] public section

open Finset MeasureTheory

namespace SimpleGraph

private theorem mem_retractions {V : Type*} [Fintype V] [DecidableEq V] {S B : Finset V}
    {r : V → V} :
    r ∈ retractions S B ↔ (∀ x ∈ S, r x ∈ B) ∧ (∀ b ∈ B, r b = b) ∧ ∀ x ∉ S, r x = x := by
  simp [retractions]

/-- A sum over the nonempty subsets `B` of the image of `W` and the retractions onto `B`, renamed to
a sum over the nonempty subsets of `W`. -/
private theorem sum_retractions_map {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (φ : W ↪ V) (I c : ℕ → ℝ) :
    ∑ B ∈ (univ.map φ).powerset with B.Nonempty, ∑ r ∈ retractions (univ.map φ) B,
        I #B * ∏ b ∈ B, c #{x ∈ univ.map φ | r x = b} =
      ∑ B : Finset W with B.Nonempty, ∑ r ∈ retractions univ B,
        I #B * ∏ b ∈ B, c #{x | r x = b} := by
  symm
  refine sum_bij (fun B _ ↦ B.map φ) ?_ ?_ ?_ ?_
  · intro B hB
    simpa [map_subset_map] using hB
  · intro B _ B' _ hBB'
    exact Finset.map_injective φ hBB'
  · intro B hB
    simp only [mem_filter, mem_powerset] at hB
    obtain ⟨B', -, rfl⟩ := subset_map_iff.1 hB.1
    exact ⟨B', by simpa using hB.2, rfl⟩
  · intro B _
    have hex : ∀ (r : W → W) (w : W), Function.extend φ (φ ∘ r) id (φ w) = φ (r w) := fun r w ↦
      φ.injective.extend_apply _ _ _
    refine sum_bij (fun r _ ↦ Function.extend φ (φ ∘ r) id) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [mem_retractions, mem_univ, not_true_eq_false, IsEmpty.forall_iff,
        implies_true, and_true, true_imp_iff] at hr
      simp only [mem_retractions, mem_univ, true_and, mem_map, forall_exists_index,
        forall_apply_eq_imp_iff, hex, EmbeddingLike.apply_eq_iff_eq, exists_eq_right, and_imp,
        forall_apply_eq_imp_iff₂]
      refine ⟨hr.1, hr.2, fun x hx ↦ ?_⟩
      rw [Function.extend_apply' _ _ _ hx, id]
    · intro r _ r' _ hrr'
      ext w
      have := congrFun hrr' (φ w)
      rw [hex, hex] at this
      exact φ.injective this
    · intro r hr
      simp only [mem_retractions, mem_univ, true_and, mem_map, forall_exists_index,
        forall_apply_eq_imp_iff, and_imp, forall_apply_eq_imp_iff₂] at hr
      obtain ⟨h1, h2, h3⟩ := hr
      choose r' hr' hr'' using h1
      refine ⟨r', ?_, ?_⟩
      · simp only [mem_retractions, mem_univ, not_true_eq_false, IsEmpty.forall_iff,
          implies_true, and_true, true_imp_iff]
        exact ⟨hr', fun b hb ↦ φ.injective (by rw [hr'', h2 b hb])⟩
      · ext x
        by_cases hx : ∃ w, φ w = x
        · obtain ⟨w, rfl⟩ := hx
          rw [hex, hr'']
        · rw [Function.extend_apply' _ _ _ hx, id, h3 x hx]
    · intro r _
      rw [card_map, prod_map]
      congr 1
      refine prod_congr rfl fun b _ ↦ ?_
      rw [filter_map, card_map]
      congr 2
      ext w
      simp [hex]

end SimpleGraph

namespace RepulsiveInteraction

open ClusterExpansion SimpleGraph

variable {X : Type*} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X]
  (h : RepulsiveInteraction X) (μ : Measure X) [SigmaFinite μ] [μ.IsAddLeftInvariant]

/-! ### The integrals over the positions of some of the points -/

omit [MeasurableAdd₂ X] [MeasurableNeg X] [μ.IsAddLeftInvariant] in
private theorem integral_posMeasure_map {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (φ : W ↪ V) {F : (V → X) → ℝ} (hF : Measurable F) :
    ∫ x, F x ∂posMeasure μ (univ.map φ) =
      ∫ y : W → X, F (Function.extend φ y 0) ∂Measure.pi fun _ ↦ μ := by
  have hφ := measurePreserving_extend μ φ
  rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable hF.aestronglyMeasurable]

/-- An enumeration of a finite set of points. -/
private theorem exists_map_eq {V : Type*} (S : Finset V) :
    ∃ φ : Fin #S ↪ V, univ.map φ = S := by
  refine ⟨S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ S)), ?_⟩
  ext i
  simp only [mem_map, mem_univ, true_and, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Function.Embedding.subtype_apply]
  exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (S.equivFin.symm k).property, fun hi ↦ ⟨S.equivFin ⟨i, hi⟩, by simp⟩⟩

omit [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X] in
/-- An enumeration of a root and a finite set of other points. -/
private theorem exists_map_eq_insert {V : Type*} [DecidableEq V] {S : Finset V} {o : V}
    (ho : o ∉ S) : ∃ (φ : Fin #S ↪ V) (ψ : Fin (#S + 1) ↪ V), univ.map φ = S ∧
      univ.map ψ = insert o S ∧ ∀ y : Fin #S → X, Function.extend φ y 0 ∘ ψ = Fin.cons 0 y := by
  obtain ⟨φ, hφ⟩ := exists_map_eq S
  have hφo : ∀ k, φ k ≠ o := fun k h' ↦ ho (by rw [← hφ, ← h']; simp)
  refine ⟨φ, ⟨Fin.cons o φ, Fin.cons_injective_iff.2 ⟨by simpa using hφo, φ.injective⟩⟩, hφ, ?_,
    fun y ↦ ?_⟩
  · conv_rhs => rw [← hφ]
    ext i
    simp [Fin.exists_fin_succ, eq_comm]
  · ext k
    refine Fin.cases ?_ (fun k ↦ ?_) k
    · simp [Function.extend_apply' _ _ _ (fun h' : ∃ k, φ k = o ↦ hφo _ h'.choose_spec)]
    · simp [φ.injective.extend_apply]

variable {V : Type*} [Fintype V] [DecidableEq V] {S T : Finset V} {o : V}

omit [μ.IsAddLeftInvariant] in
/-- The integral of the sum over the connected graphs on a root and the points of `S`, over the
positions of the points of `S`. -/
theorem integral_connSum_insert (ho : o ∉ S) :
    ∫ x : V → X, connSum (h.edge x) (insert o S) ∂posMeasure μ S = h.clusterIntegral μ #S := by
  obtain ⟨φ, ψ, hφ, hψ, hc⟩ := exists_map_eq_insert (X := X) ho
  have h1 := integral_posMeasure_map μ φ
    (measurable_connSum (h.measurable_edge (V := V)) (insert o S))
  rw [hφ] at h1
  rw [h1, clusterIntegral, ← hψ]
  simp only [connSum_map, h.edge_map, hc]

omit [μ.IsAddLeftInvariant] in
/-- The integral of the sum over the two-connected graphs on a root and the points of `S`, over the
positions of the points of `S`. -/
theorem integral_twoConnSum_insert (ho : o ∉ S) :
    ∫ x : V → X, twoConnSum (h.edge x) (insert o S) ∂posMeasure μ S =
      h.irreducibleIntegral μ #S := by
  obtain ⟨φ, ψ, hφ, hψ, hc⟩ := exists_map_eq_insert (X := X) ho
  have h1 := integral_posMeasure_map μ φ
    (measurable_twoConnSum (h.measurable_edge (V := V)) (insert o S))
  rw [hφ] at h1
  rw [h1, irreducibleIntegral, ← hψ]
  simp only [twoConnSum_map, h.edge_map, hc]

omit [μ.IsAddLeftInvariant] in
/-- The integral of the product over the pairs of points of `S`, over the positions of the points of
`S`. -/
theorem integral_pairProd (S : Finset V) :
    ∫ x : V → X, pairProd (h.edge x) S ∂posMeasure μ S = h.configIntegral μ #S := by
  obtain ⟨φ, hφ⟩ := exists_map_eq S
  have h1 := integral_posMeasure_map μ φ (measurable_pairProd (h.measurable_edge (V := V)) S)
  rw [hφ] at h1
  have h2 : ∀ y : Fin #S → X,
      pairProd (h.edge (Function.extend φ y 0)) S = pairProd (h.edge y) univ := fun y ↦
    (congrArg (pairProd _) hφ.symm).trans <| by
      simp only [pairProd_map, h.edge_map, Function.extend_comp φ.injective]
  simp only [h1, h2, configIntegral]

/-- The integral of the sum over the connected graphs on `T`, over the positions of all the points
of `T`. -/
theorem integral_connSum {i : V} (hi : i ∈ T) :
    ∫ x : V → X, connSum (h.edge x) T ∂posMeasure μ T =
      μ.real Set.univ * h.clusterIntegral μ (#T - 1) := by
  have h1 := integral_eval_mul μ (u := fun _ ↦ 1) hi measurable_const
    (measurable_connSum h.measurable_edge T) (h.dependsOn_connSum T)
    (fun a x ↦ by rw [h.edge_const_add])
  have h2 := h.integral_connSum_insert μ (notMem_erase i T)
  rw [insert_erase hi, card_erase_of_mem hi] at h2
  simpa [h2] using h1

omit [MeasurableAdd₂ X] [MeasurableNeg X] [SigmaFinite μ] [μ.IsAddLeftInvariant] in
@[simp] theorem clusterIntegral_zero : h.clusterIntegral μ 0 = 1 := by
  have h1 : (univ : Finset (Fin (0 + 1))) = {0} := rfl
  simp only [clusterIntegral, h1, connSum_singleton]
  rw [Measure.pi_of_empty (fun _ : Fin 0 ↦ μ), integral_dirac]

omit [MeasurableAdd₂ X] [MeasurableNeg X] [SigmaFinite μ] [μ.IsAddLeftInvariant] in
@[simp] theorem irreducibleIntegral_zero : h.irreducibleIntegral μ 0 = 0 := by
  have h1 : ∀ f : Sym2 (Fin (0 + 1)) → ℝ, twoConnSum f univ = 0 := fun f ↦ by
    classical
    refine sum_eq_zero fun G hG ↦ ?_
    have := (mem_filter.1 hG).2.1
    simp at this
  simp only [irreducibleIntegral, h1, integral_zero]

omit [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X] [Fintype V] in
/-- The points other than `o`, with `o` at the origin. -/
private theorem extend_subtype_val (o : V) (y : {i // i ≠ o} → X) :
    Function.extend (Function.Embedding.subtype (· ≠ o)) y 0 =
      fun i ↦ if hi : i = o then 0 else y ⟨i, hi⟩ := by
  ext i
  by_cases hi : i = o
  · rw [Function.extend_apply' _ _ _ (by simp [hi])]
    simp [hi]
  · have := (Function.Embedding.subtype (· ≠ o)).injective.extend_apply y 0 ⟨i, hi⟩
    simpa [hi] using this

private theorem map_subtype_ne (o : V) :
    (univ : Finset {i // i ≠ o}).map (Function.Embedding.subtype (· ≠ o)) = univ.erase o := by
  ext i; simp

omit [MeasurableNeg X] in
/-- For a function that is invariant under translations, the point `o` can be placed at the origin.
-/
private theorem integral_root_eq (o : V) (a : X) {F : (V → X) → ℝ} (hF : Measurable F)
    (hFt : ∀ (a : X) (x : V → X), F (fun i ↦ a + x i) = F x) :
    ∫ y : {i // i ≠ o} → X, F (fun i ↦ if hi : i = o then a else y ⟨i, hi⟩)
        ∂Measure.pi (fun _ ↦ μ) = ∫ x, F x ∂posMeasure μ (univ.erase o) := by
  rw [← map_subtype_ne, integral_posMeasure_map μ _ hF]
  simp only [extend_subtype_val]
  refine (integral_add_left_eq_self _ fun _ ↦ a).symm.trans
    (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  refine Eq.trans ?_ (hFt a _)
  dsimp only
  congr 1
  ext i
  by_cases hi : i = o <;> simp [hi]

/-- The integral of the sum over the connected graphs on a finite set `S` of particles, one of which
is at the point `a`, depends only on the number of the others. -/
theorem integral_connSum_eq {V : Type*} [Fintype V] [DecidableEq V] (o : V) (a : X) :
    ∫ y : {i // i ≠ o} → X,
        SimpleGraph.connSum (h.edge fun i ↦ if hi : i = o then a else y ⟨i, hi⟩) univ
          ∂Measure.pi (fun _ ↦ μ) = h.clusterIntegral μ (Fintype.card V - 1) := by
  refine (integral_root_eq μ o a (measurable_connSum h.measurable_edge univ)
    fun a x ↦ by rw [h.edge_const_add]).trans ?_
  rw [← card_univ, ← card_erase_of_mem (mem_univ o),
    ← h.integral_connSum_insert μ (notMem_erase o univ), insert_erase (mem_univ o)]

/-- The same for the sum over the two-connected graphs. -/
theorem integral_twoConnSum_eq {V : Type*} [Fintype V] [DecidableEq V] (o : V) (a : X) :
    ∫ y : {i // i ≠ o} → X,
        SimpleGraph.twoConnSum (h.edge fun i ↦ if hi : i = o then a else y ⟨i, hi⟩) univ
          ∂Measure.pi (fun _ ↦ μ) = h.irreducibleIntegral μ (Fintype.card V - 1) := by
  refine (integral_root_eq μ o a (measurable_twoConnSum h.measurable_edge univ)
    fun a x ↦ by rw [h.edge_const_add]).trans ?_
  rw [← card_univ, ← card_erase_of_mem (mem_univ o),
    ← h.integral_twoConnSum_insert μ (notMem_erase o univ), insert_erase (mem_univ o)]

omit [MeasurableAdd₂ X] [MeasurableNeg X] [μ.IsAddLeftInvariant] in
/-- The map that places the origin before the positions of `n` points. -/
private theorem measurePreserving_cons (n : ℕ) :
    MeasurePreserving (fun y : Fin n → X ↦ (Fin.cons 0 y : Fin (n + 1) → X))
      (Measure.pi fun _ ↦ μ) (posMeasure μ (univ.erase 0)) := by
  have h1 := measurePreserving_extend μ (Fin.succEmb n)
  have h2 : univ.map (Fin.succEmb n) = univ.erase 0 := by
    ext i
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp
  rw [h2] at h1
  convert h1 using 1
  ext y i
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · rw [Function.extend_apply' _ _ _ (by simp)]
    rfl
  · exact ((Fin.succ_injective n).extend_apply y 0 i).symm

/-- **The bound for the cluster integrals.** The integral of the absolute value of the sum over the
connected graphs on `n + 1` particles is at most `(n + 1)^{n - 1} Cⁿ`, with `C` the integral of
`|h|`: the number of the trees on `n + 1` points times `Cⁿ`. -/
theorem integral_abs_connSum_le (hh : Integrable h μ) (n : ℕ) :
    Integrable (fun y : Fin n → X ↦
        SimpleGraph.connSum (h.edge (Fin.cons 0 y : Fin (n + 1) → X)) univ)
        (Measure.pi fun _ ↦ μ) ∧
      ∫ y : Fin n → X, |SimpleGraph.connSum (h.edge (Fin.cons 0 y : Fin (n + 1) → X)) univ|
        ∂Measure.pi (fun _ ↦ μ) ≤ ((n : ℝ) + 1) ^ (n - 1) * h.strength μ ^ n := by
  have hc := measurePreserving_cons μ n
  have hm : Measurable fun x : Fin (n + 1) → X ↦ connSum (h.edge x) univ :=
    measurable_connSum h.measurable_edge univ
  have h1 := h.integrable_connSum μ hh (notMem_erase (0 : Fin (n + 1)) univ)
  have h2 := h.integral_abs_connSum_insert_le μ hh (notMem_erase (0 : Fin (n + 1)) univ)
  rw [insert_erase (mem_univ _)] at h1 h2
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel,
    ← hc.map_eq, integral_map hc.measurable.aemeasurable hm.abs.aestronglyMeasurable] at h2
  exact ⟨(hc.integrable_comp hm.aestronglyMeasurable).2 h1, h2⟩

theorem abs_clusterIntegral_le (hh : Integrable h μ) (n : ℕ) :
    |h.clusterIntegral μ n| ≤ ((n : ℝ) + 1) ^ (n - 1) * h.strength μ ^ n :=
  (abs_integral_le_integral_abs).trans (h.integral_abs_connSum_le μ hh n).2

/-- The recursion for the configuration integrals: the particle `0` is in a cluster of `k + 1`
particles, and the others are free. -/
theorem configIntegral_succ [IsFiniteMeasure μ] (n : ℕ) :
    h.configIntegral μ (n + 1) = μ.real Set.univ * ∑ k ∈ range (n + 1),
      (n.choose k : ℝ) * h.clusterIntegral μ k * h.configIntegral μ (n - k) := by
  have hh : Integrable h μ :=
    .of_bound h.measurable.aestronglyMeasurable 1 (ae_of_all _ h.abs_le_one)
  have hc : #(univ : Finset (Fin (n + 1))) = n + 1 := by simp
  have hfin : ∀ S : Finset (Fin (n + 1)), IsFiniteMeasure (posMeasure μ S) := fun S ↦ by
    have : ∀ i, IsFiniteMeasure (if i ∈ S then μ else Measure.dirac 0) := fun i ↦ by
      split_ifs <;> infer_instance
    unfold posMeasure
    infer_instance
  have hmem : ∀ T ∈ (univ : Finset (Fin (n + 1))).powerset.filter (0 ∈ ·), 0 ∈ T := fun T hT ↦
    (mem_filter.1 hT).2
  have hm1 : ∀ T : Finset (Fin (n + 1)), Measurable fun x : Fin (n + 1) → X ↦
    connSum (h.edge x) T := measurable_connSum h.measurable_edge
  have hm2 : ∀ T : Finset (Fin (n + 1)), Measurable fun x : Fin (n + 1) → X ↦
    pairProd (h.edge x) T := measurable_pairProd h.measurable_edge
  have hd1 : ∀ T : Finset (Fin (n + 1)), DependsOn (fun x : Fin (n + 1) → X ↦
      connSum (h.edge x) T) (↑(univ \ T))ᶜ := fun T ↦
    (h.dependsOn_connSum T).mono fun i hi ↦ by simpa using hi
  have hd2 : ∀ T : Finset (Fin (n + 1)), DependsOn (fun x : Fin (n + 1) → X ↦
      pairProd (h.edge x) (univ \ T)) (↑T)ᶜ := fun T ↦
    (h.dependsOn_pairProd _).mono fun i hi ↦ by simpa using hi
  have hi1 : ∀ T : Finset (Fin (n + 1)), 0 ∈ T →
      Integrable (fun x : Fin (n + 1) → X ↦ connSum (h.edge x) T) (posMeasure μ T) := fun T hT ↦ by
    have h1 := h.integrable_connSum μ hh (notMem_erase 0 T)
    rw [insert_erase hT] at h1
    simpa using integrable_eval_mul μ (u := fun _ ↦ 1) hT measurable_const (hm1 T)
      (h.dependsOn_connSum T) (fun a x ↦ by rw [h.edge_const_add]) (integrable_const _) h1
  have hi2 : ∀ S : Finset (Fin (n + 1)),
      Integrable (fun x : Fin (n + 1) → X ↦ pairProd (h.edge x) S) (posMeasure μ S) := fun S ↦ by
    refine .of_bound (hm2 S).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, pairProd, abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun e _ ↦ ?_
    induction e using Sym2.ind with
    | h i j =>
      rw [edge_mk, abs_le]
      constructor <;> linarith [h.neg_one_le (x i - x j), h.nonpos (x i - x j)]
  have h0 := h.integral_pairProd μ (univ : Finset (Fin (n + 1)))
  rw [hc] at h0
  rw [← h0]
  simp only [pairProd_eq_sum_connSum_mul _ (mem_univ (0 : Fin (n + 1)))]
  have hT : ∀ T : Finset (Fin (n + 1)), T ∪ univ \ T = univ := fun T ↦
    union_sdiff_of_subset (subset_univ T)
  rw [integral_finsetSum _ fun T h0 ↦ by
    simpa only [hT] using integrable_mul_of_disjoint μ (hm1 T) (hm2 _) disjoint_sdiff (hd1 T)
      (hd2 T) (hi1 T (hmem T h0)) (hi2 _)]
  let F : ℕ → ℝ := fun k ↦
    μ.real Set.univ * h.clusterIntegral μ (k - 1) * h.configIntegral μ (n + 1 - k)
  have h3 : ∀ T ∈ (univ : Finset (Fin (n + 1))).powerset.filter (0 ∈ ·),
      ∫ x : Fin (n + 1) → X, connSum (h.edge x) T * pairProd (h.edge x) (univ \ T)
        ∂posMeasure μ univ = F #T := fun T h0 ↦ by
    have := integral_mul_of_disjoint μ (hm1 T) (hm2 _) disjoint_sdiff (hd1 T) (hd2 T)
    rw [hT] at this
    rw [this, h.integral_connSum μ (hmem T h0), h.integral_pairProd,
      card_sdiff_of_subset (subset_univ T), hc]
  rw [sum_congr rfl h3, sum_powerset_filter_mem_card (mem_univ _) hc F, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [F, nsmul_eq_mul, Nat.add_sub_cancel, Nat.add_sub_add_right]
  ring

/-- The integral of the sum over the connected graphs on the origin and `n` other particles that
remain connected when the origin is removed. -/
noncomputable def branchIntegral (n : ℕ) : ℝ :=
  ∫ y : Fin n → X, SimpleGraph.connSum (h.edge y) univ * (∏ i, (1 + h (y i)) - 1)
    ∂Measure.pi fun _ ↦ μ

omit [μ.IsAddLeftInvariant] in
/-- The integral of the weight of a branch at the root `o`, over the positions of its points. -/
theorem integral_branch (ho : o ∉ T) :
    ∫ x, h.branch o T x ∂posMeasure μ T = h.branchIntegral μ #T := by
  obtain ⟨φ, hφ⟩ := exists_map_eq T
  have h1 := integral_posMeasure_map μ φ (h.measurable_branch o T)
  rw [hφ] at h1
  have h2 : ∀ y : Fin #T → X, Function.extend φ y 0 o = 0 := fun y ↦
    Function.extend_apply' _ _ _ fun ⟨k, hk⟩ ↦ ho (by rw [← hφ, ← hk]; simp)
  have h3 : ∀ y : Fin #T → X, h.branch o T (Function.extend φ y 0) =
      connSum (h.edge y) univ * (∏ i, (1 + h (y i)) - 1) := fun y ↦ by
    simp only [branch, h.edge_root (h2 _)]
    congr 1
    · refine (congrArg (connSum _) hφ.symm).trans ?_
      simp only [connSum_map, h.edge_map, Function.extend_comp φ.injective]
    · congr 1
      refine (congrArg (fun U ↦ ∏ i ∈ U, (1 + h (Function.extend φ y 0 i))) hφ.symm).trans ?_
      simp only [prod_map, φ.injective.extend_apply]
  simp only [h1, h3, branchIntegral]

/-- The recursion for the cluster integrals: the branch at the origin that has the particle `1` has
`k + 1` particles, and the other particles form a cluster with the origin. -/
theorem clusterIntegral_succ (hh : Integrable h μ) (n : ℕ) :
    h.clusterIntegral μ (n + 1) = ∑ k ∈ range (n + 1),
      (n.choose k : ℝ) * h.branchIntegral μ (k + 1) * h.clusterIntegral μ (n - k) := by
  let o : Fin (n + 2) := 0
  let S : Finset (Fin (n + 2)) := univ.erase o
  have ho : o ∉ S := notMem_erase _ _
  have hS : #S = n + 1 := by simp [S]
  have hj : (1 : Fin (n + 2)) ∈ S := by simp [S, o]
  have hoT : ∀ T ⊆ S, o ∉ T := fun T hT h' ↦ ho (hT h')
  have hmem : ∀ T ∈ S.powerset.filter (1 ∈ ·), T ⊆ S := fun T hT ↦
    mem_powerset.1 (mem_filter.1 hT).1
  have hm : ∀ U : Finset (Fin (n + 2)), Measurable fun x : Fin (n + 2) → X ↦
    connSum (h.edge x) U := measurable_connSum h.measurable_edge
  have h0 := h.integral_connSum_insert μ ho
  rw [hS] at h0
  rw [← h0]
  simp only [connSum_insert _ ho hj]
  rw [integral_finsetSum _ fun T hT ↦ by
    simpa only [union_sdiff_of_subset (hmem T hT), branch] using
      integrable_mul_of_disjoint μ (h.measurable_branch o T) (hm _) disjoint_sdiff
        (h.dependsOn_branch_compl ho T) (h.dependsOn_connSum_insert_compl ho (hmem T hT))
        (h.integrable_branch μ hh (hoT T (hmem T hT)))
        (h.integrable_connSum μ hh (hoT _ sdiff_subset))]
  let F : ℕ → ℝ := fun k ↦ h.branchIntegral μ k * h.clusterIntegral μ (n + 1 - k)
  have h3 : ∀ T ∈ S.powerset.filter (1 ∈ ·), ∫ x : Fin (n + 2) → X, connSum (h.edge x) T *
      (∏ i ∈ T, (1 + h.edge x s(o, i)) - 1) * connSum (h.edge x) (insert o (S \ T))
        ∂posMeasure μ S = F #T := fun T hT ↦ by
    have := integral_mul_of_disjoint μ (h.measurable_branch o T) (hm _) disjoint_sdiff
      (h.dependsOn_branch_compl ho T) (h.dependsOn_connSum_insert_compl ho (hmem T hT))
    rw [union_sdiff_of_subset (hmem T hT), h.integral_branch μ (hoT T (hmem T hT)),
      h.integral_connSum_insert μ (hoT _ sdiff_subset), card_sdiff_of_subset (hmem T hT),
      hS] at this
    exact this
  rw [sum_congr rfl h3, sum_powerset_filter_mem_card hj hS F]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [F, nsmul_eq_mul, Nat.add_sub_add_right]
  ring

/-- A branch at the origin is a two-connected graph on the origin and a set `B` of other particles,
with a cluster at each particle of `B`. -/
theorem branchIntegral_eq (hh : Integrable h μ) {n : ℕ} (hn : n ≠ 0) :
    h.branchIntegral μ n = ∑ B : Finset (Fin n) with B.Nonempty,
      ∑ r ∈ SimpleGraph.retractions univ B, h.irreducibleIntegral μ #B *
        ∏ b ∈ B, h.clusterIntegral μ (#{x | r x = b} - 1) := by
  let o : Fin (n + 1) := 0
  let T : Finset (Fin (n + 1)) := univ.map (Fin.succEmb n)
  have ho : o ∉ T := by simp [T, o]
  have hTn : #T = n := by simp [T]
  have hTne : T.Nonempty := card_pos.1 (by omega)
  rw [← sum_retractions_map (Fin.succEmb n) (h.irreducibleIntegral μ)
    fun k ↦ h.clusterIntegral μ (k - 1)]
  change _ = ∑ B ∈ T.powerset with B.Nonempty, ∑ r ∈ retractions T B,
    h.irreducibleIntegral μ #B * ∏ b ∈ B, h.clusterIntegral μ (#{x ∈ T | r x = b} - 1)
  conv_lhs => rw [← hTn, ← h.integral_branch μ ho]
  simp only [branch, connSum_mul_prod_sub_one _ ho]
  -- each term: a two-connected graph on the root and `B`, and a cluster at each point of `B`
  have key : ∀ B ∈ T.powerset.filter (·.Nonempty), ∀ r ∈ retractions T B,
      Integrable (fun x : Fin (n + 1) → X ↦ twoConnSum (h.edge x) (insert o B) *
          ∏ b ∈ B, connSum (h.edge x) {i ∈ T | r i = b}) (posMeasure μ T) ∧
        ∫ x : Fin (n + 1) → X, twoConnSum (h.edge x) (insert o B) *
          ∏ b ∈ B, connSum (h.edge x) {i ∈ T | r i = b} ∂posMeasure μ T =
        h.irreducibleIntegral μ #B * ∏ b ∈ B, h.clusterIntegral μ (#{x ∈ T | r x = b} - 1) := by
    intro B hB r hr
    have hBT : B ⊆ T := mem_powerset.1 (mem_filter.1 hB).1
    have hoB : o ∉ B := fun h' ↦ ho (hBT h')
    obtain ⟨hr1, hr2, hr3⟩ := mem_retractions.1 hr
    have hm1 := measurable_twoConnSum (h.measurable_edge (V := Fin (n + 1))) (insert o B)
    have hm2 : ∀ b, Measurable fun x : Fin (n + 1) → X ↦ connSum (h.edge x) {i ∈ T | r i = b} :=
      fun b ↦ measurable_connSum h.measurable_edge _
    have hd1 : DependsOn (fun x : Fin (n + 1) → X ↦ twoConnSum (h.edge x) (insert o B))
        (↑(T \ B))ᶜ := (h.dependsOn_twoConnSum _).mono fun i hi hi' ↦ by
      rcases mem_insert.1 hi with rfl | hi
      · exact ho (mem_sdiff.1 hi').1
      · exact (mem_sdiff.1 hi').2 hi
    have hd2 : ∀ b ∈ B, DependsOn (fun x : Fin (n + 1) → X ↦ connSum (h.edge x) {i ∈ T | r i = b})
      ↑({i ∈ T | r i = b}) := fun b _ ↦ h.dependsOn_connSum _
    have ht : ∀ b ∈ B, ∀ (a : X) (x : Fin (n + 1) → X),
        connSum (h.edge fun i ↦ a + x i) {i ∈ T | r i = b} =
          connSum (h.edge x) {i ∈ T | r i = b} := fun b _ a x ↦ by rw [h.edge_const_add]
    have hb : ∀ b ∈ B, b ∈ ({i ∈ T | r i = b} : Finset (Fin (n + 1))) := fun b hb ↦
      mem_filter.2 ⟨hBT hb, hr2 b hb⟩
    refine ⟨integrable_mul_prod_rooted μ hBT hr1 hr2 hr3 hm1 hm2 hd1 hd2 ht
      (h.integrable_twoConnSum μ hh hoB) fun b hbB ↦ ?_, ?_⟩
    · have := h.integrable_connSum μ hh (notMem_erase b {i ∈ T | r i = b})
      rwa [insert_erase (hb b hbB)] at this
    · rw [integral_mul_prod_rooted μ hBT hr1 hr2 hr3 hm1 hm2 hd1 hd2 ht,
        h.integral_twoConnSum_insert μ hoB]
      congr 1
      refine prod_congr rfl fun b hbB ↦ ?_
      have := h.integral_connSum_insert μ (notMem_erase b {i ∈ T | r i = b})
      rwa [insert_erase (hb b hbB), card_erase_of_mem (hb b hbB)] at this
  rw [integral_finsetSum _ fun B hB ↦ integrable_finsetSum _ fun r hr ↦ (key B hB r hr).1]
  refine sum_congr rfl fun B hB ↦ ?_
  rw [integral_finsetSum _ fun r hr ↦ (key B hB r hr).1]
  exact sum_congr rfl fun r hr ↦ (key B hB r hr).2

end RepulsiveInteraction
