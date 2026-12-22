module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrals over the positions of some of the points

Let `V` be a finite set of points and let `X` be a commutative group with an invariant measure `μ`.
For a set `S` of points, `posMeasure μ S` is the measure on the maps `V → X` for which the points of
`S` are independent, each with the measure `μ`, and the other points are at the origin.

## Main results

* `ClusterExpansion.measurePreserving_extend`: the measure `posMeasure μ S` as the image of the
  product measure on the maps from a type that enumerates `S`.
* `ClusterExpansion.integral_mul_of_disjoint`: the integral of a product of a function of the
  positions of `T` and a function of the positions of `U` is the product of the integrals.
* `ClusterExpansion.measurePreserving_shear`: the measure is invariant when each point is translated
  by the position of another point that stays fixed.
* `ClusterExpansion.integral_mul_prod_rooted`: the integral of a product of functions of clusters of
  points, each cluster attached at one point, is the product of the integrals.
-/

@[expose] public section

open Finset MeasureTheory

namespace ClusterExpansion

variable {V X : Type*} [Fintype V] [DecidableEq V] [AddCommGroup X] [MeasurableSpace X]

/-- The measure on the maps `V → X` for which the points of `S` are independent, each with the
measure `μ`, and the other points are at the origin. -/
noncomputable def posMeasure (μ : Measure X) (S : Finset V) : Measure (V → X) :=
  Measure.pi fun i ↦ if i ∈ S then μ else Measure.dirac 0

variable (μ : Measure X) [SigmaFinite μ]

private instance sigmaFinite_ite (S : Finset V) (i : V) :
    SigmaFinite (if i ∈ S then μ else Measure.dirac 0) := by
  split_ifs <;> infer_instance

instance (S : Finset V) : SigmaFinite (posMeasure μ S) := by
  unfold posMeasure; infer_instance

omit [SigmaFinite μ] in
/-- When all the points move, the measure is the product measure. -/
theorem posMeasure_univ : posMeasure μ (univ : Finset V) = Measure.pi fun _ ↦ μ := by
  simp [posMeasure]

/-- The measure `posMeasure μ S`, for `S` the image of `W`, is the image of the product measure on
the maps `W → X`. -/
theorem measurePreserving_extend {W : Type*} [Fintype W] (φ : W ↪ V) :
    MeasurePreserving (fun y : W → X ↦ Function.extend φ y 0) (Measure.pi fun _ ↦ μ)
      (posMeasure μ (univ.map φ)) := by
  have hm : Measurable fun y : W → X ↦ Function.extend φ y 0 := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    by_cases hi : ∃ w, φ w = i
    · obtain ⟨w, rfl⟩ := hi
      simpa only [φ.injective.extend_apply] using measurable_pi_apply w
    · simp only [Function.extend_apply' _ _ _ hi]
      exact measurable_const
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  by_cases h0 : ∀ i ∉ univ.map φ, (0 : X) ∈ s i
  · have : (fun y : W → X ↦ Function.extend φ y 0) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun w ↦ s (φ w) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff]
      refine ⟨fun h w ↦ by simpa only [φ.injective.extend_apply] using h (φ w), fun h i ↦ ?_⟩
      by_cases hi : ∃ w, φ w = i
      · obtain ⟨w, rfl⟩ := hi
        simpa only [φ.injective.extend_apply] using h w
      · rw [Function.extend_apply' _ _ _ hi]
        exact h0 i (by simpa using hi)
    rw [this, Measure.pi_pi, ← prod_subset (subset_univ (univ.map φ)), prod_map]
    · simp
    · intro i _ hi
      rw [ite_eq_right hi, Measure.dirac_apply' _ (hs i), Set.indicator_of_mem (h0 i hi),
        Pi.one_apply]
  · push Not at h0
    obtain ⟨i, hi, his⟩ := h0
    have : (fun y : W → X ↦ Function.extend φ y 0) ⁻¹' Set.univ.pi s = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy ↦ his ?_
      have : Function.extend φ y 0 i ∈ s i := hy i (Set.mem_univ i)
      rwa [Function.extend_apply' _ _ _ (by simpa using hi)] at this
    rw [this, measure_empty]
    refine (prod_eq_zero (mem_univ i) ?_).symm
    rw [ite_eq_right hi, Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem his]

/-- The map that sends the points outside `S` to the origin preserves `posMeasure μ S`. -/
theorem measurePreserving_ite_zero (S : Finset V) :
    MeasurePreserving (fun (x : V → X) i ↦ if i ∈ S then x i else 0) (posMeasure μ S)
      (posMeasure μ S) := by
  refine measurePreserving_pi _ _ (f := fun i a ↦ if i ∈ S then a else 0) fun i ↦ ?_
  by_cases hi : i ∈ S
  · simp only [hi, ite_true]
    exact MeasurePreserving.id μ
  · simp only [hi, ite_false]
    exact ⟨measurable_const, by simp⟩

/-- A measurable property that holds when the points outside `S` are at the origin holds almost
everywhere for `posMeasure μ S`. -/
theorem ae_posMeasure {S : Finset V} {p : (V → X) → Prop} (hp : MeasurableSet {x | p x})
    (h : ∀ x : V → X, (∀ i ∉ S, x i = 0) → p x) : ∀ᵐ x ∂posMeasure μ S, p x := by
  have h1 := measurePreserving_ite_zero μ S
  rw [← h1.map_eq, ae_map_iff h1.measurable.aemeasurable hp]
  exact ae_of_all _ fun x ↦ h _ fun i hi ↦ ite_eq_right hi

variable [MeasurableAdd₂ X]

/-- Positions of the points of `T` and of the points of `U`, added, are positions of the points of
`T ∪ U`. -/
theorem measurePreserving_add_posMeasure {T U : Finset V} (hTU : Disjoint T U) :
    MeasurePreserving (fun p : (V → X) × (V → X) ↦ p.1 + p.2)
      ((posMeasure μ T).prod (posMeasure μ U)) (posMeasure μ (T ∪ U)) := by
  refine (measurePreserving_pi (fun i : V ↦ (if i ∈ T then μ else Measure.dirac 0).prod
    (if i ∈ U then μ else Measure.dirac 0)) (fun i ↦ if i ∈ T ∪ U then μ else Measure.dirac 0)
    (f := fun _ q ↦ q.1 + q.2) fun i ↦ ⟨measurable_fst.add measurable_snd, ?_⟩).comp
    (measurePreserving_arrowProdEquivProdArrow X X V _ _).symm
  by_cases hT : i ∈ T
  · have hU : i ∉ U := disjoint_left.1 hTU hT
    simp only [hT, hU, mem_union, or_false, ite_true, ite_false]
    rw [Measure.prod_dirac, Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  · by_cases hU : i ∈ U
    · simp only [hT, hU, mem_union, or_true, ite_true, ite_false]
      rw [Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
      simp [Function.comp_def]
    · simp only [hT, hU, mem_union, or_false, ite_false]
      rw [Measure.dirac_prod_dirac, Measure.map_dirac' (by fun_prop)]
      simp

section Disjoint

variable {T U : Finset V} {F G : (V → X) → ℝ}

private theorem ae_mul_add_eq (hF : Measurable F) (hG : Measurable G)
    (hFU : DependsOn F (↑U)ᶜ) (hGT : DependsOn G (↑T)ᶜ) :
    ∀ᵐ p ∂(posMeasure μ T).prod (posMeasure μ U),
      F (p.1 + p.2) * G (p.1 + p.2) = F p.1 * G p.2 := by
  have h := (measurePreserving_ite_zero μ T).prod (measurePreserving_ite_zero μ U)
  rw [← h.map_eq, ae_map_iff h.measurable.aemeasurable
    (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
  refine ae_of_all _ fun p ↦ ?_
  congr 1
  · refine hFU fun i hi ↦ ?_
    have : i ∉ U := by simpa using hi
    simp [this]
  · refine hGT fun i hi ↦ ?_
    have : i ∉ T := by simpa using hi
    simp [this]

/-- The integral of the product of a function of the positions of `T` and a function of the
positions of `U` is the product of the integrals. -/
theorem integral_mul_of_disjoint (hF : Measurable F) (hG : Measurable G) (hTU : Disjoint T U)
    (hFU : DependsOn F (↑U)ᶜ) (hGT : DependsOn G (↑T)ᶜ) :
    ∫ x, F x * G x ∂posMeasure μ (T ∪ U) =
      (∫ x, F x ∂posMeasure μ T) * ∫ x, G x ∂posMeasure μ U := by
  have h := measurePreserving_add_posMeasure μ hTU
  rw [← h.map_eq, integral_map h.measurable.aemeasurable
    (by fun_prop : Measurable fun x ↦ F x * G x).aestronglyMeasurable, ← integral_prod_mul]
  exact integral_congr_ae (ae_mul_add_eq μ hF hG hFU hGT)

/-- The product of an integrable function of the positions of `T` and an integrable function of the
positions of `U` is integrable. -/
theorem integrable_mul_of_disjoint (hF : Measurable F) (hG : Measurable G) (hTU : Disjoint T U)
    (hFU : DependsOn F (↑U)ᶜ) (hGT : DependsOn G (↑T)ᶜ) (hFi : Integrable F (posMeasure μ T))
    (hGi : Integrable G (posMeasure μ U)) :
    Integrable (fun x ↦ F x * G x) (posMeasure μ (T ∪ U)) := by
  have h := measurePreserving_add_posMeasure μ hTU
  rw [← h.map_eq, integrable_map_measure
    (by fun_prop : Measurable fun x ↦ F x * G x).aestronglyMeasurable h.measurable.aemeasurable]
  exact (hFi.mul_prod hGi).congr
    ((ae_mul_add_eq μ hF hG hFU hGT).mono fun _ hp ↦ hp.symm)

end Disjoint

section Prod

variable {β : Type*} [DecidableEq β] {T : Finset V} {A : β → Finset V} {G : (V → X) → ℝ}
  {F : β → (V → X) → ℝ}

omit [DecidableEq β] in
private theorem prod_disjoint_aux (B : Finset β) (hA : (B : Set β).PairwiseDisjoint A)
    (hT : ∀ b ∈ B, Disjoint T (A b)) (hG : Measurable G) (hF : ∀ b, Measurable (F b))
    (hGA : ∀ b ∈ B, DependsOn G (↑(A b))ᶜ) (hFA : ∀ b ∈ B, DependsOn (F b) ↑(A b)) :
    ∫ x, G x * ∏ b ∈ B, F b x ∂posMeasure μ (T ∪ B.biUnion A) =
        (∫ x, G x ∂posMeasure μ T) * ∏ b ∈ B, ∫ x, F b x ∂posMeasure μ (A b) ∧
      (Integrable G (posMeasure μ T) → (∀ b ∈ B, Integrable (F b) (posMeasure μ (A b))) →
        Integrable (fun x ↦ G x * ∏ b ∈ B, F b x) (posMeasure μ (T ∪ B.biUnion A))) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | insert b B hb ih =>
    have hA' : (B : Set β).PairwiseDisjoint A := hA.subset (by simp)
    have hdis : ∀ c ∈ B, Disjoint (A c) (A b) := fun c hc ↦
      hA (by simp [hc]) (by simp) (by rintro rfl; exact hb hc)
    obtain ⟨ih1, ih2⟩ := ih hA' (fun c hc ↦ hT c (mem_insert_of_mem hc))
      (fun c hc ↦ hGA c (mem_insert_of_mem hc)) (fun c hc ↦ hFA c (mem_insert_of_mem hc))
    have e1 : T ∪ (insert b B).biUnion A = (T ∪ B.biUnion A) ∪ A b := by
      rw [biUnion_insert, union_comm (A b), union_assoc]
    have e2 : ∀ x, G x * ∏ c ∈ insert b B, F c x = (G x * ∏ c ∈ B, F c x) * F b x := fun x ↦ by
      rw [prod_insert hb]; ring
    have m1 : Measurable fun x ↦ G x * ∏ c ∈ B, F c x :=
      hG.mul (Finset.measurable_prod _ fun c _ ↦ hF c)
    have d1 : Disjoint (T ∪ B.biUnion A) (A b) :=
      disjoint_union_left.2 ⟨hT b (mem_insert_self _ _), (disjoint_biUnion_left _ _ _).2 hdis⟩
    have d2 : DependsOn (fun x ↦ G x * ∏ c ∈ B, F c x) (↑(A b))ᶜ := fun x y hxy ↦ by
      dsimp only
      rw [hGA b (mem_insert_self _ _) hxy]
      congr 1
      refine prod_congr rfl fun c hc ↦ hFA c (mem_insert_of_mem hc) fun i hi ↦ hxy i ?_
      simpa using disjoint_left.1 (hdis c hc) hi
    have d3 : DependsOn (F b) (↑(T ∪ B.biUnion A))ᶜ :=
      (hFA b (mem_insert_self _ _)).mono fun i hi ↦ by
        simpa using disjoint_right.1 d1 hi
    simp only [e1, e2]
    refine ⟨?_, fun hGi hFi ↦ ?_⟩
    · rw [integral_mul_of_disjoint μ m1 (hF b) d1 d2 d3, ih1, prod_insert hb]
      ring
    · exact integrable_mul_of_disjoint μ m1 (hF b) d1 d2 d3
        (ih2 hGi fun c hc ↦ hFi c (mem_insert_of_mem hc)) (hFi b (mem_insert_self _ _))

end Prod

/-- The measure is invariant when each point `i` is translated by the position of the point `r i`,
which itself stays fixed. -/
theorem measurePreserving_shear [μ.IsAddLeftInvariant] {S : Finset V} {r : V → V}
    (hr : ∀ i, r (r i) = r i) (hS : ∀ i ∉ S, r i = i) :
    MeasurePreserving (fun (x : V → X) i ↦ if r i = i then x i else x (r i) + x i)
      (posMeasure μ S) (posMeasure μ S) := by
  have he := measurePreserving_piEquivPiSubtypeProd
    (fun i : V ↦ if i ∈ S then μ else Measure.dirac 0) fun i ↦ r i = i
  have hs := (MeasurePreserving.id (Measure.pi fun i : {i // r i = i} ↦
      if (i : V) ∈ S then μ else Measure.dirac 0)).skew_product
    (μc := Measure.pi fun i : {i // ¬ r i = i} ↦ if (i : V) ∈ S then μ else Measure.dirac 0)
    (μd := Measure.pi fun i : {i // ¬ r i = i} ↦ if (i : V) ∈ S then μ else Measure.dirac 0)
    (g := fun a z i ↦ a ⟨r i, hr i⟩ + z i) (by fun_prop) (ae_of_all _ fun a ↦ ?_)
  · have h := he.symm.comp (hs.comp he)
    unfold posMeasure
    convert h using 1
    ext x i
    by_cases hi : r i = i <;>
      simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hi]
  · refine (measurePreserving_pi (ι := {i // ¬ r i = i}) _ _
      (f := fun i z ↦ a ⟨r i, hr i⟩ + z) fun i ↦ ?_).map_eq
    have : (i : V) ∈ S := by
      by_contra h
      exact i.property (hS _ h)
    simp only [this, ite_true]
    exact measurePreserving_add_left μ _

section Rooted

variable [μ.IsAddLeftInvariant] {T B : Finset V} {r : V → V} {G : (V → X) → ℝ}
  {Φ : V → (V → X) → ℝ}

private theorem rooted_aux (hBT : B ⊆ T) (hrT : ∀ i ∈ T, r i ∈ B) (hrB : ∀ b ∈ B, r b = b)
    (hr : ∀ i ∉ T, r i = i) (hG : Measurable G) (hΦ : ∀ b, Measurable (Φ b))
    (hGd : DependsOn G (↑(T \ B))ᶜ) (hΦd : ∀ b ∈ B, DependsOn (Φ b) ↑({i ∈ T | r i = b}))
    (hΦt : ∀ b ∈ B, ∀ (a : X) (x : V → X), Φ b (fun i ↦ a + x i) = Φ b x) :
    ∫ x, G x * ∏ b ∈ B, Φ b x ∂posMeasure μ T =
        (∫ x, G x ∂posMeasure μ B) *
          ∏ b ∈ B, ∫ x, Φ b x ∂posMeasure μ ({i ∈ T | r i = b}.erase b) ∧
      (Integrable G (posMeasure μ B) →
        (∀ b ∈ B, Integrable (Φ b) (posMeasure μ ({i ∈ T | r i = b}.erase b))) →
        Integrable (fun x ↦ G x * ∏ b ∈ B, Φ b x) (posMeasure μ T)) := by
  have hrr : ∀ i, r (r i) = r i := fun i ↦ by
    by_cases hi : i ∈ T
    · exact hrB _ (hrT i hi)
    · rw [hr i hi, hr i hi]
  have hsh := measurePreserving_shear μ hrr hr
  have hm : Measurable fun x ↦ G x * ∏ b ∈ B, Φ b x :=
    hG.mul (Finset.measurable_prod _ fun c _ ↦ hΦ c)
  -- the functions after the translation of each point by the position of its root
  have h1 : ∀ x : V → X, G (fun i ↦ if r i = i then x i else x (r i) + x i) *
        ∏ b ∈ B, Φ b (fun i ↦ if r i = i then x i else x (r i) + x i) =
      G x * ∏ b ∈ B, Φ b (Function.update x b 0) := fun x ↦ by
    congr 1
    · refine hGd fun i hi ↦ ite_eq_left ?_
      have : i ∈ T → i ∈ B := by simpa using hi
      by_cases hiT : i ∈ T
      · exact hrB i (this hiT)
      · exact hr i hiT
    · refine prod_congr rfl fun b hb ↦ ?_
      rw [← hΦt b hb (x b) (Function.update x b 0)]
      refine hΦd b hb fun i hi ↦ ?_
      obtain ⟨-, hib⟩ : i ∈ T ∧ r i = b := by simpa using hi
      by_cases h : i = b
      · subst h; simp [hib]
      · simp [hib, h, Ne.symm h]
  have hT : T = B ∪ B.biUnion fun b ↦ {i ∈ T | r i = b}.erase b := by
    ext i
    simp only [mem_union, mem_biUnion, mem_erase, mem_filter]
    refine ⟨fun hi ↦ ?_, ?_⟩
    · by_cases h : i ∈ B
      · exact Or.inl h
      · exact Or.inr ⟨r i, hrT i hi, fun h' ↦ h (h' ▸ hrT i hi), hi, rfl⟩
    · rintro (h | ⟨b, -, -, h, -⟩)
      exacts [hBT h, h]
  have hup : ∀ b, Measurable fun x : V → X ↦ Function.update x b 0 := fun b ↦ by
    refine measurable_pi_iff.2 fun i ↦ ?_
    by_cases h : i = b
    · subst h; simp
    · simpa [h] using measurable_pi_apply i
  have key := prod_disjoint_aux μ (T := B) (A := fun b ↦ {i ∈ T | r i = b}.erase b) (G := G)
    (F := fun b x ↦ Φ b (Function.update x b 0)) B ?_ ?_ hG (fun b ↦ (hΦ b).comp (hup b)) ?_ ?_
  · rw [← hT] at key
    have hae : ∀ b, (fun x ↦ Φ b (Function.update x b 0))
        =ᵐ[posMeasure μ ({i ∈ T | r i = b}.erase b)] Φ b := fun b ↦ by
      refine ae_posMeasure μ (measurableSet_eq_fun ((hΦ b).comp (hup b)) (hΦ b)) fun x hx ↦ ?_
      have h := Function.update_eq_self b x
      rw [hx b (by simp)] at h
      simp only [h]
    refine ⟨?_, fun hGi hΦi ↦ ?_⟩
    · conv_lhs => rw [← hsh.map_eq]
      rw [integral_map hsh.measurable.aemeasurable hm.aestronglyMeasurable]
      simp only [h1]
      rw [key.1]
      congr 1
      exact prod_congr rfl fun b _ ↦ integral_congr_ae (hae b)
    · rw [← hsh.map_eq, integrable_map_measure hm.aestronglyMeasurable hsh.measurable.aemeasurable]
      simp only [Function.comp_def, h1]
      exact key.2 hGi fun b hb ↦ (hΦi b hb).congr (hae b).symm
  · intro b _ c _ hbc
    refine disjoint_left.2 fun i hi hi' ↦ hbc ?_
    simp only [mem_erase, mem_filter] at hi hi'
    rw [← hi.2.2, hi'.2.2]
  · intro b _
    refine disjoint_left.2 fun i hi hi' ↦ ?_
    simp only [mem_erase, mem_filter] at hi'
    exact hi'.1 (by rw [← hi'.2.2, hrB i hi])
  · intro b _
    refine hGd.mono fun i hi hi' ↦ ?_
    simp only [Set.mem_compl_iff, mem_coe, mem_sdiff, mem_erase, mem_filter] at hi hi'
    exact hi ⟨hi'.2.1, fun hiB ↦ hi'.1 (by rw [← hi'.2.2, hrB i hiB])⟩
  · intro b hb x y hxy
    refine hΦd b hb fun i hi ↦ ?_
    by_cases h : i = b
    · subst h; simp
    · simpa [h] using hxy i (by simpa [h] using hi)

/-- **Clusters attached at points.** Let `r` be a retraction of `T` onto `B`, `G` a function of the
positions of `B` (and of points outside `T`), and for each `b ∈ B` let `Φ b` be a function,
invariant under translations, of the positions of the points that `r` sends to `b`. The integral of
the product is the product of the integrals, with `b` at the origin in the one of `Φ b`. -/
theorem integral_mul_prod_rooted (hBT : B ⊆ T) (hrT : ∀ i ∈ T, r i ∈ B) (hrB : ∀ b ∈ B, r b = b)
    (hr : ∀ i ∉ T, r i = i) (hG : Measurable G) (hΦ : ∀ b, Measurable (Φ b))
    (hGd : DependsOn G (↑(T \ B))ᶜ) (hΦd : ∀ b ∈ B, DependsOn (Φ b) ↑({i ∈ T | r i = b}))
    (hΦt : ∀ b ∈ B, ∀ (a : X) (x : V → X), Φ b (fun i ↦ a + x i) = Φ b x) :
    ∫ x, G x * ∏ b ∈ B, Φ b x ∂posMeasure μ T =
      (∫ x, G x ∂posMeasure μ B) *
        ∏ b ∈ B, ∫ x, Φ b x ∂posMeasure μ ({i ∈ T | r i = b}.erase b) :=
  (rooted_aux μ hBT hrT hrB hr hG hΦ hGd hΦd hΦt).1

/-- The product in `integral_mul_prod_rooted` is integrable when its factors are, each `Φ b` with
`b` at the origin. -/
theorem integrable_mul_prod_rooted (hBT : B ⊆ T) (hrT : ∀ i ∈ T, r i ∈ B) (hrB : ∀ b ∈ B, r b = b)
    (hr : ∀ i ∉ T, r i = i) (hG : Measurable G) (hΦ : ∀ b, Measurable (Φ b))
    (hGd : DependsOn G (↑(T \ B))ᶜ) (hΦd : ∀ b ∈ B, DependsOn (Φ b) ↑({i ∈ T | r i = b}))
    (hΦt : ∀ b ∈ B, ∀ (a : X) (x : V → X), Φ b (fun i ↦ a + x i) = Φ b x)
    (hGi : Integrable G (posMeasure μ B))
    (hΦi : ∀ b ∈ B, Integrable (Φ b) (posMeasure μ ({i ∈ T | r i = b}.erase b))) :
    Integrable (fun x ↦ G x * ∏ b ∈ B, Φ b x) (posMeasure μ T) :=
  (rooted_aux μ hBT hrT hrB hr hG hΦ hGd hΦd hΦt).2 hGi hΦi

omit [MeasurableAdd₂ X] [μ.IsAddLeftInvariant] in
/-- The position of the point `i` has the measure `μ` for `posMeasure μ {i}`. -/
theorem measurePreserving_eval_posMeasure (i : V) :
    MeasurePreserving (fun x : V → X ↦ x i) (posMeasure μ {i}) μ := by
  refine ⟨measurable_pi_apply i, ?_⟩
  have := Measure.pi_map_eval
    (μ := fun j : V ↦ if j ∈ ({i} : Finset V) then μ else Measure.dirac 0) i
  refine this.trans ?_
  rw [prod_eq_one fun j hj ↦ ?_]
  · simp
  · simp [ne_of_mem_erase hj]

section Single

variable {i : V} {u : X → ℝ} {Ψ : (V → X) → ℝ}

private theorem single_aux (hi : i ∈ T) (hu : Measurable u) (hΨ : Measurable Ψ)
    (hΨd : DependsOn Ψ ↑T) (hΨt : ∀ (a : X) (x : V → X), Ψ (fun i ↦ a + x i) = Ψ x) :
    ∫ x, u (x i) * Ψ x ∂posMeasure μ T = (∫ a, u a ∂μ) * ∫ x, Ψ x ∂posMeasure μ (T.erase i) ∧
      (Integrable u μ → Integrable Ψ (posMeasure μ (T.erase i)) →
        Integrable (fun x ↦ u (x i) * Ψ x) (posMeasure μ T)) := by
  have hT : ({l ∈ T | (if l ∈ T then i else l) = i} : Finset V) = T :=
    filter_true_of_mem fun l hl ↦ by simp [hl]
  have h := rooted_aux μ (T := T) (B := {i}) (r := fun l ↦ if l ∈ T then i else l)
    (G := fun x ↦ u (x i)) (Φ := fun _ ↦ Ψ) (by simpa using hi) (fun l hl ↦ by simp [hl])
    (fun b hb ↦ by simp_all) (fun l hl ↦ by simp [hl]) (by fun_prop) (fun _ ↦ hΨ)
    (fun x y hxy ↦ by simp only; rw [hxy i (by simp)])
    (fun b hb ↦ by rw [mem_singleton.1 hb, hT]; exact hΨd) (fun _ _ ↦ hΨt)
  simp only [prod_singleton, mem_singleton, forall_eq, hT] at h
  have he := measurePreserving_eval_posMeasure μ i
  refine ⟨?_, fun h1 h2 ↦ h.2 (he.integrable_comp_of_integrable h1) h2⟩
  rw [h.1]
  congr 1
  conv_rhs => rw [← he.map_eq]
  exact (integral_map he.measurable.aemeasurable hu.aestronglyMeasurable).symm

/-- The integral of the product of a function of the position of the point `i` of `T` and a
function, invariant under translations, of the positions of the points of `T`. -/
theorem integral_eval_mul (hi : i ∈ T) (hu : Measurable u) (hΨ : Measurable Ψ)
    (hΨd : DependsOn Ψ ↑T) (hΨt : ∀ (a : X) (x : V → X), Ψ (fun i ↦ a + x i) = Ψ x) :
    ∫ x, u (x i) * Ψ x ∂posMeasure μ T = (∫ a, u a ∂μ) * ∫ x, Ψ x ∂posMeasure μ (T.erase i) :=
  (single_aux μ hi hu hΨ hΨd hΨt).1

/-- The product in `integral_eval_mul` is integrable when its factors are, the second one with `i`
at the origin. -/
theorem integrable_eval_mul (hi : i ∈ T) (hu : Measurable u) (hΨ : Measurable Ψ)
    (hΨd : DependsOn Ψ ↑T) (hΨt : ∀ (a : X) (x : V → X), Ψ (fun i ↦ a + x i) = Ψ x)
    (hui : Integrable u μ) (hΨi : Integrable Ψ (posMeasure μ (T.erase i))) :
    Integrable (fun x ↦ u (x i) * Ψ x) (posMeasure μ T) :=
  (single_aux μ hi hu hΨ hΨd hΨt).2 hui hΨi

end Single

end Rooted

end ClusterExpansion
