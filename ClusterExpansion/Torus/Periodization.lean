module

public import ClusterExpansion.Integral.Basic
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Interactions of finite range on a periodic cube

An interaction on `ℝ^D` that vanishes at the points with a coordinate of absolute value at least
`a`, and the same interaction on the periodic cube of side `L`. When `L` is large, no cluster of
`n + 1` particles winds around the periodic cube, and its integral is that over the space.

## Main results

* `RepulsiveInteraction.IsPeriodization`: the relation between an interaction on the space and one
  on the periodic cube.
* `RepulsiveInteraction.IsPeriodization.strength_eq`: the integrals of `|h|` are equal for
  `2 a ≤ L`.
* `RepulsiveInteraction.clusterIntegral_periodization`: the cluster integrals of `n + 1` particles
  are equal for `4 (n + 1) a < L`.
* `RepulsiveInteraction.exists_periodization`: an interaction of finite range has a periodization on
  each cube of side more than twice the range.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology

namespace RepulsiveInteraction

variable {D : ℕ}

variable {h : RepulsiveInteraction (Fin D → ℝ)} {a : ℝ}

/-- The sum over the connected graphs is a measurable function of the positions. -/
private theorem measurable_connSum_edge {X : Type*} [AddCommGroup X] [MeasurableSpace X]
    [MeasurableAdd₂ X] [MeasurableNeg X] (h : RepulsiveInteraction X) {V : Type*} [Fintype V]
    (S : Finset V) : Measurable fun x : V → X ↦ SimpleGraph.connSum (h.edge x) S := by
  classical
  unfold SimpleGraph.connSum SimpleGraph.weight
  refine Finset.measurable_fun_sum _ fun G _ ↦ Finset.measurable_fun_prod _ fun e _ ↦ ?_
  induction e with
  | _ i j =>
    simp only [edge_mk, sub_eq_add_neg]
    exact h.measurable.comp ((measurable_pi_apply i).add (measurable_pi_apply j).neg)

/-- If the sum over the connected graphs on `n + 1` particles does not vanish, any two particles are
within the distance `n a` of each other, where `a` is the range of the interaction. -/
theorem norm_sub_le_of_connSum_ne_zero {X : Type*} [SeminormedAddCommGroup X] [MeasurableSpace X]
    (h : RepulsiveInteraction X) (ha0 : 0 ≤ a) (ha : ∀ x, a < ‖x‖ → h x = 0) {n : ℕ}
    {x : Fin (n + 1) → X} (hx : SimpleGraph.connSum (h.edge x) univ ≠ 0) (i j : Fin (n + 1)) :
    ‖x i - x j‖ ≤ n * a := by
  classical
  obtain ⟨G, hG, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  have hadj : ∀ i j, G.Adj i j → ‖x i - x j‖ ≤ a := by
    intro i j hij
    by_contra! hlt
    refine hw (Finset.prod_eq_zero (i := s(i, j)) (by simpa using hij) ?_)
    rw [edge_mk, ha _ hlt]
  have hwalk : ∀ {i j : Fin (n + 1)} (p : G.Walk i j), ‖x i - x j‖ ≤ p.length * a := by
    intro i j p
    induction p with
    | nil => simp
    | @cons u v w huv p ih =>
      calc ‖x u - x w‖ ≤ ‖x u - x v‖ + ‖x v - x w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ a + p.length * a := add_le_add (hadj _ _ huv) ih
        _ = _ := by rw [SimpleGraph.Walk.length_cons]; push_cast; ring
  obtain ⟨p, hp⟩ := ((Finset.mem_filter.mp hG).2.2.2 i (mem_univ _) j
    (mem_univ _)).exists_isPath
  refine (hwalk p).trans (mul_le_mul_of_nonneg_right ?_ ha0)
  have := hp.length_lt
  rw [Fintype.card_fin] at this
  exact_mod_cast Nat.lt_succ_iff.mp this

/-- An interaction of finite range vanishes at the points of norm larger than the range. -/
private theorem eq_zero_of_lt_norm (ha0 : 0 ≤ a) (ha : ∀ x : Fin D → ℝ, (∃ k, a ≤ |x k|) → h x = 0)
    (x : Fin D → ℝ) (hx : a < ‖x‖) : h x = 0 := by
  by_contra hne
  refine absurd hx (not_lt.mpr ((pi_norm_le_iff_of_nonneg ha0).mpr fun k ↦ ?_))
  by_contra! hk
  exact hne (ha x ⟨k, hk.le⟩)

section Cube

variable {L : ℝ}

/-- The cube of side `L` centred at the origin, without its lower faces. -/
private noncomputable def cube (D : ℕ) (L : ℝ) : Set (Fin D → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Ioc (-(L / 2)) (L / 2)

private theorem measurableSet_cube : MeasurableSet (cube D L) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

private theorem abs_le_of_mem_cube {x : Fin D → ℝ} (hx : x ∈ cube D L) (k : Fin D) :
    |x k| ≤ L / 2 :=
  abs_le.mpr ⟨(hx k trivial).1.le, (hx k trivial).2⟩

private theorem exists_le_abs_of_notMem_cube {x : Fin D → ℝ} (hx : x ∉ cube D L) :
    ∃ k, L / 2 ≤ |x k| := by
  by_contra! hlt
  exact hx fun k _ ↦ ⟨(abs_lt.mp (hlt k)).1, (abs_lt.mp (hlt k)).2.le⟩

/-- The projection from the space to the periodic cube. -/
private noncomputable def toTorus (L : ℝ) (x : Fin D → ℝ) : Fin D → AddCircle L :=
  fun k ↦ (x k : AddCircle L)

private theorem toTorus_sub (x y : Fin D → ℝ) : toTorus L (x - y) = toTorus L x - toTorus L y := by
  ext k; simp [toTorus]

variable [hL0 : Fact (0 < L)]

private theorem norm_toTorus {x : Fin D → ℝ} (hx : ∀ k, |x k| ≤ L / 2) : ‖toTorus L x‖ = ‖x‖ := by
  have hk : ∀ k, ‖toTorus L x k‖ = ‖x k‖ := fun k ↦
    (AddCircle.norm_coe_eq_abs_iff L hL0.out.ne').mpr (by rw [abs_of_pos hL0.out]; exact hx k)
  simp only [Pi.norm_def]
  congr 2
  ext k
  exact hk k

/-- The projection of the cube of side `L` on the periodic cube preserves the volume. -/
private theorem measurePreserving_toTorus :
    MeasurePreserving (toTorus (D := D) L) (volume.restrict (cube D L)) volume := by
  have h1 : MeasurePreserving ((↑) : ℝ → AddCircle L)
      (volume.restrict (Set.Ioc (-(L / 2)) (L / 2))) volume := by
    have := AddCircle.measurePreserving_mk L (-(L / 2))
    rwa [show -(L / 2) + L = L / 2 by ring] at this
  have := measurePreserving_pi (fun _ : Fin D ↦ volume.restrict (Set.Ioc (-(L / 2)) (L / 2)))
    (fun _ ↦ (volume : Measure (AddCircle L))) fun _ ↦ h1
  rwa [← Measure.restrict_pi_pi] at this

/-- The same for the positions of `n` particles. -/
private theorem measurePreserving_toTorus_pi (n : ℕ) :
    MeasurePreserving (fun (y : Fin n → Fin D → ℝ) i ↦ toTorus L (y i))
      ((Measure.pi fun _ ↦ volume).restrict (Set.univ.pi fun _ ↦ cube D L))
      (Measure.pi fun _ ↦ volume) := by
  have := measurePreserving_pi (fun _ : Fin n ↦ volume.restrict (cube D L))
    (fun _ ↦ (volume : Measure (Fin D → AddCircle L))) fun _ ↦ measurePreserving_toTorus
  rwa [← Measure.restrict_pi_pi] at this

/-- The volume of the periodic cube. -/
theorem volume_real_torus : (volume : Measure (Fin D → AddCircle L)).real Set.univ = L ^ D := by
  rw [measureReal_def, volume_pi, Measure.pi_univ]
  simp [ENNReal.toReal_ofReal hL0.out.le]

variable {h' : RepulsiveInteraction (Fin D → AddCircle L)}

/-- On the periodic cube, too, the interaction vanishes at the points of norm larger than the
range. -/
private theorem IsPeriodization.eq_zero_of_lt_norm (hh' : IsPeriodization h h') (ha0 : 0 ≤ a)
    (ha : ∀ x : Fin D → ℝ, (∃ k, a ≤ |x k|) → h x = 0) (x : Fin D → AddCircle L)
    (hx : a < ‖x‖) : h' x = 0 := by
  have hsurj : ∀ k, ∃ t : ℝ, |t| ≤ L / 2 ∧ (t : AddCircle L) = x k := by
    intro k
    obtain ⟨t, ht, hxt⟩ := (AddCircle.coe_image_Ioc_eq L (-(L / 2))).ge (Set.mem_univ (x k))
    exact ⟨t, abs_le.mpr ⟨ht.1.le, by linarith [ht.2]⟩, hxt⟩
  choose t ht hxt using hsurj
  have hxt' : toTorus L t = x := funext hxt
  rw [← hxt', norm_toTorus ht] at hx
  rw [← hxt']
  exact (hh' t ht).trans (RepulsiveInteraction.eq_zero_of_lt_norm ha0 ha t hx)

/-- The integral of `|h|` is the same over the space and over a periodic cube of side at least twice
the range. -/
theorem IsPeriodization.strength_eq (hh' : IsPeriodization h h')
    (ha : ∀ x : Fin D → ℝ, (∃ k, a ≤ |x k|) → h x = 0) (hL : 2 * a ≤ L) :
    h'.strength volume = h.strength volume := by
  unfold strength
  rw [← measurePreserving_toTorus.map_eq, integral_map measurePreserving_toTorus.aemeasurable
    (by fun_prop)]
  rw [setIntegral_congr_fun (g := fun x ↦ |h x|) measurableSet_cube fun x hx ↦ by
    beta_reduce; rw [← hh' x (abs_le_of_mem_cube hx)]; rfl]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  obtain ⟨k, hk⟩ := exists_le_abs_of_notMem_cube hx
  rw [ha x ⟨k, by linarith⟩, abs_zero]

end Cube

section Existence

variable {L : ℝ} [hL0 : Fact (0 < L)]

/-- The representative in `(-L / 2, L / 2]` of a point of the circle of length `L`. -/
private noncomputable def rep (L : ℝ) [Fact (0 < L)] (t : AddCircle L) : ℝ :=
  AddCircle.measurableEquivIoc L (-(L / 2)) t

private theorem measurable_rep : Measurable (rep L) :=
  measurable_subtypeVal.comp (AddCircle.measurableEquivIoc L (-(L / 2))).measurable

private theorem coe_rep (t : AddCircle L) : (rep L t : AddCircle L) = t :=
  (AddCircle.equivIoc L (-(L / 2))).symm_apply_apply t

private theorem abs_rep_le (t : AddCircle L) : |rep L t| ≤ L / 2 := by
  obtain ⟨h1, h2⟩ := (AddCircle.measurableEquivIoc L (-(L / 2)) t).property
  exact abs_le.mpr ⟨h1.le, h2.trans_eq (by ring)⟩

/-- The representative of the class of `s` is `s` for `|s| ≤ L / 2`, except that `-L / 2` has the
representative `L / 2`. -/
private theorem rep_coe {s : ℝ} (hs : |s| ≤ L / 2) :
    rep L (s : AddCircle L) = s ∨ s = -(L / 2) ∧ rep L (s : AddCircle L) = L / 2 := by
  have h0 := hL0.out
  have key : ∀ u ∈ Set.Ioc (-(L / 2)) (-(L / 2) + L), rep L (u : AddCircle L) = u := fun u hu ↦
    AddCircle.equivIoc_coe_of_mem hu
  rw [abs_le] at hs
  rcases hs.1.eq_or_lt with h1 | h1
  · refine .inr ⟨h1.symm, ?_⟩
    rw [← AddCircle.coe_add_period L s, ← h1, show -(L / 2) + L = L / 2 by ring]
    exact key _ ⟨by linarith, by linarith⟩
  · exact .inl (key _ ⟨h1, by linarith [hs.2]⟩)

/-- For an interaction of range less than `L / 2`, the representatives of the coordinates of a point
of the cube of side `L` give the value at the point. -/
private theorem apply_rep_coe (ha : ∀ x : Fin D → ℝ, (∃ k, a ≤ |x k|) → h x = 0) (haL : 2 * a < L)
    {x : Fin D → ℝ} (hx : ∀ k, |x k| ≤ L / 2) :
    h (fun k ↦ rep L (x k : AddCircle L)) = h x := by
  by_cases hc : ∃ k, a ≤ |x k|
  · obtain ⟨k, hk⟩ := hc
    rw [ha x ⟨k, hk⟩, ha _ ⟨k, ?_⟩]
    rcases rep_coe (hx k) with h1 | ⟨-, h2⟩
    · rwa [h1]
    · rw [h2]
      exact (by linarith : a ≤ L / 2).trans (le_abs_self _)
  · push Not at hc
    congr 1
    ext k
    refine (rep_coe (hx k)).resolve_right fun ⟨h1, _⟩ ↦ ?_
    have := hc k
    rw [h1, abs_neg, abs_of_pos (half_pos hL0.out)] at this
    linarith

end Existence

/-- **Periodizations exist**: an interaction whose range `a` is less than half of the side `L` has a
periodization on the periodic cube of side `L`. -/
theorem exists_periodization (ha : ∀ x : Fin D → ℝ, (∃ k, a ≤ |x k|) → h x = 0) :
    ∃ h' : ∀ L : ℝ, RepulsiveInteraction (Fin D → AddCircle L),
      ∀ L, 2 * a < L → IsPeriodization h (h' L) := by
  suffices H : ∀ L : ℝ, ∃ h' : RepulsiveInteraction (Fin D → AddCircle L),
      2 * a < L → IsPeriodization h h' by
    choose h' hh' using H
    exact ⟨h', hh'⟩
  intro L
  by_cases hL : 0 < L ∧ 2 * a < L
  · obtain ⟨h0, haL⟩ := hL
    have : Fact (0 < L) := ⟨h0⟩
    refine ⟨⟨fun y ↦ h fun k ↦ rep L (y k), fun y ↦ ?_, h.measurable.comp <|
      measurable_pi_iff.mpr fun k ↦ measurable_rep.comp (measurable_pi_apply k),
      fun y ↦ h.neg_one_le _, fun y ↦ h.nonpos _⟩, fun _ x hx ↦ apply_rep_coe ha haL hx⟩
    have h1 := apply_rep_coe ha haL (x := -fun k ↦ rep L (y k)) fun k ↦ by
      rw [Pi.neg_apply, abs_neg]
      exact abs_rep_le _
    simp only [Pi.neg_apply, AddCircle.coe_neg, coe_rep] at h1
    exact h1.trans (h.map_neg _)
  -- a cube of side at most zero has no point but the origin
  · refine ⟨⟨fun _ ↦ h 0, fun _ ↦ rfl, measurable_const, fun _ ↦ h.neg_one_le _,
      fun _ ↦ h.nonpos _⟩, fun haL x hx ↦ congrArg h (Eq.symm (funext fun k ↦ ?_))⟩
    have h0 : L ≤ 0 := not_lt.mp fun h0 ↦ hL ⟨h0, haL⟩
    exact abs_nonpos_iff.mp ((hx k).trans (by linarith))

/-- An interaction of finite range is integrable. -/
theorem integrable_of_range (ha : ∀ x : Fin D → ℝ, (∃ k, a ≤ |x k|) → h x = 0) :
    Integrable h volume := by
  have ha' : ∀ x : Fin D → ℝ, (∃ k, max a 0 ≤ |x k|) → h x = 0 := fun x ⟨k, hk⟩ ↦
    ha x ⟨k, (le_max_left _ _).trans hk⟩
  have hint : IntegrableOn h (Metric.closedBall 0 (max a 0)) volume := by
    refine Measure.integrableOn_of_bounded (M := 1) measure_closedBall_lt_top.ne
      h.measurable.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨h.neg_one_le x, (h.nonpos x).trans zero_le_one⟩
  refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).mp hint
  by_contra hball
  refine hx (eq_zero_of_lt_norm (le_max_right _ _) ha' x ?_)
  simpa using hball

/-- An interaction on a space of finite volume is integrable. -/
theorem integrable_of_isFiniteMeasure {X : Type*} [AddCommGroup X] [MeasurableSpace X]
    (h : RepulsiveInteraction X) (μ : Measure X) [IsFiniteMeasure μ] : Integrable h μ :=
  Integrable.of_bound h.measurable.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨h.neg_one_le x, (h.nonpos x).trans zero_le_one⟩)

/-- In a cube that is large compared with the range `a` of the interaction and the number of the
particles, the cluster integrals are those of the space. -/
theorem clusterIntegral_periodization (ha : ∀ x : Fin D → ℝ, (∃ k, a ≤ |x k|) → h x = 0) (n : ℕ)
    {L : ℝ} [Fact (0 < L)] (hL : 4 * (n + 1) * a < L)
    {h' : RepulsiveInteraction (Fin D → AddCircle L)} (hh' : IsPeriodization h h') :
    h'.clusterIntegral volume n = h.clusterIntegral volume n := by
  wlog ha0 : 0 ≤ a generalizing a
  · refine this (a := 0) (fun x ⟨k, hk⟩ ↦ ha x ⟨k, (not_le.mp ha0).le.trans hk⟩) ?_ le_rfl
    simpa using Fact.out (p := 0 < L)
  have hna : 2 * (n * a) < L / 2 := by nlinarith
  have hna0 : 0 ≤ n * a := by positivity
  have hsupp := RepulsiveInteraction.eq_zero_of_lt_norm ha0 ha
  have hsupp' := hh'.eq_zero_of_lt_norm ha0 ha
  have hmeas : Measurable fun y : Fin n → Fin D → AddCircle L ↦
      SimpleGraph.connSum (h'.edge (Fin.cons 0 y : Fin (n + 1) → Fin D → AddCircle L)) univ :=
    (h'.measurable_connSum_edge univ).comp <| measurable_pi_iff.mpr <| Fin.cases
      (by simp) (fun i ↦ by simpa using measurable_pi_apply i)
  unfold clusterIntegral
  rw [← (measurePreserving_toTorus_pi n).map_eq, integral_map
    (measurePreserving_toTorus_pi n).aemeasurable hmeas.aestronglyMeasurable]
  have hcons : ∀ y : Fin n → Fin D → ℝ, (Fin.cons 0 fun i ↦ toTorus L (y i) :
      Fin (n + 1) → Fin D → AddCircle L) =
        fun i ↦ toTorus L ((Fin.cons 0 y : Fin (n + 1) → Fin D → ℝ) i) := by
    intro y
    ext i k
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [toTorus]
  rw [setIntegral_congr_fun (g := fun y : Fin n → Fin D → ℝ ↦
    SimpleGraph.connSum (h.edge (Fin.cons 0 y : Fin (n + 1) → Fin D → ℝ)) univ)
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_cube)]
  · refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    by_contra hne
    refine hy fun i _ ↦ ?_
    by_contra hi
    obtain ⟨k, hk⟩ := exists_le_abs_of_notMem_cube hi
    have h1 := h.norm_sub_le_of_connSum_ne_zero ha0 hsupp hne i.succ 0
    simp only [Fin.cons_succ, Fin.cons_zero, sub_zero] at h1
    have h2 := norm_le_pi_norm (y i) k
    rw [Real.norm_eq_abs] at h2
    linarith
  · intro y hy
    beta_reduce
    rw [hcons]
    set x : Fin (n + 1) → Fin D → ℝ := Fin.cons 0 y with hx
    have hxcube : ∀ i k, |x i k| ≤ L / 2 := by
      intro i k
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · simpa [hx] using by linarith
      · simpa [hx] using abs_le_of_mem_cube (hy i trivial) k
    by_cases hb : ∀ i, ‖x i‖ ≤ n * a
    · congr 1
      ext e
      induction e with
      | _ i j =>
        rw [edge_mk, edge_mk, ← toTorus_sub]
        refine hh' _ fun k ↦ ?_
        have h1 := (norm_le_pi_norm (x i) k).trans (hb i)
        have h2 := (norm_le_pi_norm (x j) k).trans (hb j)
        rw [Real.norm_eq_abs] at h1 h2
        rw [Pi.sub_apply]
        linarith [abs_sub (x i k) (x j k)]
    · push Not at hb
      obtain ⟨i, hi⟩ := hb
      have hz : x 0 = 0 := by simp [hx]
      trans (0 : ℝ)
      · by_contra hne
        have h1 := h'.norm_sub_le_of_connSum_ne_zero ha0 hsupp' hne i 0
        rw [← toTorus_sub, hz, sub_zero, norm_toTorus (hxcube i)] at h1
        exact absurd hi (not_lt.mpr h1)
      · by_contra hne
        have h1 := h.norm_sub_le_of_connSum_ne_zero ha0 hsupp (Ne.symm hne) i 0
        rw [hz, sub_zero] at h1
        exact absurd hi (not_lt.mpr h1)

end RepulsiveInteraction
