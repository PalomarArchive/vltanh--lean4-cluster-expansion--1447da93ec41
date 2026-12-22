module

public import ClusterExpansion.Graph.Component
public import ClusterExpansion.Integral.Basic
public import ClusterExpansion.Integral.Measure
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Tactic.LinearCombination

/-! # The bound for the integrals of the sums over connected graphs

The recursion that splits off a branch at a root, integrated, bounds the integral of the absolute
value of the sum over the connected graphs on a root and `n` points by `(n + 1)^{n - 1} Cⁿ`, where
`C` is the integral of `|h|`. The induction uses an instance of Abel's binomial identity.

## Main results

* `ClusterExpansion.sum_choose_mul_pow_mul_pow`: the instance of Abel's identity.
* `RepulsiveInteraction.integrable_connSum_abs`: the sum over the connected graphs with the weights
  `|h (x i - x j)|` is integrable over the positions of the points other than the root.
* `RepulsiveInteraction.integral_abs_connSum_insert_le`: the bound.
-/

@[expose] public section

open Finset MeasureTheory

namespace ClusterExpansion

/-! ### Abel's binomial identity -/

private theorem abel_aux (n : ℕ) : ∑ k ∈ range (n + 1),
    (n.choose k : ℝ) * ((k : ℝ) + 1) ^ (k - 1) * ((n - k : ℕ) + 1 : ℝ) ^ (n - k) =
      ((n : ℝ) + 2) ^ n := by
  have h1 : ∀ k ∈ range (n + 1), (n.choose k : ℝ) * ((k : ℝ) + 1) ^ (k - 1) *
      ((n - k : ℕ) + 1 : ℝ) ^ (n - k) = ∑ j ∈ range (n - k + 1),
        (n.choose j : ℝ) * ((n : ℝ) + 2) ^ j *
          ((((-1 : ℤ) ^ (n - j - k) * (n - j).choose k : ℤ) : ℝ) *
            (((k : ℝ) + 1) ^ (k - 1) * ((k : ℝ) + 1) ^ (n - j - k))) := fun k hk ↦ by
    have hk : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    have e : ((n - k : ℕ) + 1 : ℝ) = ((n : ℝ) + 2) + -((k : ℝ) + 1) := by
      rw [Nat.cast_sub hk]; ring
    rw [e, add_pow ((n : ℝ) + 2), mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj : j ≤ n - k := by simpa [Nat.lt_succ_iff] using hj
    have hc : (n.choose k : ℝ) * (n - k).choose j = n.choose j * (n - j).choose k := by
      have a1 := Nat.choose_mul (n := n) (k := k + j) (s := k) (by omega)
      have a2 := Nat.choose_mul (n := n) (k := k + j) (s := j) (by omega)
      rw [Nat.add_sub_cancel_left] at a1
      rw [Nat.add_sub_cancel_right] at a2
      have a3 : (k + j).choose k = (k + j).choose j := by
        rw [← Nat.choose_symm_add]
      rw [a3, a2] at a1
      exact_mod_cast a1.symm
    have hs : n - k - j = n - j - k := by omega
    rw [hs, neg_pow]
    push_cast
    linear_combination ((k : ℝ) + 1) ^ (k - 1) * ((n : ℝ) + 2) ^ j * (-1) ^ (n - j - k) *
      ((k : ℝ) + 1) ^ (n - j - k) * hc
  rw [sum_congr rfl h1, sum_comm' (t' := range (n + 1)) (s' := fun j ↦ range (n - j + 1))
    (by intro k j; simp only [mem_range]; omega), sum_range_succ, sum_eq_zero]
  · simp
  · intro j hj
    have hj : j < n := by simpa using hj
    rw [← mul_sum]
    refine mul_eq_zero_of_right _ ?_
    have h2 := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) (j := n - j - 1) (n := n - j)
      (by omega)) 1
    rw [fwdDiff_iter_eq_sum_shift] at h2
    refine Eq.trans (sum_congr rfl fun k hk ↦ ?_) h2
    have hk : k ≤ n - j := by simpa [Nat.lt_succ_iff] using hk
    rw [zsmul_eq_mul]
    congr 1
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · rw [← pow_add, show k - 1 + (n - j - k) = n - j - 1 by omega]
      simp [add_comm]

/-- **An instance of Abel's binomial identity**: the sum over `k` of
`C(n, k) (k + 1)^k (n - k + 1)^{n - k - 1}` is `(n + 2)^n`. -/
theorem sum_choose_mul_pow_mul_pow (n : ℕ) : ∑ k ∈ range (n + 1),
    (n.choose k : ℝ) * ((k : ℝ) + 1) ^ k * ((n - k : ℕ) + 1 : ℝ) ^ (n - k - 1) =
      ((n : ℝ) + 2) ^ n := by
  rw [← abel_aux n, ← sum_range_reflect]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
  rw [show n + 1 - 1 - k = n - k by omega, Nat.choose_symm hk, Nat.sub_sub_self hk]
  ring

/-- The sum, over the subsets of a set with `n + 1` elements that contain a given element, of a
function of the number of elements. -/
theorem sum_powerset_filter_mem_card {α M : Type*} [DecidableEq α] [AddCommMonoid M] {S : Finset α}
    {j : α} (hj : j ∈ S) {n : ℕ} (hn : #S = n + 1) (F : ℕ → M) :
    ∑ T ∈ S.powerset with j ∈ T, F #T = ∑ k ∈ range (n + 1), n.choose k • F (k + 1) := by
  have hc : #(S.erase j) = n := by rw [card_erase_of_mem hj, hn]; rfl
  have := sum_powerset_apply_card (fun k ↦ F (k + 1)) (x := S.erase j)
  rw [hc] at this
  rw [← this]
  refine (sum_bij' (fun T _ ↦ insert j T) (fun T _ ↦ T.erase j) ?_ ?_ ?_ ?_ ?_).symm
  · intro T hT
    simp only [mem_powerset, mem_filter, mem_insert_self, and_true] at hT ⊢
    exact insert_subset hj (hT.trans (erase_subset _ _))
  · intro T hT
    simp only [mem_powerset, mem_filter] at hT ⊢
    exact erase_subset_erase _ hT.1
  · intro T hT
    exact erase_insert fun h ↦ by simpa using mem_powerset.1 hT h
  · intro T hT
    exact insert_erase (mem_filter.1 hT).2
  · intro T hT
    rw [card_insert_of_notMem fun h ↦ by simpa using mem_powerset.1 hT h]

/-- For numbers `a i` in `[-1, 1]`, the product of the `1 + a i` differs from `1` by at most `2^m`
times the sum of the `|a i|`, with `m` the number of factors. -/
theorem abs_prod_one_add_sub_one_le {ι : Type*} (T : Finset ι) {a : ι → ℝ} (ha : ∀ i, |a i| ≤ 1) :
    |∏ i ∈ T, (1 + a i) - 1| ≤ 2 ^ #T * ∑ i ∈ T, |a i| := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [prod_insert hi, sum_insert hi, card_insert_of_notMem hi]
    have h1 : |1 + a i| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith [ha i])
    have h2 : (1 : ℝ) ≤ 2 ^ (#T + 1) := one_le_pow₀ (by norm_num)
    calc |(1 + a i) * ∏ j ∈ T, (1 + a j) - 1|
        = |(1 + a i) * (∏ j ∈ T, (1 + a j) - 1) + a i| := by congr 1; ring
      _ ≤ |1 + a i| * |∏ j ∈ T, (1 + a j) - 1| + |a i| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 2 * (2 ^ #T * ∑ j ∈ T, |a j|) + 2 ^ (#T + 1) * |a i| := by
          gcongr
          exact le_mul_of_one_le_left (abs_nonneg _) h2
      _ = 2 ^ (#T + 1) * (|a i| + ∑ j ∈ T, |a j|) := by ring

/-- For numbers `a i` in `[-1, 0]`, the product of the `1 + a i` differs from `1` by at most the sum
of the `|a i|`. -/
theorem abs_prod_one_add_sub_one_le_sum {ι : Type*} (T : Finset ι) {a : ι → ℝ}
    (h1 : ∀ i, -1 ≤ a i) (h0 : ∀ i, a i ≤ 0) :
    |∏ i ∈ T, (1 + a i) - 1| ≤ ∑ i ∈ T, |a i| := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have h2 : |1 + a i| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h1 i, h0 i]
    calc |(1 + a i) * ∏ j ∈ T, (1 + a j) - 1|
        = |(1 + a i) * (∏ j ∈ T, (1 + a j) - 1) + a i| := by congr 1; ring
      _ ≤ |1 + a i| * |∏ j ∈ T, (1 + a j) - 1| + |a i| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 * (∑ j ∈ T, |a j|) + |a i| := by gcongr
      _ = |a i| + ∑ j ∈ T, |a j| := by ring

end ClusterExpansion

/-! ### Sums over graphs as functions of the weights -/

namespace SimpleGraph

variable {V : Type*} [Fintype V] {f g : Sym2 V → ℝ} {S : Finset V}

/-- The weight of a graph for the absolute values of the weights of the edges is the absolute value
of its weight. -/
theorem weight_abs (f : Sym2 V → ℝ) (G : SimpleGraph V) :
    G.weight (fun e ↦ |f e|) = |G.weight f| := by
  rw [weight, weight, abs_prod]

/-- The absolute value of the sum over the connected graphs is at most the sum for the absolute
values of the weights. -/
theorem abs_connSum_le (f : Sym2 V → ℝ) (S : Finset V) :
    |connSum f S| ≤ connSum (fun e ↦ |f e|) S := by
  simp only [connSum, weight_abs]
  exact abs_sum_le_sum_abs _ _

/-- The sum over the connected graphs is nonnegative for nonnegative weights. -/
theorem connSum_abs_nonneg (f : Sym2 V → ℝ) (S : Finset V) : 0 ≤ connSum (fun e ↦ |f e|) S :=
  (abs_nonneg _).trans (abs_connSum_le f S)

/-- The sum over the connected graphs is measurable when the weights of the edges are. -/
theorem measurable_connSum {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Sym2 V → ℝ}
    (hf : ∀ e, Measurable fun ω ↦ f ω e) (S : Finset V) : Measurable fun ω ↦ connSum (f ω) S := by
  unfold connSum weight
  exact Finset.measurable_sum _ fun G _ ↦ Finset.measurable_prod _ fun e _ ↦ hf e

variable [DecidableEq V]

/-- The absolute value of the sum over the two-connected graphs is at most the sum over the
connected graphs for the absolute values of the weights. -/
theorem abs_twoConnSum_le (f : Sym2 V → ℝ) (S : Finset V) :
    |twoConnSum f S| ≤ connSum (fun e ↦ |f e|) S := by
  classical
  simp only [connSum, twoConnSum, weight_abs]
  refine (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum_of_subset_of_nonneg (fun G hG ↦ ?_) fun _ _ _ ↦ abs_nonneg _)
  simp only [mem_filter, mem_univ, true_and] at hG ⊢
  exact hG.2.1

/-- The sum over the two-connected graphs is measurable when the weights of the edges are. -/
theorem measurable_twoConnSum {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Sym2 V → ℝ}
    (hf : ∀ e, Measurable fun ω ↦ f ω e) (S : Finset V) :
    Measurable fun ω ↦ twoConnSum (f ω) S := by
  unfold twoConnSum weight
  exact Finset.measurable_sum _ fun G _ ↦ Finset.measurable_prod _ fun e _ ↦ hf e

omit [Fintype V] in
/-- The product over the pairs of points is measurable when the weights of the pairs are. -/
theorem measurable_pairProd {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Sym2 V → ℝ}
    (hf : ∀ e, Measurable fun ω ↦ f ω e) (S : Finset V) : Measurable fun ω ↦ pairProd (f ω) S := by
  unfold pairProd
  exact Finset.measurable_prod _ fun e _ ↦ (hf e).const_add 1

omit [Fintype V] [DecidableEq V] in
private theorem map_subtype (S : Finset V) :
    (univ : Finset S).map (Function.Embedding.subtype (· ∈ S)) = S := by
  ext i; simp

omit [Fintype V] [DecidableEq V] in
private theorem comp_map_subtype_congr (h : ∀ i ∈ S, ∀ j ∈ S, f s(i, j) = g s(i, j)) :
    (fun e : Sym2 S ↦ f (e.map (Function.Embedding.subtype (· ∈ S)))) =
      fun e ↦ g (e.map (Function.Embedding.subtype (· ∈ S))) := by
  ext e
  induction e using Sym2.ind with
  | h i j => exact h i i.property j j.property

omit [DecidableEq V] in
/-- The sum over the connected graphs on `S` depends only on the weights of the pairs of points of
`S`. -/
theorem connSum_congr (h : ∀ i ∈ S, ∀ j ∈ S, f s(i, j) = g s(i, j)) :
    connSum f S = connSum g S := by
  rw [← map_subtype S, connSum_map, connSum_map, comp_map_subtype_congr h]

/-- The sum over the two-connected graphs on `S` depends only on the weights of the pairs of points
of `S`. -/
theorem twoConnSum_congr (h : ∀ i ∈ S, ∀ j ∈ S, f s(i, j) = g s(i, j)) :
    twoConnSum f S = twoConnSum g S := by
  rw [← map_subtype S, twoConnSum_map, twoConnSum_map, comp_map_subtype_congr h]

omit [Fintype V] in
/-- The product over the pairs of points of `S` depends only on the weights of these pairs. -/
theorem pairProd_congr (h : ∀ i ∈ S, ∀ j ∈ S, f s(i, j) = g s(i, j)) :
    pairProd f S = pairProd g S := by
  rw [← map_subtype S, pairProd_map, pairProd_map, comp_map_subtype_congr h]

end SimpleGraph

namespace RepulsiveInteraction

open ClusterExpansion SimpleGraph

variable {V X : Type*} [AddCommGroup X] [MeasurableSpace X] (h : RepulsiveInteraction X)

/-- The absolute value of Mayer's function is at most `1`. -/
theorem abs_le_one (x : X) : |h x| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [h.neg_one_le x, h.nonpos x]

/-- The weight of the image of an edge is the weight of the edge for the positions of the images. -/
theorem edge_map {W : Type*} (x : V → X) (φ : W → V) (e : Sym2 W) :
    h.edge x (e.map φ) = h.edge (x ∘ φ) e := by
  induction e using Sym2.ind with
  | h i j => rfl

/-- The weights are unchanged when all the points are translated. -/
theorem edge_const_add (a : X) (x : V → X) : (h.edge fun i ↦ a + x i) = h.edge x := by
  ext e
  induction e using Sym2.ind with
  | h i j => simp

/-- The weight of an edge depends only on the positions of its two ends. -/
theorem edge_congr {x y : V → X} {S : Set V} (hxy : ∀ i ∈ S, x i = y i) {i j : V} (hi : i ∈ S)
    (hj : j ∈ S) : h.edge x s(i, j) = h.edge y s(i, j) := by
  rw [edge_mk, edge_mk, hxy i hi, hxy j hj]

/-- The weight of the edge from a point `o` at the origin to `i`. -/
theorem edge_root {x : V → X} {o : V} (ho : x o = 0) (i : V) : h.edge x s(o, i) = h (x i) := by
  rw [edge_mk, ho, zero_sub, h.map_neg]

/-- The weight of an edge has absolute value at most `1`. -/
theorem abs_edge_le_one (x : V → X) (e : Sym2 V) : |h.edge x e| ≤ 1 := by
  induction e using Sym2.ind with
  | h i j => exact h.abs_le_one _

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- The sum over the connected graphs on `S` depends only on the positions of the points of `S`. -/
theorem dependsOn_connSum (S : Finset V) :
    DependsOn (fun x : V → X ↦ connSum (h.edge x) S) ↑S := fun _ _ hxy ↦
  connSum_congr fun _ hi _ hj ↦ h.edge_congr hxy hi hj

omit [DecidableEq V] in
/-- The sum over the connected graphs on `S`, for the absolute values of the weights, depends only
on the positions of the points of `S`. -/
theorem dependsOn_connSum_abs (S : Finset V) :
    DependsOn (fun x : V → X ↦ connSum (fun e ↦ |h.edge x e|) S) ↑S := fun _ _ hxy ↦
  connSum_congr fun _ hi _ hj ↦ congrArg _ (h.edge_congr hxy hi hj)

/-- The sum over the two-connected graphs on `S` depends only on the positions of the points of `S`.
-/
theorem dependsOn_twoConnSum (S : Finset V) :
    DependsOn (fun x : V → X ↦ twoConnSum (h.edge x) S) ↑S := fun _ _ hxy ↦
  twoConnSum_congr fun _ hi _ hj ↦ h.edge_congr hxy hi hj

omit [Fintype V] in
/-- The product over the pairs of points of `S` depends only on the positions of the points of `S`.
-/
theorem dependsOn_pairProd (S : Finset V) :
    DependsOn (fun x : V → X ↦ pairProd (h.edge x) S) ↑S := fun _ _ hxy ↦
  pairProd_congr fun _ hi _ hj ↦ h.edge_congr hxy hi hj

variable [MeasurableAdd₂ X] [MeasurableNeg X]

omit [Fintype V] [DecidableEq V] in
/-- The weight of an edge is a measurable function of the positions. -/
@[fun_prop] theorem measurable_edge (e : Sym2 V) : Measurable fun x : V → X ↦ h.edge x e := by
  induction e using Sym2.ind with
  | h i j =>
    simp only [edge_mk, sub_eq_add_neg]
    fun_prop

variable {S T : Finset V} {o : V}

omit [MeasurableAdd₂ X] [MeasurableNeg X] in
/-- The integral of `|h|` is nonnegative. -/
private theorem strength_nonneg (μ : Measure X) : 0 ≤ h.strength μ :=
  integral_nonneg fun _ ↦ abs_nonneg _

variable (μ : Measure X)

omit [MeasurableAdd₂ X] [MeasurableNeg X] in
private theorem isProbabilityMeasure_posMeasure_empty :
    IsProbabilityMeasure (posMeasure μ (∅ : Finset V)) := by
  simp only [posMeasure, notMem_empty, ite_false]
  infer_instance

variable [SigmaFinite μ] [μ.IsAddLeftInvariant]

/-- The sum over the connected graphs on `T`, times the sum over the nonempty sets of edges from the
root `o` to `T`, is integrable when the first factor is integrable with any one point of `T` fixed.
-/
private theorem integrable_branch_aux (hh : Integrable h μ) (ho : o ∉ T)
    (hT : ∀ i ∈ T, Integrable (fun x : V → X ↦ connSum (fun e ↦ |h.edge x e|) T)
      (posMeasure μ (T.erase i))) :
    Integrable (fun x : V → X ↦ connSum (fun e ↦ |h.edge x e|) T *
      (∏ i ∈ T, (1 + |h.edge x s(o, i)|) - 1)) (posMeasure μ T) := by
  have hm : Measurable fun x : V → X ↦ connSum (fun e ↦ |h.edge x e|) T :=
    measurable_connSum (fun e ↦ (h.measurable_edge e).abs) T
  have hi : ∀ i ∈ T, Integrable (fun x : V → X ↦ |h (x i)| *
      connSum (fun e ↦ |h.edge x e|) T) (posMeasure μ T) := fun i hi ↦
    integrable_eval_mul μ hi h.measurable.abs hm (h.dependsOn_connSum_abs T)
      (fun a x ↦ by rw [h.edge_const_add]) hh.abs (hT i hi)
  refine ((integrable_finsetSum T hi).const_mul (2 ^ #T)).mono' (by fun_prop) ?_
  refine ae_posMeasure μ (measurableSet_le (by fun_prop) (by fun_prop)) fun x hx ↦ ?_
  simp only [h.edge_root (hx o ho)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (connSum_abs_nonneg _ _), ← sum_mul, ← mul_assoc,
    mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (connSum_abs_nonneg _ _)
  simpa using abs_prod_one_add_sub_one_le T (a := fun i ↦ |h (x i)|)
    fun i ↦ by simpa using h.abs_le_one (x i)

private theorem integrable_connSum_abs_aux (hh : Integrable h μ) (n : ℕ) :
    ∀ (S : Finset V) (o : V), o ∉ S → #S = n →
      Integrable (fun x : V → X ↦ connSum (fun e ↦ |h.edge x e|) (insert o S))
        (posMeasure μ S) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S o ho hn
    rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · have : IsProbabilityMeasure (posMeasure μ (∅ : Finset V)) :=
        isProbabilityMeasure_posMeasure_empty μ
      simp
    simp only [connSum_insert _ ho hj]
    refine integrable_finsetSum _ fun T hT ↦ ?_
    obtain ⟨hTS, hjT⟩ : T ⊆ S ∧ j ∈ T := by simpa using hT
    have hoT : o ∉ T := fun h' ↦ ho (hTS h')
    have hS : S = T ∪ S \ T := (union_sdiff_of_subset hTS).symm
    have h1 : Integrable (fun x : V → X ↦ connSum (fun e ↦ |h.edge x e|) T *
        (∏ i ∈ T, (1 + |h.edge x s(o, i)|) - 1)) (posMeasure μ T) := by
      refine h.integrable_branch_aux μ hh hoT fun i hi ↦ ?_
      have := ih #(T.erase i) (hn ▸ (card_erase_lt_of_mem hi).trans_le (card_le_card hTS))
        (T.erase i) i (notMem_erase i T) rfl
      rwa [insert_erase hi] at this
    have h2 := ih #(S \ T) (hn ▸ card_lt_card (sdiff_ssubset hTS ⟨j, hjT⟩)) (S \ T) o
      (fun h' ↦ ho (sdiff_subset h')) rfl
    have h3 := integrable_mul_of_disjoint μ ?_ ?_ disjoint_sdiff ?_ ?_ h1 h2
    · rwa [← hS] at h3
    · have := measurable_connSum (fun e ↦ (h.measurable_edge (V := V) e).abs) T
      fun_prop
    · exact measurable_connSum (fun e ↦ (h.measurable_edge e).abs) _
    · intro x y hxy
      have hT' : ∀ i ∈ insert o T, x i = y i := fun i hi ↦ hxy i fun hi' ↦ by
        rcases mem_insert.1 hi with rfl | hi
        · exact ho (mem_sdiff.1 hi').1
        · exact (mem_sdiff.1 hi').2 hi
      dsimp only
      congr 1
      · exact h.dependsOn_connSum_abs T fun i hi ↦ hT' i (mem_insert_of_mem hi)
      · congr 1
        refine prod_congr rfl fun i hi ↦ ?_
        rw [h.edge_congr (S := ↑(insert o T)) (fun i hi ↦ hT' i hi) (by simp) (by simp [hi])]
    · refine (h.dependsOn_connSum_abs _).mono fun i hi hi' ↦ ?_
      rcases mem_insert.1 hi with rfl | hi
      · exact hoT hi'
      · exact (mem_sdiff.1 hi).2 hi'

/-- The sum over the connected graphs on a root and `S`, with the weights `|h (x i - x j)|`, is
integrable over the positions of the points of `S`. -/
theorem integrable_connSum_abs (hh : Integrable h μ) (ho : o ∉ S) :
    Integrable (fun x : V → X ↦ connSum (fun e ↦ |h.edge x e|) (insert o S)) (posMeasure μ S) :=
  h.integrable_connSum_abs_aux μ hh _ S o ho rfl

/-- The sum over the connected graphs on a root and `S` is integrable over the positions of the
points of `S`. -/
theorem integrable_connSum (hh : Integrable h μ) (ho : o ∉ S) :
    Integrable (fun x : V → X ↦ connSum (h.edge x) (insert o S)) (posMeasure μ S) :=
  (h.integrable_connSum_abs μ hh ho).mono'
    (measurable_connSum h.measurable_edge _).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ abs_connSum_le _ _)

/-- The sum over the two-connected graphs on a root and `S` is integrable over the positions of the
points of `S`. -/
theorem integrable_twoConnSum (hh : Integrable h μ) (ho : o ∉ S) :
    Integrable (fun x : V → X ↦ twoConnSum (h.edge x) (insert o S)) (posMeasure μ S) :=
  (h.integrable_connSum_abs μ hh ho).mono'
    (measurable_twoConnSum h.measurable_edge _).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ abs_twoConnSum_le _ _)

/-- The weight of a branch at the root `o` with the points of `T`: the sum over the connected graphs
on `T`, times the sum over the nonempty sets of edges from `o` to `T`. -/
noncomputable def branch (o : V) (T : Finset V) (x : V → X) : ℝ :=
  connSum (h.edge x) T * (∏ i ∈ T, (1 + h.edge x s(o, i)) - 1)

omit [MeasurableAdd₂ X] [MeasurableNeg X] in
/-- The weight of a branch depends only on the positions of the root and of the points of the
branch. -/
theorem dependsOn_branch (o : V) (T : Finset V) :
    DependsOn (h.branch o T : (V → X) → ℝ) ↑(insert o T) := fun x y hxy ↦ by
  unfold branch
  congr 1
  · exact h.dependsOn_connSum T fun i hi ↦ hxy i (mem_insert_of_mem hi)
  · congr 1
    refine prod_congr rfl fun i hi ↦ ?_
    rw [h.edge_congr hxy (by simp) (by simp [mem_coe.1 hi])]

omit [DecidableEq V] in
/-- The weight of a branch is a measurable function of the positions. -/
@[fun_prop] theorem measurable_branch (o : V) (T : Finset V) :
    Measurable (h.branch o T : (V → X) → ℝ) := by
  have := measurable_connSum (h.measurable_edge (V := V)) T
  unfold branch
  fun_prop

omit [μ.IsAddLeftInvariant] in
private theorem abs_branch_le (ho : o ∉ T) : ∀ᵐ x ∂posMeasure μ T,
    |h.branch o T x| ≤ ∑ i ∈ T, |h (x i)| * |connSum (h.edge x) T| := by
  have := measurable_connSum (h.measurable_edge (V := V)) T
  refine ae_posMeasure μ (measurableSet_le (by fun_prop) (by fun_prop)) fun x hx ↦ ?_
  simp only [branch, h.edge_root (hx o ho)]
  rw [abs_mul, ← sum_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_prod_one_add_sub_one_le_sum T (fun i ↦ h.neg_one_le _)
    fun i ↦ h.nonpos _) (abs_nonneg _)

private theorem integrable_abs_mul_connSum (hh : Integrable h μ) {i : V} (hi : i ∈ T) :
    Integrable (fun x : V → X ↦ |h (x i)| * |connSum (h.edge x) T|) (posMeasure μ T) := by
  refine integrable_eval_mul μ (Ψ := fun x ↦ |connSum (h.edge x) T|) hi h.measurable.abs
    (measurable_connSum h.measurable_edge T).abs
    (fun x y hxy ↦ congrArg _ (h.dependsOn_connSum T hxy))
    (fun a x ↦ by rw [h.edge_const_add]) hh.abs ?_
  have := (h.integrable_connSum μ hh (notMem_erase i T)).abs
  rwa [insert_erase hi] at this

/-- The weight of a branch at `o` is integrable over the positions of its points. -/
theorem integrable_branch (hh : Integrable h μ) (ho : o ∉ T) :
    Integrable (h.branch o T) (posMeasure μ T) :=
  (integrable_finsetSum T fun _ hi ↦ h.integrable_abs_mul_connSum μ hh hi).mono'
    (h.measurable_branch o T).aestronglyMeasurable (h.abs_branch_le μ ho)

private theorem integral_abs_branch_le (hh : Integrable h μ) (ho : o ∉ T) :
    ∫ x, |h.branch o T x| ∂posMeasure μ T ≤ ∑ i ∈ T, h.strength μ *
      ∫ x : V → X, |connSum (h.edge x) (insert i (T.erase i))| ∂posMeasure μ (T.erase i) := by
  refine (integral_mono_ae (h.integrable_branch μ hh ho).abs
    (integrable_finsetSum T fun _ hi ↦ h.integrable_abs_mul_connSum μ hh hi)
    (h.abs_branch_le μ ho)).trans_eq ?_
  rw [integral_finsetSum _ fun _ hi ↦ h.integrable_abs_mul_connSum μ hh hi]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [insert_erase hi]
  exact integral_eval_mul μ (Ψ := fun x ↦ |connSum (h.edge x) T|) hi h.measurable.abs
    (measurable_connSum h.measurable_edge T).abs
    (fun x y hxy ↦ congrArg _ (h.dependsOn_connSum T hxy))
    (fun a x ↦ by rw [h.edge_const_add])

omit [MeasurableAdd₂ X] [MeasurableNeg X] in
/-- The weight of a branch at `o` with the points of `T` does not depend on the positions of the
other points of `S`. -/
theorem dependsOn_branch_compl (ho : o ∉ S) (T : Finset V) :
    DependsOn (h.branch o T : (V → X) → ℝ) (↑(S \ T))ᶜ :=
  (h.dependsOn_branch o T).mono fun i hi hi' ↦ by
    rcases mem_insert.1 hi with rfl | hi
    · exact ho (mem_sdiff.1 hi').1
    · exact (mem_sdiff.1 hi').2 hi

omit [MeasurableAdd₂ X] [MeasurableNeg X] in
/-- The sum over the connected graphs on `o` and the points of `S` outside `T` does not depend on
the positions of the points of `T`. -/
theorem dependsOn_connSum_insert_compl (ho : o ∉ S) (hTS : T ⊆ S) :
    DependsOn (fun x : V → X ↦ connSum (h.edge x) (insert o (S \ T))) (↑T)ᶜ :=
  (h.dependsOn_connSum _).mono fun i hi hi' ↦ by
    rcases mem_insert.1 hi with rfl | hi
    · exact ho (hTS hi')
    · exact (mem_sdiff.1 hi).2 hi'

private theorem integral_abs_connSum_insert_le_aux (hh : Integrable h μ) (n : ℕ) :
    ∀ (S : Finset V) (o : V), o ∉ S → #S = n →
      ∫ x : V → X, |connSum (h.edge x) (insert o S)| ∂posMeasure μ S ≤
        ((n : ℝ) + 1) ^ (n - 1) * h.strength μ ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S o ho hn
    rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · subst hn
      have : IsProbabilityMeasure (posMeasure μ (∅ : Finset V)) :=
        isProbabilityMeasure_posMeasure_empty μ
      simp
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := card_pos.2 ⟨j, hj⟩; omega⟩
    have hC := h.strength_nonneg μ
    set C := h.strength μ
    -- the terms of the recursion
    have hsum : ∀ x : V → X, connSum (h.edge x) (insert o S) = ∑ T ∈ S.powerset with j ∈ T,
        h.branch o T x * connSum (h.edge x) (insert o (S \ T)) := fun x ↦ connSum_insert _ ho hj
    have hmem : ∀ T ∈ S.powerset.filter (j ∈ ·), T ⊆ S ∧ j ∈ T := fun T hT ↦ by simpa using hT
    have hoT : ∀ T ⊆ S, o ∉ T := fun T hT h' ↦ ho (hT h')
    have hm : ∀ U : Finset V, Measurable fun x : V → X ↦ |connSum (h.edge x) U| := fun U ↦
      (measurable_connSum h.measurable_edge U).abs
    have hd1 : ∀ T, DependsOn (fun x ↦ |h.branch o T x|) (↑(S \ T))ᶜ := fun T x y hxy ↦
      congrArg _ (h.dependsOn_branch_compl ho T hxy)
    have hd2 : ∀ T ⊆ S, DependsOn (fun x : V → X ↦ |connSum (h.edge x) (insert o (S \ T))|)
        (↑T)ᶜ := fun T hT x y hxy ↦ congrArg _ (h.dependsOn_connSum_insert_compl ho hT hxy)
    have hint : ∀ T ∈ S.powerset.filter (j ∈ ·), Integrable (fun x ↦ |h.branch o T x| *
        |connSum (h.edge x) (insert o (S \ T))|) (posMeasure μ S) := fun T hT ↦ by
      obtain ⟨hTS, -⟩ := hmem T hT
      have := integrable_mul_of_disjoint μ (h.measurable_branch o T).abs (hm _) disjoint_sdiff
        (hd1 T) (hd2 T hTS) (h.integrable_branch μ hh (hoT T hTS)).abs
        (h.integrable_connSum μ hh (hoT _ sdiff_subset)).abs
      rwa [union_sdiff_of_subset hTS] at this
    let F : ℕ → ℝ := fun k ↦ (k : ℝ) * (C * ((((k - 1 : ℕ) : ℝ) + 1) ^ (k - 1 - 1) * C ^ (k - 1))) *
      ((((m + 1 - k : ℕ) : ℝ) + 1) ^ (m + 1 - k - 1) * C ^ (m + 1 - k))
    calc ∫ x : V → X, |connSum (h.edge x) (insert o S)| ∂posMeasure μ S
        ≤ ∫ x : V → X, ∑ T ∈ S.powerset with j ∈ T, |h.branch o T x| *
            |connSum (h.edge x) (insert o (S \ T))| ∂posMeasure μ S := by
          refine integral_mono (h.integrable_connSum μ hh ho).abs
            (integrable_finsetSum _ hint) fun x ↦ ?_
          simp only [hsum, ← abs_mul]
          exact abs_sum_le_sum_abs _ _
      _ = ∑ T ∈ S.powerset with j ∈ T, ∫ x : V → X, |h.branch o T x| *
            |connSum (h.edge x) (insert o (S \ T))| ∂posMeasure μ S := integral_finsetSum _ hint
      _ ≤ ∑ T ∈ S.powerset with j ∈ T, F #T := by
          refine sum_le_sum fun T hT ↦ ?_
          obtain ⟨hTS, hjT⟩ := hmem T hT
          have h1 := integral_mul_of_disjoint μ (h.measurable_branch o T).abs (hm _) disjoint_sdiff
            (hd1 T) (hd2 T hTS)
          rw [union_sdiff_of_subset hTS] at h1
          rw [h1]
          have hcard : #(S \ T) = m + 1 - #T := by rw [card_sdiff_of_subset hTS, hn]
          have h2 := ih #(S \ T) (hn ▸ card_lt_card (sdiff_ssubset hTS ⟨j, hjT⟩)) (S \ T) o
            (hoT _ sdiff_subset) rfl
          rw [hcard] at h2
          refine mul_le_mul ?_ h2 (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)
          refine (h.integral_abs_branch_le μ hh (hoT T hTS)).trans ?_
          rw [← nsmul_eq_mul, ← sum_const]
          refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ hC
          have h3 := ih #(T.erase i)
            (hn ▸ (card_erase_lt_of_mem hi).trans_le (card_le_card hTS)) (T.erase i) i
            (notMem_erase i T) rfl
          rwa [card_erase_of_mem hi] at h3
      _ = ∑ k ∈ range (m + 1), m.choose k • F (k + 1) := sum_powerset_filter_mem_card hj hn F
      _ = C ^ (m + 1) * ∑ k ∈ range (m + 1),
            (m.choose k : ℝ) * ((k : ℝ) + 1) ^ k * ((m - k : ℕ) + 1 : ℝ) ^ (m - k - 1) := by
          rw [mul_sum]
          refine sum_congr rfl fun k hk ↦ ?_
          have hk : k ≤ m := by simpa [Nat.lt_succ_iff] using hk
          have e1 : C ^ (m + 1) = C * C ^ k * C ^ (m - k) := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
          have e2 : ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (k - 1) = ((k : ℝ) + 1) ^ k := by
            rcases Nat.eq_zero_or_pos k with rfl | hk0
            · simp
            · rw [← pow_succ', Nat.sub_add_cancel hk0]
          simp only [F, nsmul_eq_mul, Nat.add_sub_cancel, Nat.add_sub_add_right, e1, ← e2]
          push_cast
          ring
      _ = (((m + 1 : ℕ) : ℝ) + 1) ^ (m + 1 - 1) * C ^ (m + 1) := by
          rw [sum_choose_mul_pow_mul_pow, Nat.add_sub_cancel, mul_comm]
          push_cast
          ring

/-- **The bound.** The integral of the absolute value of the sum over the connected graphs on a root
and the `n` points of `S`, over the positions of the points of `S`, is at most `(n + 1)^{n - 1} Cⁿ`,
with `C` the integral of `|h|`. -/
theorem integral_abs_connSum_insert_le (hh : Integrable h μ) (ho : o ∉ S) :
    ∫ x : V → X, |connSum (h.edge x) (insert o S)| ∂posMeasure μ S ≤
      ((#S : ℝ) + 1) ^ (#S - 1) * h.strength μ ^ #S :=
  h.integral_abs_connSum_insert_le_aux μ hh _ S o ho rfl

end RepulsiveInteraction
