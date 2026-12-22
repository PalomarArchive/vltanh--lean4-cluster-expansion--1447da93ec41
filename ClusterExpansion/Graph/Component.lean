module

public import ClusterExpansion.Graph.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Graphs and their connected components

The product of `1 + f e` over the pairs of points is the sum of the weights of all graphs. Splitting
off the component of a point expresses it by the sums over connected graphs, and splitting off the
component of a point after a root has been removed expresses the sum over the connected graphs by
sums over connected graphs on fewer points. -/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

/-! ### Weights -/

omit [DecidableEq V] in
@[simp]
theorem weight_bot (f : Sym2 V → R) : (⊥ : SimpleGraph V).weight f = 1 := by
  classical
  exact prod_eq_one fun e he ↦ by simp at he

omit [DecidableEq V] in
/-- The weight of the union of two graphs without a common edge is the product of their weights. -/
theorem weight_sup (f : Sym2 V → R) {G H : SimpleGraph V} (h : Disjoint G H) :
    (G ⊔ H).weight f = G.weight f * H.weight f := by
  classical
  unfold weight
  rw [← prod_union (disjoint_edgeFinset.2 h)]
  refine prod_congr ?_ fun _ _ ↦ rfl
  ext e
  simp

open scoped Classical in
/-- The product of `1 + f e` over a set `E` of pairs of different points is the sum of the weights
of the graphs with all edges in `E`. -/
theorem prod_one_add_eq_sum_weight (f : Sym2 V → R) {E : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    ∏ e ∈ E, (1 + f e) = ∑ G : SimpleGraph V with G.edgeSet ⊆ (E : Set (Sym2 V)), G.weight f := by
  have key (t : Finset (Sym2 V)) (ht : t ⊆ E) :
      (fromEdgeSet (t : Set (Sym2 V))).edgeSet = t := by
    rw [edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    exact fun e he hd ↦ hE e (ht he) hd
  rw [prod_one_add]
  refine sum_bij' (fun t _ ↦ fromEdgeSet (t : Set (Sym2 V))) (fun G _ ↦ G.edgeFinset) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [mem_powerset] at ht
    rw [mem_filter, key t ht, coe_subset]
    exact ⟨mem_univ _, ht⟩
  · intro G hG
    rw [mem_powerset, ← coe_subset, coe_edgeFinset]
    exact (mem_filter.1 hG).2
  · intro t ht
    rw [← coe_inj, coe_edgeFinset, key t (mem_powerset.1 ht)]
  · intro G _
    simp
  · intro t ht
    unfold weight
    refine prod_congr ?_ fun _ _ ↦ rfl
    rw [← coe_inj, coe_edgeFinset, key t (mem_powerset.1 ht)]

open scoped Classical in
/-- The product of `1 + f e` over the pairs of points of `S` is the sum of the weights of the graphs
on `S`. -/
theorem pairProd_eq_sum_weight (f : Sym2 V → R) (S : Finset V) :
    pairProd f S = ∑ G : SimpleGraph V with ∀ x y, G.Adj x y → x ∈ S, G.weight f := by
  unfold pairProd
  rw [prod_one_add_eq_sum_weight f fun e he ↦ (mem_filter.1 he).2]
  refine sum_congr (filter_congr fun G _ ↦ ?_) fun _ _ ↦ rfl
  constructor
  · intro h x y hxy
    have := h (G.mem_edgeSet.2 hxy)
    simp only [coe_filter, Set.mem_ofPred_eq, mk_mem_sym2_iff] at this
    exact this.1.1
  · intro h e
    induction e with | _ x y
    intro hxy
    rw [mem_edgeSet] at hxy
    simpa using ⟨⟨h x y hxy, h y x hxy.symm⟩, hxy.ne⟩

omit [DecidableEq V] in
@[simp]
theorem connSum_empty (f : Sym2 V → R) : connSum f ∅ = 0 := by
  simp [connSum, IsConnectedOn]

omit [DecidableEq V] in
@[simp]
theorem connSum_singleton (f : Sym2 V → R) (i : V) : connSum f {i} = 1 := by
  classical
  have h (G : SimpleGraph V) : G.IsConnectedOn {i} ↔ G = ⊥ := by
    constructor
    · rintro ⟨h, -, -⟩
      ext x y
      simp only [bot_adj, iff_false]
      intro hxy
      have hx := mem_singleton.1 (h hxy)
      have hy := mem_singleton.1 (h hxy.symm)
      exact hxy.ne (hx.trans hy.symm)
    · rintro rfl
      simp [IsConnectedOn]
  simp [connSum, h, sum_filter]

/-! ### The part of a graph on a set of points, and the component of a point -/

/-- The graph of the edges of `G` that join points of `S`. -/
private def on (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ S ∧ y ∈ S
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩

omit [Fintype V] [DecidableEq V] in
private theorem on_adj {G : SimpleGraph V} {S : Finset V} {x y : V} :
    (G.on S).Adj x y ↔ G.Adj x y ∧ x ∈ S ∧ y ∈ S := Iff.rfl

open scoped Classical in
/-- The points of `S` that `G` joins to `i` by a path in `S`. -/
private noncomputable def comp (G : SimpleGraph V) (S : Finset V) (i : V) : Finset V :=
  {x ∈ S | (G.on S).Reachable i x}

omit [Fintype V] [DecidableEq V] in
private theorem mem_comp {G : SimpleGraph V} {S : Finset V} {i x : V} :
    x ∈ G.comp S i ↔ x ∈ S ∧ (G.on S).Reachable i x := by
  simp [comp]

omit [Fintype V] [DecidableEq V] in
private theorem comp_subset {G : SimpleGraph V} {S : Finset V} {i : V} : G.comp S i ⊆ S :=
  fun _ hx ↦ (mem_comp.1 hx).1

omit [Fintype V] [DecidableEq V] in
private theorem self_mem_comp {G : SimpleGraph V} {S : Finset V} {i : V} (hi : i ∈ S) :
    i ∈ G.comp S i := mem_comp.2 ⟨hi, .rfl⟩

omit [Fintype V] [DecidableEq V] in
private theorem mem_comp_of_adj {G : SimpleGraph V} {S : Finset V} {i x y : V}
    (hx : x ∈ G.comp S i) (hy : y ∈ S) (h : G.Adj x y) : y ∈ G.comp S i := by
  rw [mem_comp] at hx ⊢
  exact ⟨hy, hx.2.trans (Adj.reachable (on_adj.2 ⟨h, hx.1, hy⟩))⟩

omit [Fintype V] [DecidableEq V] in
private theorem isConnectedOn_comp {G : SimpleGraph V} {S : Finset V} {i : V} (hi : i ∈ S) :
    (G.on (G.comp S i)).IsConnectedOn (G.comp S i) := by
  have key {x : V} (hx : (G.on S).Reachable i x) : (G.on (G.comp S i)).Reachable i x := by
    rw [reachable_iff_reflTransGen] at hx
    induction hx with
    | refl => exact .rfl
    | tail hb hbc ih =>
      refine ih.trans (Adj.reachable (on_adj.2 ⟨hbc.1, ?_, ?_⟩))
      · exact mem_comp.2 ⟨hbc.2.1, (reachable_iff_reflTransGen _ _).2 hb⟩
      · exact mem_comp.2 ⟨hbc.2.2, (reachable_iff_reflTransGen _ _).2 (hb.tail hbc)⟩
  refine ⟨fun x y h ↦ h.2.1, ⟨i, self_mem_comp hi⟩, fun x hx y hy ↦ ?_⟩
  exact (key (mem_comp.1 hx).2).symm.trans (key (mem_comp.1 hy).2)

omit [Fintype V] [DecidableEq V] in
private theorem disjoint_of_adj {G H : SimpleGraph V} (h : ∀ x y, G.Adj x y → ¬ H.Adj x y) :
    Disjoint G H := by
  rw [disjoint_iff]
  ext x y
  simpa using h x y

omit [Fintype V] in
/-- A graph on `S` is the union of its parts on the component of `i` and on the other points. -/
private theorem on_comp_sup {G : SimpleGraph V} {S : Finset V} {i : V}
    (hG : ∀ x y, G.Adj x y → x ∈ S) : G.on (G.comp S i) ⊔ G.on (S \ G.comp S i) = G := by
  ext x y
  simp only [sup_adj, on_adj, mem_sdiff]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    have hx := hG _ _ h
    have hy := hG _ _ h.symm
    have h1 : x ∈ G.comp S i → y ∈ G.comp S i := fun hx ↦ mem_comp_of_adj hx hy h
    have h2 : y ∈ G.comp S i → x ∈ G.comp S i := fun hy ↦ mem_comp_of_adj hy hx h.symm
    tauto

omit [Fintype V] [DecidableEq V] in
private theorem comp_eq {G H : SimpleGraph V} {S T : Finset V} {i : V} (hH : H.IsConnectedOn T)
    (hi : i ∈ T) (hTS : T ⊆ S) (hle : H ≤ G) (hT : ∀ x ∈ T, ∀ y ∈ S, G.Adj x y → y ∈ T) :
    G.comp S i = T := by
  ext x
  rw [mem_comp]
  constructor
  · rintro ⟨-, h⟩
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact hi
    | tail _ hbc ih => exact hT _ ih _ hbc.2.2 hbc.1
  · intro hx
    refine ⟨hTS hx, (hH.2.2 i hi x hx).mono fun a b hab ↦ ?_⟩
    exact on_adj.2 ⟨hle hab, hTS (hH.1 hab), hTS (hH.1 hab.symm)⟩

/-- **Splitting off a component.** For a point `i` of `S`, a graph on `S` is a connected graph on
the component `T` of `i` and a graph on the other points. -/
theorem pairProd_eq_sum_connSum_mul (f : Sym2 V → R) {S : Finset V} {i : V} (hi : i ∈ S) :
    pairProd f S = ∑ T ∈ S.powerset with i ∈ T, connSum f T * pairProd f (S \ T) := by
  classical
  rw [pairProd_eq_sum_weight, ← sum_fiberwise_of_maps_to (t := {T ∈ S.powerset | i ∈ T})
    (g := fun G ↦ G.comp S i)
    fun G _ ↦ mem_filter.2 ⟨mem_powerset.2 comp_subset, self_mem_comp hi⟩]
  refine sum_congr rfl fun T hT ↦ ?_
  obtain ⟨hTS, hiT⟩ : T ⊆ S ∧ i ∈ T := by simpa using hT
  rw [pairProd_eq_sum_weight, connSum, sum_mul_sum, ← sum_product']
  refine sum_bij' (fun G _ ↦ (G.on T, G.on (S \ T))) (fun p _ ↦ p.1 ⊔ p.2) ?_ ?_ ?_ ?_ ?_
  · intro G hG
    simp only [mem_filter, mem_univ, true_and, mem_product] at hG ⊢
    obtain ⟨-, rfl⟩ := hG
    exact ⟨isConnectedOn_comp hi, fun x y h ↦ h.2.1⟩
  · rintro ⟨H, K⟩ hp
    simp only [mem_filter, mem_univ, true_and, mem_product] at hp ⊢
    obtain ⟨hH, hK⟩ := hp
    refine ⟨?_, comp_eq hH hiT hTS le_sup_left ?_⟩
    · rintro x y (h | h)
      · exact hTS (hH.1 h)
      · exact (mem_sdiff.1 (hK _ _ h)).1
    · rintro x hx y - (h | h)
      · exact hH.1 h.symm
      · exact absurd hx (mem_sdiff.1 (hK _ _ h)).2
  · intro G hG
    simp only [mem_filter, mem_univ, true_and] at hG
    obtain ⟨hG, rfl⟩ := hG
    exact on_comp_sup hG
  · rintro ⟨H, K⟩ hp
    simp only [mem_filter, mem_univ, true_and, mem_product] at hp
    obtain ⟨hH, hK⟩ := hp
    have hH' {x y : V} (h : H.Adj x y) : x ∈ T ∧ y ∈ T := ⟨hH.1 h, hH.1 h.symm⟩
    have hK' {x y : V} (h : K.Adj x y) : (x ∈ S ∧ x ∉ T) ∧ y ∈ S ∧ y ∉ T :=
      ⟨mem_sdiff.1 (hK _ _ h), mem_sdiff.1 (hK _ _ h.symm)⟩
    refine Prod.ext ?_ ?_ <;> ext x y <;> simp only [sup_adj, on_adj, mem_sdiff] <;>
      have h1 := @hH' x y <;> have h2 := @hK' x y <;> tauto
  · intro G hG
    simp only [mem_filter, mem_univ, true_and] at hG
    obtain ⟨hG, rfl⟩ := hG
    rw [← weight_sup, on_comp_sup hG]
    exact disjoint_of_adj fun x y h h' ↦ (mem_sdiff.1 h'.2.1).2 h.2.1

/-! ### Splitting off a branch at a root -/

/-- The graph of the edges of `G` that join `o` to the points of `T`. -/
private def star (G : SimpleGraph V) (o : V) (T : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x = o ∧ y ∈ T ∨ y = o ∧ x ∈ T)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩

omit [Fintype V] [DecidableEq V] in
private theorem star_adj {G : SimpleGraph V} {o : V} {T : Finset V} {x y : V} :
    (G.star o T).Adj x y ↔ G.Adj x y ∧ (x = o ∧ y ∈ T ∨ y = o ∧ x ∈ T) := Iff.rfl

open scoped Classical in
/-- The product of `1 + f s(o, i)` over the points `i` of `T`, less `1`, is the sum of the weights
of the nonempty sets of edges from `o` to `T`. -/
private theorem prod_star_sub_one (f : Sym2 V → R) {T : Finset V} {o : V} (ho : o ∉ T) :
    ∏ i ∈ T, (1 + f s(o, i)) - 1 = ∑ E : SimpleGraph V with
      (∀ x y, E.Adj x y → x = o ∧ y ∈ T ∨ y = o ∧ x ∈ T) ∧ E ≠ ⊥, E.weight f := by
  have h1 : ∏ i ∈ T, (1 + f s(o, i)) = ∏ e ∈ T.image (fun i ↦ s(o, i)), (1 + f e) := by
    rw [prod_image]
    intro x _ y _ h
    rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h, h'⟩
    · exact h
    · exact h'.trans h
  have h2 (e) (he : e ∈ T.image (fun i ↦ s(o, i))) : ¬ e.IsDiag := by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 he
    rw [Sym2.mk_isDiag_iff]
    rintro rfl
    exact ho hi
  have h3 (E : SimpleGraph V) : E.edgeSet ⊆ (T.image (fun i ↦ s(o, i)) : Set (Sym2 V)) ↔
      ∀ x y, E.Adj x y → x = o ∧ y ∈ T ∨ y = o ∧ x ∈ T := by
    rw [Set.subset_def, Sym2.forall]
    refine forall₂_congr fun x y ↦ ?_
    rw [mem_edgeSet]
    refine imp_congr_right fun _ ↦ ?_
    simp only [coe_image, Set.mem_image, mem_coe, Sym2.eq_iff]
    constructor
    · rintro ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact .inl ⟨rfl, hi⟩
      · exact .inr ⟨rfl, hi⟩
    · rintro (⟨rfl, hi⟩ | ⟨rfl, hi⟩)
      · exact ⟨y, hi, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨x, hi, .inr ⟨rfl, rfl⟩⟩
  rw [h1, prod_one_add_eq_sum_weight f h2, filter_congr fun E _ ↦ h3 E, ← filter_filter,
    ← sum_filter_add_sum_filter_not _ (· ≠ (⊥ : SimpleGraph V)), add_sub_assoc, add_eq_left,
    sub_eq_zero]
  rw [sum_eq_single (⊥ : SimpleGraph V), weight_bot]
  · intro E hE hE'
    exact absurd hE' (mem_filter.1 hE).2
  · intro h
    simp at h

omit [Fintype V] in
private theorem notMem_of_mem_insert_sdiff {S T : Finset V} {o x : V} (ho : o ∉ T)
    (hx : x ∈ insert o (S \ T)) : x ∉ T := by
  rcases mem_insert.1 hx with rfl | hx
  · exact ho
  · exact (mem_sdiff.1 hx).2

omit [Fintype V] in
/-- A graph on `insert o S` is the union of its part on the component `T` of `j` after the
removal of `o`, its edges from `o` to `T`, and its part on `o` and the points outside `T`. -/
private theorem on_comp_sup_star_sup {G : SimpleGraph V} {S : Finset V} {o j : V}
    (hG : ∀ x y, G.Adj x y → x ∈ insert o S) :
    G.on (G.comp S j) ⊔ G.star o (G.comp S j) ⊔ G.on (insert o (S \ G.comp S j)) = G := by
  ext x y
  simp only [sup_adj, on_adj, star_adj, mem_insert, mem_sdiff]
  constructor
  · rintro ((h | h) | h) <;> exact h.1
  · intro h
    have hx := mem_insert.1 (hG _ _ h)
    have hy := mem_insert.1 (hG _ _ h.symm)
    have h1 : x ∈ G.comp S j → y ∈ S → y ∈ G.comp S j := fun hx hy ↦ mem_comp_of_adj hx hy h
    have h2 : y ∈ G.comp S j → x ∈ S → x ∈ G.comp S j := fun hy hx ↦ mem_comp_of_adj hy hx h.symm
    tauto

omit [Fintype V] in
/-- In a graph that connects `insert o S`, an edge joins `o` to the component of `j` after the
removal of `o`. -/
private theorem star_comp_ne_bot {G : SimpleGraph V} {S : Finset V} {o j : V} (ho : o ∉ S)
    (hj : j ∈ S) (hG : G.IsConnectedOn (insert o S)) : G.star o (G.comp S j) ≠ ⊥ := by
  intro hbot
  have key {x : V} (hx : G.Reachable j x) : x ∈ G.comp S j := by
    rw [reachable_iff_reflTransGen] at hx
    induction hx with
    | refl => exact self_mem_comp hj
    | @tail b c _ hbc ih =>
      rcases mem_insert.1 (hG.1 hbc.symm) with rfl | hc
      · have : (G.star c (G.comp S j)).Adj b c := star_adj.2 ⟨hbc, .inr ⟨rfl, ih⟩⟩
        rw [hbot] at this
        exact this.elim
      · exact mem_comp_of_adj ih hc hbc
  exact ho (comp_subset (key (hG.2.2 j (mem_insert_of_mem hj) o (mem_insert_self o S))))

omit [Fintype V] in
/-- A graph that connects `insert o S` connects `o` with the points outside the component of `j`
after the removal of `o`. -/
private theorem isConnectedOn_insert_sdiff_comp {G : SimpleGraph V} {S : Finset V} {o j : V}
    (hG : G.IsConnectedOn (insert o S)) :
    (G.on (insert o (S \ G.comp S j))).IsConnectedOn (insert o (S \ G.comp S j)) := by
  have key {x : V} (hx : G.Reachable x o) (hxT : x ∈ insert o (S \ G.comp S j)) :
      (G.on (insert o (S \ G.comp S j))).Reachable x o := by
    rw [reachable_iff_reflTransGen] at hx
    induction hx using Relation.ReflTransGen.head_induction_on with
    | refl => exact .rfl
    | @head x y hxy _ ih =>
      rcases mem_insert.1 hxT with rfl | hx
      · exact .rfl
      · have hy : y ∈ insert o (S \ G.comp S j) := by
          rcases mem_insert.1 (hG.1 hxy.symm) with rfl | hy
          · exact mem_insert_self _ _
          · refine mem_insert_of_mem (mem_sdiff.2 ⟨hy, fun hyT ↦ (mem_sdiff.1 hx).2 ?_⟩)
            exact mem_comp_of_adj hyT (mem_sdiff.1 hx).1 hxy.symm
        exact (Adj.reachable (on_adj.2 ⟨hxy, hxT, hy⟩)).trans (ih hy)
  have hsub : insert o (S \ G.comp S j) ⊆ insert o S := insert_subset_insert _ sdiff_subset
  refine ⟨fun x y h ↦ h.2.1, insert_nonempty _ _, fun x hx y hy ↦ ?_⟩
  have ho := mem_insert_self o S
  exact (key (hG.2.2 x (hsub hx) o ho) hx).trans (key (hG.2.2 y (hsub hy) o ho) hy).symm

omit [Fintype V] in
/-- A connected graph on `T`, at least one edge from `o` to `T` and a connected graph on `o` and the
points of `S` outside `T` form a connected graph on `insert o S`. -/
private theorem isConnectedOn_sup_sup {H E K : SimpleGraph V} {S T : Finset V} {o : V} (hTS : T ⊆ S)
    (hH : H.IsConnectedOn T) (hE : ∀ x y, E.Adj x y → x = o ∧ y ∈ T ∨ y = o ∧ x ∈ T) (hE' : E ≠ ⊥)
    (hK : K.IsConnectedOn (insert o (S \ T))) : (H ⊔ E ⊔ K).IsConnectedOn (insert o S) := by
  obtain ⟨t, htT, ht⟩ : ∃ t ∈ T, E.Adj t o := by
    obtain ⟨x, y, hxy⟩ := ne_bot_iff_exists_adj.1 hE'
    rcases hE x y hxy with ⟨rfl, hy⟩ | ⟨rfl, hx⟩
    · exact ⟨y, hy, hxy.symm⟩
    · exact ⟨x, hx, hxy⟩
  have key {x : V} (hx : x ∈ insert o S) : (H ⊔ E ⊔ K).Reachable x o := by
    by_cases hxT : x ∈ T
    · refine ((hH.2.2 x hxT t htT).mono (le_sup_left.trans le_sup_left)).trans ?_
      exact Adj.reachable (.inl (.inr ht))
    · refine (hK.2.2 x ?_ o (mem_insert_self _ _)).mono le_sup_right
      rcases mem_insert.1 hx with rfl | hx
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_sdiff.2 ⟨hx, hxT⟩)
  refine ⟨?_, insert_nonempty _ _, fun x hx y hy ↦ (key hx).trans (key hy).symm⟩
  rintro x y ((h | h) | h)
  · exact mem_insert_of_mem (hTS (hH.1 h))
  · rcases hE _ _ h with ⟨rfl, -⟩ | ⟨-, hx⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (hTS hx)
  · exact insert_subset_insert _ sdiff_subset (hK.1 h)

/-- **Splitting off a branch at a root.** Let `o` be a point outside `S` and `j` a point of `S`. A
connected graph on `S` with the root `o` is a connected graph on the component `T` of `j` after the
removal of `o`, at least one edge from `o` to `T`, and a connected graph on `o` and the points
outside `T`. -/
theorem connSum_insert (f : Sym2 V → R) {S : Finset V} {o j : V} (ho : o ∉ S) (hj : j ∈ S) :
    connSum f (insert o S) = ∑ T ∈ S.powerset with j ∈ T,
      connSum f T * (∏ i ∈ T, (1 + f s(o, i)) - 1) * connSum f (insert o (S \ T)) := by
  classical
  rw [connSum, ← sum_fiberwise_of_maps_to (t := {T ∈ S.powerset | j ∈ T})
    (g := fun G ↦ G.comp S j)
    fun G _ ↦ mem_filter.2 ⟨mem_powerset.2 comp_subset, self_mem_comp hj⟩]
  refine sum_congr rfl fun T hT ↦ ?_
  obtain ⟨hTS, hjT⟩ : T ⊆ S ∧ j ∈ T := by simpa using hT
  have hoT : o ∉ T := fun h ↦ ho (hTS h)
  rw [prod_star_sub_one f hoT, connSum, connSum, sum_mul_sum, ← sum_product', sum_mul_sum,
    ← sum_product']
  refine sum_bij' (fun G _ ↦ ((G.on T, G.star o T), G.on (insert o (S \ T))))
    (fun p _ ↦ p.1.1 ⊔ p.1.2 ⊔ p.2) ?_ ?_ ?_ ?_ ?_
  · intro G hG
    simp only [mem_filter, mem_univ, true_and, mem_product] at hG ⊢
    obtain ⟨hG, rfl⟩ := hG
    exact ⟨⟨isConnectedOn_comp hj, fun x y h ↦ h.2, star_comp_ne_bot ho hj hG⟩,
      isConnectedOn_insert_sdiff_comp hG⟩
  · rintro ⟨⟨H, E⟩, K⟩ hp
    simp only [mem_filter, mem_univ, true_and, mem_product] at hp ⊢
    obtain ⟨⟨hH, hE, hE'⟩, hK⟩ := hp
    refine ⟨isConnectedOn_sup_sup hTS hH hE hE' hK,
      comp_eq hH hjT hTS (le_sup_left.trans le_sup_left) ?_⟩
    rintro x hx y hy ((h | h) | h)
    · exact hH.1 h.symm
    · rcases hE _ _ h with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact absurd hx hoT
      · exact absurd hy ho
    · rcases mem_insert.1 (hK.1 h) with rfl | hx'
      · exact absurd hx hoT
      · exact absurd hx (mem_sdiff.1 hx').2
  · intro G hG
    simp only [mem_filter, mem_univ, true_and] at hG
    obtain ⟨hG, rfl⟩ := hG
    exact on_comp_sup_star_sup fun x y h ↦ hG.1 h
  · rintro ⟨⟨H, E⟩, K⟩ hp
    simp only [mem_filter, mem_univ, true_and, mem_product] at hp
    obtain ⟨⟨hH, hE, -⟩, hK⟩ := hp
    have hH' {x y : V} (h : H.Adj x y) : x ∈ T ∧ y ∈ T ∧ x ≠ o ∧ y ≠ o :=
      ⟨hH.1 h, hH.1 h.symm, fun e ↦ hoT (e ▸ hH.1 h), fun e ↦ hoT (e ▸ hH.1 h.symm)⟩
    have hE'' {x y : V} (h : E.Adj x y) : x = o ∧ y ∈ T ∧ x ∉ T ∨ y = o ∧ x ∈ T ∧ y ∉ T := by
      rcases hE x y h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact .inl ⟨rfl, h, hoT⟩
      · exact .inr ⟨rfl, h, hoT⟩
    have hK' {x y : V} (h : K.Adj x y) :
        x ∈ insert o (S \ T) ∧ y ∈ insert o (S \ T) ∧ x ∉ T ∧ y ∉ T := by
      have hx := hK.1 h
      have hy := hK.1 h.symm
      exact ⟨hx, hy, notMem_of_mem_insert_sdiff hoT hx, notMem_of_mem_insert_sdiff hoT hy⟩
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> ext x y <;> simp only [sup_adj, on_adj, star_adj] <;>
      have h1 := @hH' x y <;> have h2 := @hE'' x y <;> have h3 := @hK' x y <;>
      have h4 := notMem_of_mem_insert_sdiff (S := S) (x := x) hoT <;>
      have h5 := notMem_of_mem_insert_sdiff (S := S) (x := y) hoT <;> tauto
  · intro G hG
    simp only [mem_filter, mem_univ, true_and] at hG
    obtain ⟨hG, rfl⟩ := hG
    have hoT : o ∉ G.comp S j := fun h ↦ ho (comp_subset h)
    rw [← weight_sup, ← weight_sup, on_comp_sup_star_sup fun x y h ↦ hG.1 h]
    · refine disjoint_of_adj ?_
      rintro x y (h | h) h'
      · exact notMem_of_mem_insert_sdiff hoT h'.2.1 h.2.1
      · rcases h.2 with ⟨-, hy⟩ | ⟨-, hx⟩
        · exact notMem_of_mem_insert_sdiff hoT h'.2.2 hy
        · exact notMem_of_mem_insert_sdiff hoT h'.2.1 hx
    · refine disjoint_of_adj fun x y h h' ↦ ?_
      rcases h'.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hoT h.2.1
      · exact hoT h.2.2

/-! ### Renaming the points -/

section Map

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [DecidableEq V] [DecidableEq W] in
private theorem weight_map (φ : V ↪ W) (f : Sym2 W → R) (G : SimpleGraph V) :
    (G.map φ).weight f = G.weight fun e ↦ f (e.map φ) := by
  classical
  have : (G.map φ).edgeFinset = G.edgeFinset.map φ.sym2Map := by
    rw [← coe_inj, coe_edgeFinset, edgeSet_map, coe_map, coe_edgeFinset]
  unfold weight
  trans ∏ e ∈ G.edgeFinset.map φ.sym2Map, f e
  · refine prod_congr ?_ fun _ _ ↦ rfl
    rw [← this]
    congr!
  · rw [prod_map]
    rfl

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
private theorem reachable_map {φ : V ↪ W} {G : SimpleGraph V} {x y : V} :
    (G.map φ).Reachable (φ x) (φ y) ↔ G.Reachable x y := by
  constructor
  · have key {z : W} (hz : (G.map φ).Reachable (φ x) z) : ∃ y, φ y = z ∧ G.Reachable x y := by
      rw [reachable_iff_reflTransGen] at hz
      induction hz with
      | refl => exact ⟨x, rfl, .rfl⟩
      | tail _ hbc ih =>
        obtain ⟨b, rfl, hb⟩ := ih
        obtain ⟨u, v, huv, hu, rfl⟩ := (map_adj φ G _ _).1 hbc
        obtain rfl := φ.injective hu
        exact ⟨v, rfl, hb.trans huv.reachable⟩
    intro h
    obtain ⟨y', hy', h⟩ := key h
    rwa [← φ.injective hy']
  · rintro ⟨p⟩
    exact ⟨p.map (Embedding.map φ G).toHom⟩

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
private theorem isConnectedOn_map {φ : V ↪ W} {G : SimpleGraph V} {S : Finset V} :
    (G.map φ).IsConnectedOn (S.map φ) ↔ G.IsConnectedOn S := by
  unfold IsConnectedOn
  refine and_congr ?_ (and_congr map_nonempty ?_)
  · constructor
    · intro h x y hxy
      exact (mem_map' φ).1 (h ((map_adj φ G _ _).2 ⟨x, y, hxy, rfl, rfl⟩))
    · intro h x y hxy
      obtain ⟨u, v, huv, rfl, rfl⟩ := (map_adj φ G _ _).1 hxy
      exact (mem_map' φ).2 (h huv)
  · simp [reachable_map]

omit [Fintype V] [Fintype W] in
private theorem isTwoConnectedOn_map {φ : V ↪ W} {G : SimpleGraph V} {S : Finset V} :
    (G.map φ).IsTwoConnectedOn (S.map φ) ↔ G.IsTwoConnectedOn S := by
  have h (v : V) : (G.map φ).deleteIncidenceSet (φ v) = (G.deleteIncidenceSet v).map φ := by
    ext x y
    simp only [deleteIncidenceSet_adj, map_adj]
    constructor
    · rintro ⟨⟨u, w, huw, rfl, rfl⟩, h1, h2⟩
      exact ⟨u, w, ⟨huw, fun e ↦ h1 (e ▸ rfl), fun e ↦ h2 (e ▸ rfl)⟩, rfl, rfl⟩
    · rintro ⟨u, w, ⟨huw, h1, h2⟩, rfl, rfl⟩
      exact ⟨⟨u, w, huw, rfl, rfl⟩, φ.injective.ne h1, φ.injective.ne h2⟩
  unfold IsTwoConnectedOn
  rw [card_map, isConnectedOn_map]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, h, ← map_erase,
    isConnectedOn_map]

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
/-- A graph on the images of the points of `S` is the image of a graph. -/
private theorem map_comap_of_adj {φ : V ↪ W} {G : SimpleGraph W} {S : Finset V}
    (hG : ∀ x y, G.Adj x y → x ∈ S.map φ) : (G.comap φ).map φ = G := by
  ext x y
  rw [map_adj]
  constructor
  · rintro ⟨u, v, huv, rfl, rfl⟩
    exact huv
  · intro h
    obtain ⟨u, -, rfl⟩ := mem_map.1 (hG _ _ h)
    obtain ⟨v, -, rfl⟩ := mem_map.1 (hG _ _ h.symm)
    exact ⟨u, v, h, rfl, rfl⟩

omit [DecidableEq V] in
/-- The sum over the connected graphs is unchanged when the points are renamed. -/
theorem connSum_map {W : Type*} [Fintype W] (φ : V ↪ W) (f : Sym2 W → R)
    (S : Finset V) : connSum f (S.map φ) = connSum (fun e ↦ f (e.map φ)) S := by
  classical
  symm
  refine sum_bij' (fun G _ ↦ G.map φ) (fun G _ ↦ G.comap φ) ?_ ?_ ?_ ?_ ?_
  · intro G hG
    simpa [isConnectedOn_map] using hG
  · intro G hG
    have hG : G.IsConnectedOn (S.map φ) := by simpa using hG
    rw [← map_comap_of_adj fun x y h ↦ hG.1 h, isConnectedOn_map] at hG
    simpa using hG
  · intro G _
    exact comap_map_eq φ G
  · intro G hG
    have hG : G.IsConnectedOn (S.map φ) := by simpa using hG
    exact map_comap_of_adj fun x y h ↦ hG.1 h
  · intro G _
    exact (weight_map φ f G).symm

/-- The sum over the two-connected graphs is unchanged when the points are renamed. -/
theorem twoConnSum_map {W : Type*} [Fintype W] [DecidableEq W] (φ : V ↪ W) (f : Sym2 W → R)
    (S : Finset V) : twoConnSum f (S.map φ) = twoConnSum (fun e ↦ f (e.map φ)) S := by
  symm
  refine sum_bij' (fun G _ ↦ G.map φ) (fun G _ ↦ G.comap φ) ?_ ?_ ?_ ?_ ?_
  · intro G hG
    simpa [isTwoConnectedOn_map] using hG
  · intro G hG
    have hG : G.IsTwoConnectedOn (S.map φ) := by simpa using hG
    rw [← map_comap_of_adj fun x y h ↦ hG.2.1.1 h, isTwoConnectedOn_map] at hG
    simpa using hG
  · intro G _
    exact comap_map_eq φ G
  · intro G hG
    have hG : G.IsTwoConnectedOn (S.map φ) := by simpa using hG
    exact map_comap_of_adj fun x y h ↦ hG.2.1.1 h
  · intro G _
    exact (weight_map φ f G).symm

omit [Fintype V] in
/-- The product over the pairs is unchanged when the points are renamed. -/
theorem pairProd_map {W : Type*} [DecidableEq W] (φ : V ↪ W) (f : Sym2 W → R)
    (S : Finset V) : pairProd f (S.map φ) = pairProd (fun e ↦ f (e.map φ)) S := by
  unfold pairProd
  rw [sym2_map, filter_map, prod_map]
  refine prod_congr (filter_congr fun e _ ↦ ?_) fun _ _ ↦ rfl
  induction e with | _ x y
  simp

end Map

end SimpleGraph
