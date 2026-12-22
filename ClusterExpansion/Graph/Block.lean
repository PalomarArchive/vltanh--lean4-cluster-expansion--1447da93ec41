module

public import ClusterExpansion.Graph.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Operations

/-! # The block of a root

Let `G` be a connected graph on a root `o` and a nonempty set `T` of other points, such that `T`
remains connected when `o` is removed. The *block* of `o` is the set `B` of the points that no
single other point separates from `o`, with `o`. A point outside the block hangs from the point
of `B` that separates it from `o` and is not itself separated from `o`. So `G` consists of a
two-connected graph on `o` and `B` and, for each `b ∈ B`, a connected graph on `b` and the
points that hang from it. -/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V : Type*}

section Weights

variable [Fintype V] {R : Type*} [CommRing R]

/-- The weight of the graph without edges is one. -/
private lemma weight_bot (f : Sym2 V → R) : (⊥ : SimpleGraph V).weight f = 1 := by
  classical
  unfold weight
  refine Finset.prod_eq_one fun e he ↦ ?_
  simp at he

/-- The weight of the sup of two graphs without a common edge is the product of the weights. -/
private lemma weight_sup_of_disjoint (f : Sym2 V → R) {G H : SimpleGraph V} (h : Disjoint G H) :
    (G ⊔ H).weight f = G.weight f * H.weight f := by
  classical
  unfold weight
  rw [← Finset.prod_union (by simpa [← Finset.disjoint_coe] using h)]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext e
  simp

/-- The product of two sums over graphs with edges in `E` and in `F`, which have no common edge, is
a sum over graphs with edges in `E ⊔ F`. -/
private lemma sum_weight_mul_sum_weight [Fintype (SimpleGraph V)] (f : Sym2 V → R)
    {E F : SimpleGraph V} (h : Disjoint E F) {P Q M : SimpleGraph V → Prop}
    [DecidablePred P] [DecidablePred Q] [DecidablePred M]
    (hP : ∀ G, P G → G ≤ E) (hQ : ∀ G, Q G → G ≤ F)
    (hM : ∀ G, M G ↔ G ≤ E ⊔ F ∧ P (G ⊓ E) ∧ Q (G ⊓ F)) :
    (∑ G with P G, G.weight f) * ∑ G with Q G, G.weight f = ∑ G with M G, G.weight f := by
  have key : ∀ H K : SimpleGraph V, H ≤ E → K ≤ F → (H ⊔ K) ⊓ E = H ∧ (H ⊔ K) ⊓ F = K := by
    intro H K hH hK
    rw [inf_sup_right, inf_sup_right, inf_eq_left.2 hH, inf_eq_left.2 hK,
      (h.symm.mono_left hK).eq_bot, (h.mono_left hH).eq_bot]
    simp
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij' (fun p _ ↦ p.1 ⊔ p.2) (fun G _ ↦ (G ⊓ E, G ⊓ F)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨H, K⟩ hp
    simp only [mem_product, mem_filter_univ, hM] at hp ⊢
    obtain ⟨h1, h2⟩ := key H K (hP H hp.1) (hQ K hp.2)
    rw [h1, h2]
    exact ⟨sup_le_sup (hP H hp.1) (hQ K hp.2), hp⟩
  · intro G hG
    simp only [mem_product, mem_filter_univ, hM] at hG ⊢
    exact hG.2
  · rintro ⟨H, K⟩ hp
    simp only [mem_product, mem_filter_univ] at hp
    obtain ⟨h1, h2⟩ := key H K (hP H hp.1) (hQ K hp.2)
    exact Prod.ext h1 h2
  · intro G hG
    simp only [mem_filter_univ, hM] at hG
    rw [← inf_sup_left]
    exact inf_eq_left.2 hG.1
  · rintro ⟨H, K⟩ hp
    simp only [mem_product, mem_filter_univ] at hp
    exact (weight_sup_of_disjoint f (h.mono (hP H hp.1) (hQ K hp.2))).symm

/-- The product of sums over graphs with edges in `E b`, no two of which have a common edge, is a
sum over graphs with edges in the sup of the `E b`. -/
private lemma prod_sum_weight {ι : Type*} [Fintype (SimpleGraph V)] (f : Sym2 V → R) (B : Finset ι)
    {E : ι → SimpleGraph V} (h : (B : Set ι).PairwiseDisjoint E) {P : ι → SimpleGraph V → Prop}
    {M : SimpleGraph V → Prop} [∀ b, DecidablePred (P b)] [DecidablePred M]
    (hP : ∀ b ∈ B, ∀ G, P b G → G ≤ E b)
    (hM : ∀ G, M G ↔ G ≤ B.sup E ∧ ∀ b ∈ B, P b (G ⊓ E b)) :
    ∏ b ∈ B, ∑ G with P b G, G.weight f = ∑ G with M G, G.weight f := by
  classical
  induction B using Finset.induction_on generalizing M with
  | empty =>
    have : ({G | M G} : Finset (SimpleGraph V)) = {⊥} := by
      ext G
      simp [hM]
    rw [this, Finset.sum_singleton, weight_bot, Finset.prod_empty]
  | insert a B ha ih =>
    have hd : Disjoint (E a) (B.sup E) := by
      rw [Finset.disjoint_sup_right]
      intro b hb
      exact h (by simp) (by simp [hb]) (by rintro rfl; exact ha hb)
    rw [Finset.prod_insert ha, ih (M := fun G ↦ G ≤ B.sup E ∧ ∀ b ∈ B, P b (G ⊓ E b))
      (h.subset (by simp)) (fun b hb ↦ hP b (Finset.mem_insert_of_mem hb)) (fun _ ↦ Iff.rfl)]
    refine sum_weight_mul_sum_weight f hd (hP a (Finset.mem_insert_self a B)) (fun G hG ↦ hG.1)
      fun G ↦ ?_
    rw [hM, Finset.sup_insert, Finset.forall_mem_insert]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [and_iff_right inf_le_right]
    refine forall₂_congr fun b hb ↦ ?_
    rw [inf_assoc, inf_eq_right.2 (show E b ≤ B.sup E from Finset.le_sup hb)]



/-- The product of the `1 + f s(o, i)`, minus one, is the sum of the weights of the nonempty
stars. -/
private lemma prod_one_add_sub_one [Fintype (SimpleGraph V)] (f : Sym2 V → R) {T : Finset V} {o : V}
    (ho : o ∉ T) {M : SimpleGraph V → Prop} [DecidablePred M]
    (hM : ∀ G, M G ↔ G ≤ T.sup (edge o) ∧ G ≠ ⊥) :
    ∏ i ∈ T, (1 + f s(o, i)) - 1 = ∑ G with M G, G.weight f := by
  classical
  have h1 : ∀ i ∈ T, 1 + f s(o, i) = ∑ G with G ≤ edge o i, G.weight f := by
    intro i hi
    have hne : o ≠ i := by rintro rfl; exact ho hi
    have : ({G | G ≤ edge o i} : Finset (SimpleGraph V)) = {⊥, edge o i} := by
      ext G
      simp only [mem_filter_univ, mem_insert, mem_singleton]
      constructor
      · intro hG
        by_cases h : G.Adj o i
        · exact Or.inr (le_antisymm hG ((edge_le_iff _).2 (Or.inr h)))
        · refine Or.inl (eq_bot_iff.2 fun x y hxy ↦ ?_)
          have := hG hxy
          rw [edge_adj] at this
          obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩ := this
          · exact h hxy
          · exact h hxy.symm
      · rintro (rfl | rfl)
        · exact bot_le
        · exact le_rfl
    have hb : (⊥ : SimpleGraph V) ≠ edge o i := by
      intro h
      have : (edge o i).Adj o i := by simp [edge_adj, hne]
      rw [← h] at this
      exact this
    rw [this, Finset.sum_pair hb, weight_bot]
    congr 1
    unfold weight
    refine (Finset.prod_eq_single_of_mem s(o, i) ?_ fun e he h ↦ ?_).symm
    · simp [edgeSet_edge_of_ne hne]
    · exact absurd (by simpa [edgeSet_edge_of_ne hne] using he) h
  have hd : (T : Set V).PairwiseDisjoint (edge o) := by
    intro i hi j hj hij
    rw [Function.onFun, disjoint_left]
    intro x y h h'
    rw [edge_adj] at h h'
    grind
  rw [Finset.prod_congr rfl h1, prod_sum_weight f T (M := fun G ↦ G ≤ T.sup (edge o)) hd
    (fun _ _ _ h ↦ h) (fun G ↦ by simp)]
  have h2 : (⊥ : SimpleGraph V) ∈ ({G | G ≤ T.sup (edge o)} : Finset (SimpleGraph V)) := by simp
  rw [← Finset.add_sum_erase _ _ h2, weight_bot, add_sub_cancel_left]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext G
  simp [hM, and_comm]

end Weights

section Separation

/-- A point that is joined to another point has a neighbor. -/
private lemma Reachable.exists_adj_of_ne {G : SimpleGraph V} {x y : V} (h : G.Reachable x y)
    (hne : x ≠ y) : ∃ z, G.Adj x z := by
  rw [reachable_iff_reflTransGen] at h
  rcases h.cases_head with h | ⟨z, hz, -⟩
  · exact absurd h hne
  · exact ⟨z, hz⟩

/-- A point that is removed is not reachable from another point. -/
private lemma not_reachable_deleteIncidenceSet_self {G : SimpleGraph V} {o v : V}
    (h : v ≠ o) : ¬ (G.deleteIncidenceSet v).Reachable o v := by
  intro hr
  obtain ⟨w, hw⟩ := Reachable.exists_adj_of_ne hr.symm h
  exact (deleteIncidenceSet_adj.1 hw).2.1 rfl

/-- A map that sends the ends of each edge of `G` to points joined in `H` sends points joined in `G`
to points joined in `H`. -/
private lemma Reachable.map_of_adj {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : V → W)
    (h : ∀ x y, G.Adj x y → H.Reachable (φ x) (φ y)) {x y : V} (hxy : G.Reachable x y) :
    H.Reachable (φ x) (φ y) := by
  rw [reachable_iff_reflTransGen] at hxy
  induction hxy with
  | refl => exact Reachable.refl _
  | tail _ hyz ih => exact ih.trans (h _ _ hyz)

variable {G : SimpleGraph V} {T : Finset V} {o : V}

/-- Let `v` separate `y` from `o`, and let `y x` be an edge. Then `v` separates `x` from `o`, or is
`y`. -/
private lemma not_reachable_of_adj {v x y : V} (hv : v ≠ o) (hyx : G.Adj y x)
    (h : ¬ (G.deleteIncidenceSet v).Reachable o y) :
    v = y ∨ ¬ (G.deleteIncidenceSet v).Reachable o x := by
  by_contra! hc
  have hx : x ≠ v := by
    rintro rfl
    exact not_reachable_deleteIncidenceSet_self hv hc.2
  exact h (hc.2.trans (deleteIncidenceSet_adj.2 ⟨hyx.symm, hx, hc.1.symm⟩).reachable)

variable (G T o) in
/-- `b` is a point of `T` that no other point of `T` separates from `o`. -/
private def IsInner (b : V) : Prop :=
  b ∈ T ∧ ∀ v ∈ T, ¬ (G.deleteIncidenceSet v).Reachable o b → v = b

/-- The neighbors of `o` are in the block. -/
private lemma isInner_of_adj {x : V} (ho : o ∉ T) (hx : x ∈ T) (h : G.Adj o x) :
    IsInner G T o x := by
  refine ⟨hx, fun v hv hr ↦ ?_⟩
  by_contra hne
  have hvo : o ≠ v := by rintro rfl; exact ho hv
  exact hr (deleteIncidenceSet_adj.2 ⟨h, hvo, Ne.symm hne⟩).reachable

/-- Two points of the block that separate one point from `o` are equal. -/
private lemma IsInner.eq_of_not_reachable {b c x : V} (ho : o ∉ T) (hb : IsInner G T o b)
    (hc : IsInner G T o c) (hx : G.Reachable o x) (hbx : ¬ (G.deleteIncidenceSet b).Reachable o x)
    (hcx : ¬ (G.deleteIncidenceSet c).Reachable o x) : b = c := by
  by_contra hne
  have hbo : b ≠ o := by rintro rfl; exact ho hb.1
  have hco : c ≠ o := by rintro rfl; exact ho hc.1
  have key : (G.deleteIncidenceSet b).Reachable o x ∨ (G.deleteIncidenceSet c).Reachable o x := by
    clear hbx hcx
    rw [reachable_iff_reflTransGen] at hx
    induction hx with
    | refl => exact Or.inl (Reachable.refl _)
    | @tail y z _ hyz ih =>
      by_contra! hcon
      obtain ⟨h1, h2⟩ := hcon
      have h1' := not_reachable_of_adj hbo hyz.symm h1
      have h2' := not_reachable_of_adj hco hyz.symm h2
      rcases h1' with rfl | h1'
      · exact hne (hb.2 c hc.1 h2).symm
      · rcases h2' with rfl | h2'
        · exact hne (hc.2 b hb.1 h1)
        · exact ih.elim h1' h2'
  exact key.elim hbx hcx

/-- Let the point `b` of the block separate `y` from `o`, and let `y x` be an edge. Then `b`
separates `x` from `o`, or `y` is `b` and `x` is in the block. -/
private lemma IsInner.not_reachable_or {b x y : V} (ho : o ∉ T) (hb : IsInner G T o b) (hx : x ∈ T)
    (hyx : G.Adj y x) (h : ¬ (G.deleteIncidenceSet b).Reachable o y) :
    ¬ (G.deleteIncidenceSet b).Reachable o x ∨ y = b ∧ IsInner G T o x := by
  have hne : ∀ v ∈ T, v ≠ o := by rintro v hv rfl; exact ho hv
  by_cases hbx : (G.deleteIncidenceSet b).Reachable o x
  · right
    obtain rfl := (not_reachable_of_adj (hne b hb.1) hyx h).resolve_right (not_not.2 hbx)
    refine ⟨rfl, hx, fun v hv hvx ↦ ?_⟩
    rcases not_reachable_of_adj (hne v hv) hyx.symm hvx with h | h
    · exact h
    · obtain rfl := hb.2 v hv h
      exact absurd hbx hvx
  · exact Or.inl hbx

/-- Each point of `T` is separated from `o` by a point of the block. -/
private lemma exists_isInner [DecidableEq V] {x : V} (ho : o ∉ T)
    (hG : ∀ x y, G.Adj x y → x ∈ insert o T) (hx : G.Reachable o x) (hxT : x ∈ T) :
    ∃ b, IsInner G T o b ∧ ¬ (G.deleteIncidenceSet b).Reachable o x := by
  have hne : ∀ v ∈ T, v ≠ o := by rintro v hv rfl; exact ho hv
  rw [reachable_iff_reflTransGen] at hx
  induction hx with
  | refl => exact absurd hxT ho
  | @tail y z _ hyz ih =>
    rcases Finset.mem_insert.1 (hG _ _ hyz) with rfl | hy
    · exact ⟨z, isInner_of_adj ho hxT hyz, not_reachable_deleteIncidenceSet_self (hne z hxT)⟩
    · obtain ⟨b, hb, hby⟩ := ih hy
      rcases hb.not_reachable_or ho hxT hyz hby with h | h
      · exact ⟨b, hb, h⟩
      · exact ⟨z, h.2, not_reachable_deleteIncidenceSet_self (hne z hxT)⟩

end Separation

section Decomposition

/-- The complete graph on the points of `S`. -/
private def completeOn (S : Finset V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ x ∈ S ∧ y ∈ S
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma completeOn_adj {S : Finset V} {x y : V} :
    (completeOn S).Adj x y ↔ x ≠ y ∧ x ∈ S ∧ y ∈ S := Iff.rfl

private lemma IsConnectedOn.le_completeOn {G : SimpleGraph V} {S : Finset V}
    (h : G.IsConnectedOn S) : G ≤ completeOn S :=
  fun _ _ hxy ↦ ⟨hxy.ne, h.1 hxy, h.1 hxy.symm⟩

private lemma finset_sup_adj {ι : Type*} {B : Finset ι} {E : ι → SimpleGraph V} {x y : V} :
    (B.sup E).Adj x y ↔ ∃ b ∈ B, (E b).Adj x y := by
  simp [Finset.sup_eq_iSup, iSup_adj]

variable [DecidableEq V]

/-- The map `r` sends each point of `T` to a point of `B`, and fixes the points of `B` and the
points outside `T`. -/
private def IsRetraction (T B : Finset V) (r : V → V) : Prop :=
  (∀ x ∈ T, r x ∈ B) ∧ (∀ b ∈ B, r b = b) ∧ ∀ x ∉ T, r x = x

/-- `G` is a connected graph on `T` with at least one edge from `o` to `T`. -/
private structure IsRootedOn (G : SimpleGraph V) (T : Finset V) (o : V) : Prop where
  edge_mem : ∀ x y, G.Adj x y → x ∈ insert o T
  conn : (G ⊓ completeOn T).IsConnectedOn T
  exists_adj : ∃ i ∈ T, G.Adj o i

/-- `G` consists of a two-connected graph on `o` and `B` and, for each `b ∈ B`, a connected graph on
the points that `r` sends to `b`. -/
private structure IsBlockDecomp (G : SimpleGraph V) (T : Finset V) (o : V) (B : Finset V)
    (r : V → V) : Prop where
  edge_mem : ∀ x y, G.Adj x y →
    (x ∈ insert o B ∧ y ∈ insert o B) ∨ (x ∈ T ∧ y ∈ T ∧ r x = r y)
  block : (G ⊓ completeOn (insert o B)).IsTwoConnectedOn (insert o B)
  conn : ∀ b ∈ B, (G ⊓ completeOn {x ∈ T | r x = b}).IsConnectedOn {x ∈ T | r x = b}

variable {G : SimpleGraph V} {T B : Finset V} {o : V} {r : V → V}

/-- The map `r` sends the points joined in `G` without `v` to points joined in the block without
`v`. -/
private lemma reachable_block (hr : ∀ x ∈ insert o B, r x = x)
    (he : ∀ x y, G.Adj x y → (x ∈ insert o B ∧ y ∈ insert o B) ∨ (x ∈ T ∧ y ∈ T ∧ r x = r y))
    {v x y : V} (h : (G.deleteIncidenceSet v).Reachable x y) :
    ((G ⊓ completeOn (insert o B)).deleteIncidenceSet v).Reachable (r x) (r y) := by
  refine h.map_of_adj r fun x y hxy ↦ ?_
  rw [deleteIncidenceSet_adj] at hxy
  rcases he x y hxy.1 with ⟨hx, hy⟩ | ⟨-, -, h⟩
  · rw [hr x hx, hr y hy]
    have hadj : (G ⊓ completeOn (insert o B)).Adj x y := ⟨hxy.1, hxy.1.ne, hx, hy⟩
    exact (deleteIncidenceSet_adj.2 ⟨hadj, hxy.2⟩).reachable
  · rw [h]

omit [DecidableEq V] in
/-- A graph on a set that does not contain `v` is a subgraph of `G` without `v`. -/
private lemma inf_completeOn_le {S : Finset V} {v : V} (hv : v ∉ S) :
    G ⊓ completeOn S ≤ G.deleteIncidenceSet v := by
  rintro x y ⟨h, -, hx, hy⟩
  refine deleteIncidenceSet_adj.2 ⟨h, ?_, ?_⟩ <;> rintro rfl <;> contradiction

namespace IsBlockDecomp

/-- No point other than `b` separates the point `b` of the block from `o`. -/
private lemma reachable_of_ne (h : IsBlockDecomp G T o B r) {b v : V} (hb : b ∈ B) (hvo : v ≠ o)
    (hvb : v ≠ b) : (G.deleteIncidenceSet v).Reachable o b := by
  by_cases hv : v ∈ B
  · have := (h.block.2.2 v (by simp [hv])).2.2 o (by simp [hvo.symm]) b (by simp [hb, hvb.symm])
    refine this.mono fun x y hxy ↦ ?_
    rw [deleteIncidenceSet_adj] at hxy ⊢
    exact ⟨hxy.1.1, hxy.2⟩
  · exact (h.block.2.1.2.2 o (by simp) b (by simp [hb])).mono
      (inf_completeOn_le (by simp [hv, hvo]))

/-- The point of the block that separates `x` from `o` is `r x`. -/
private lemma not_reachable_iff (h : IsBlockDecomp G T o B r) (ho : o ∉ T) (hBT : B ⊆ T)
    (hr : IsRetraction T B r)
    {c x : V} (hc : c ∈ B) (hx : x ∈ T) :
    ¬ (G.deleteIncidenceSet c).Reachable o x ↔ r x = c := by
  obtain ⟨hr1, hr2, hr3⟩ := hr
  have hco : c ≠ o := by rintro rfl; exact ho (hBT hc)
  constructor
  · intro hn
    by_contra hne
    refine hn ((h.reachable_of_ne (hr1 x hx) hco (Ne.symm hne)).trans ?_)
    refine ((h.conn (r x) (hr1 x hx)).2.2 (r x) ?_ x (by simp [hx])).mono
      (inf_completeOn_le ?_)
    · simp [hBT (hr1 x hx), hr2 _ (hr1 x hx)]
    · simp [hr2 c hc, Ne.symm hne]
  · rintro rfl hn
    have := reachable_block (r := r) (B := B) (T := T) (by simpa [hr3 o ho] using hr2) h.edge_mem hn
    rw [hr3 o ho] at this
    exact not_reachable_deleteIncidenceSet_self hco this

/-- The block consists of the points of `T` that no other point of `T` separates from `o`. -/
private lemma mem_iff (h : IsBlockDecomp G T o B r) (ho : o ∉ T) (hBT : B ⊆ T)
    (hr : IsRetraction T B r) {b : V} :
    b ∈ B ↔ IsInner G T o b := by
  constructor
  · intro hb
    refine ⟨hBT hb, fun v hv hn ↦ ?_⟩
    by_contra hne
    exact hn (h.reachable_of_ne hb (by rintro rfl; exact ho hv) hne)
  · rintro ⟨hb, hn⟩
    rw [← hn (r b) (hBT (hr.1 b hb)) ((h.not_reachable_iff ho hBT hr (hr.1 b hb) hb).2 rfl)]
    exact hr.1 b hb

/-- A graph has at most one decomposition. -/
private lemma unique {B' : Finset V} {r' : V → V} (h : IsBlockDecomp G T o B r)
    (h' : IsBlockDecomp G T o B' r') (ho : o ∉ T) (hBT : B ⊆ T) (hBT' : B' ⊆ T)
    (hr : IsRetraction T B r)
    (hr' : IsRetraction T B' r') :
    B = B' ∧ r = r' := by
  obtain rfl : B = B' := by
    ext b
    rw [h.mem_iff ho hBT hr, h'.mem_iff ho hBT' hr']
  refine ⟨rfl, funext fun x ↦ ?_⟩
  by_cases hx : x ∈ T
  · exact ((h'.not_reachable_iff ho hBT' hr' (hr.1 x hx) hx).1
      ((h.not_reachable_iff ho hBT hr (hr.1 x hx) hx).2 rfl)).symm
  · rw [hr.2.2 x hx, hr'.2.2 x hx]

/-- The graph that is put together from a block and its branches is connected on `T`, and `o` has a
neighbor in `T`. -/
private lemma isRootedOn (h : IsBlockDecomp G T o B r) (ho : o ∉ T) (hBT : B ⊆ T) (hB : B.Nonempty)
    (hr : IsRetraction T B r) :
    IsRootedOn G T o := by
  have hoB : o ∉ B := fun hB ↦ ho (hBT hB)
  refine ⟨fun x y hxy ↦ ?_, ⟨fun x y hxy ↦ hxy.2.2.1, hB.mono hBT, ?_⟩, ?_⟩
  · rcases h.edge_mem x y hxy with ⟨hx, -⟩ | ⟨hx, -⟩
    · exact Finset.insert_subset_insert o hBT hx
    · exact Finset.mem_insert_of_mem hx
  · have h1 : ∀ x ∈ T, (G ⊓ completeOn T).Reachable (r x) x := by
      intro x hx
      refine ((h.conn (r x) (hr.1 x hx)).2.2 (r x) ?_ x (by simp [hx])).mono ?_
      · simp [hBT (hr.1 x hx), hr.2.1 _ (hr.1 x hx)]
      · rintro x y ⟨hxy, hne, hx, hy⟩
        exact ⟨hxy, hne, (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hy).1⟩
    intro x hx y hy
    refine ((h1 x hx).symm.trans ?_).trans (h1 y hy)
    have h2 := h.block.2.2 o (by simp)
    rw [Finset.erase_insert hoB] at h2
    refine (h2.2.2 _ (hr.1 x hx) _ (hr.1 y hy)).mono fun u v huv ↦ ?_
    exact ⟨(deleteIncidenceSet_adj.1 huv).1.1, huv.ne, hBT (h2.1 huv), hBT (h2.1 huv.symm)⟩
  · obtain ⟨b, hb⟩ := hB
    have hob : o ≠ b := by rintro rfl; exact hoB hb
    obtain ⟨i, hi⟩ :=
      Reachable.exists_adj_of_ne (h.block.2.1.2.2 o (by simp) b (by simp [hb])) hob
    exact ⟨i, hBT ((Finset.mem_insert.1 hi.2.2.2).resolve_left hi.ne'), hi.1⟩

end IsBlockDecomp

/-- A connected graph on `T` with at least one edge from `o` to `T` has a block and branches. -/
private lemma IsRootedOn.exists_isBlockDecomp (h : IsRootedOn G T o) (ho : o ∉ T) :
    ∃ B ⊆ T, B.Nonempty ∧ ∃ r : V → V,
      IsRetraction T B r ∧ IsBlockDecomp G T o B r := by
  classical
  have hle : G ⊓ completeOn T ≤ G.deleteIncidenceSet o := inf_completeOn_le ho
  obtain ⟨i, hi, hoi⟩ := h.exists_adj
  have hreach : ∀ x ∈ T, G.Reachable o x := fun x hx ↦
    hoi.reachable.trans ((h.conn.2.2 i hi x hx).mono inf_le_left)
  -- the block and the retraction
  let B : Finset V := {b ∈ T | IsInner G T o b}
  have hB : ∀ {b}, b ∈ B ↔ IsInner G T o b := fun {b} ↦ by
    simp only [B, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h ↦ h.1
  have hBT : B ⊆ T := Finset.filter_subset _ _
  have hoB : o ∉ B := fun h ↦ ho (hBT h)
  choose! s hs1 hs2 using fun x (hx : x ∈ T) ↦ exists_isInner ho h.edge_mem (hreach x hx) hx
  let r : V → V := fun x ↦ if x ∈ T then s x else x
  have hrT : ∀ x ∈ T, r x = s x := fun x hx ↦ ite_eq_left hx
  have hr1 : ∀ x ∈ T, IsInner G T o (r x) := fun x hx ↦ by rw [hrT x hx]; exact hs1 x hx
  have hr2 : ∀ x ∈ T, ¬ (G.deleteIncidenceSet (r x)).Reachable o x := fun x hx ↦ by
    rw [hrT x hx]; exact hs2 x hx
  have hr3 : ∀ b ∈ B, r b = b := fun b hb ↦
    (hB.1 hb).2 _ (hr1 b (hBT hb)).1 (hr2 b (hBT hb))
  have hr4 : ∀ x ∉ T, r x = x := fun x hx ↦ ite_eq_right hx
  have hro : ∀ x ∈ insert o B, r x = x := by
    simpa [hr4 o ho] using hr3
  -- the edges within `T`
  have hedge : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → (x ∈ B ∧ y ∈ B) ∨ r x = r y := by
    intro x hx y hy hxy
    rcases (hr1 x hx).not_reachable_or ho hy hxy (hr2 x hx) with h1 | ⟨h1, h2⟩
    · exact Or.inr ((hr1 x hx).eq_of_not_reachable ho (hr1 y hy) (hreach y hy) h1 (hr2 y hy))
    · exact Or.inl ⟨by rw [h1]; exact hB.2 (hr1 x hx), hB.2 h2⟩
  have he : ∀ x y, G.Adj x y →
      (x ∈ insert o B ∧ y ∈ insert o B) ∨ (x ∈ T ∧ y ∈ T ∧ r x = r y) := by
    intro x y hxy
    rcases Finset.mem_insert.1 (h.edge_mem x y hxy) with rfl | hx
    · refine Or.inl ⟨by simp, ?_⟩
      have hy := (Finset.mem_insert.1 (h.edge_mem y x hxy.symm)).resolve_left hxy.ne'
      exact Finset.mem_insert_of_mem (hB.2 (isInner_of_adj ho hy hxy))
    · rcases Finset.mem_insert.1 (h.edge_mem y x hxy.symm) with rfl | hy
      · exact Or.inl ⟨Finset.mem_insert_of_mem (hB.2 (isInner_of_adj ho hx hxy.symm)), by simp⟩
      · rcases hedge x hx y hy hxy with h1 | h1
        · exact Or.inl ⟨Finset.mem_insert_of_mem h1.1, Finset.mem_insert_of_mem h1.2⟩
        · exact Or.inr ⟨hx, hy, h1⟩
  have hBne : B.Nonempty := ⟨r i, hB.2 (hr1 i hi)⟩
  refine ⟨B, hBT, hBne, r, ⟨fun x hx ↦ hB.2 (hr1 x hx), hr3, hr4⟩, he, ?_, ?_⟩
  · -- the block is two-connected
    refine ⟨?_, ⟨fun x y hxy ↦ hxy.2.2.1, by simp, ?_⟩, ?_⟩
    · rw [Finset.card_insert_of_notMem hoB]
      have := hBne.card_pos
      omega
    · have hc : ∀ x ∈ insert o B, (G ⊓ completeOn (insert o B)).Reachable o x := by
        intro x hx
        have hx' : G.Reachable o x := by
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact Reachable.refl _
          · exact hreach x (hBT hx)
        have := hx'.map_of_adj (H := G ⊓ completeOn (insert o B)) r fun u v huv ↦ by
          rcases he u v huv with ⟨hu, hv⟩ | ⟨-, -, h⟩
          · rw [hro u hu, hro v hv]
            exact Adj.reachable ⟨huv, huv.ne, hu, hv⟩
          · rw [h]
        rwa [hro o (by simp), hro x hx] at this
      exact fun x hx y hy ↦ (hc x hx).symm.trans (hc y hy)
    · intro v hv
      have hadj : ∀ ⦃x y⦄, ((G ⊓ completeOn (insert o B)).deleteIncidenceSet v).Adj x y →
          x ∈ (insert o B).erase v := by
        intro x y hxy
        rw [deleteIncidenceSet_adj] at hxy
        exact Finset.mem_erase.2 ⟨hxy.2.1, hxy.1.2.2.1⟩
      rcases Finset.mem_insert.1 hv with rfl | hvB
      · rw [Finset.erase_insert hoB] at hadj ⊢
        refine ⟨hadj, hBne, fun x hx y hy ↦ ?_⟩
        have := reachable_block hro he ((h.conn.2.2 x (hBT hx) y (hBT hy)).mono hle)
        rwa [hr3 x hx, hr3 y hy] at this
      · have hvo : o ≠ v := by rintro rfl; exact hoB hvB
        have hc : ∀ x ∈ (insert o B).erase v,
            ((G ⊓ completeOn (insert o B)).deleteIncidenceSet v).Reachable o x := by
          intro x hx
          rw [Finset.mem_erase] at hx
          have hx' : (G.deleteIncidenceSet v).Reachable o x := by
            rcases Finset.mem_insert.1 hx.2 with rfl | hxB
            · exact Reachable.refl _
            · by_contra hn
              exact hx.1 ((hB.1 hxB).2 v (hBT hvB) hn).symm
          have := reachable_block hro he hx'
          rwa [hro o (by simp), hro x hx.2] at this
        exact ⟨hadj, ⟨o, by simp [hvo]⟩, fun x hx y hy ↦ (hc x hx).symm.trans (hc y hy)⟩
  · -- the branches are connected
    have hc : ∀ x ∈ T, (G ⊓ completeOn {y ∈ T | r y = r x}).Reachable (r x) x := by
      intro x hx
      have hx' := hreach x hx
      rw [reachable_iff_reflTransGen] at hx'
      induction hx' with
      | refl => exact absurd hx ho
      | @tail y z _ hyz ih =>
        rcases Finset.mem_insert.1 (h.edge_mem _ _ hyz) with rfl | hy
        · rw [hr3 z (hB.2 (isInner_of_adj ho hx hyz))]
        · rcases hedge y hy z hx hyz with h1 | h1
          · rw [hr3 z h1.2]
          · have := ih hy
            rw [h1] at this
            exact this.trans (Adj.reachable ⟨hyz, hyz.ne, by simp [hy, h1], by simp [hx]⟩)
    intro b hb
    refine ⟨fun x y hxy ↦ hxy.2.2.1, ⟨b, by simp [hBT hb, hr3 b hb]⟩, fun x hx y hy ↦ ?_⟩
    rw [Finset.mem_filter] at hx hy
    have h1 := hc x hx.1
    have h2 := hc y hy.1
    rw [hx.2] at h1
    rw [hy.2] at h2
    exact h1.symm.trans h2

end Decomposition

section Sums

variable [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

open scoped Classical in
/-- The definition of `connSum`, for any decidable equality on `V`. -/
private lemma connSum_eq_sum (f : Sym2 V → R) (S : Finset V) :
    connSum f S = ∑ G : SimpleGraph V with G.IsConnectedOn S, G.weight f := by
  unfold connSum
  congr!

/-- The sum over the connected graphs on `T` with at least one edge from `o` to `T`. -/
private lemma connSum_mul_prod_sub_one_eq_sum (f : Sym2 V → R) {T : Finset V} {o : V} (ho : o ∉ T)
    [DecidablePred fun G : SimpleGraph V ↦ IsRootedOn G T o] :
    connSum f T * (∏ i ∈ T, (1 + f s(o, i)) - 1) =
      ∑ G : SimpleGraph V with IsRootedOn G T o, G.weight f := by
  classical
  have hne : ∀ i ∈ T, o ≠ i := by rintro i hi rfl; exact ho hi
  have hstar : ∀ {x y}, (T.sup (edge o)).Adj x y ↔ (x = o ∧ y ∈ T) ∨ (y = o ∧ x ∈ T) := by
    intro x y
    simp only [finset_sup_adj, edge_adj]
    grind
  have hd : Disjoint (completeOn T) (T.sup (edge o)) := by
    rw [disjoint_left]
    rintro x y ⟨-, hx, hy⟩ h
    rcases hstar.1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> contradiction
  rw [connSum_eq_sum, prod_one_add_sub_one f ho (fun _ ↦ Iff.rfl)]
  refine sum_weight_mul_sum_weight f hd (fun G hG ↦ hG.le_completeOn) (fun G hG ↦ hG.1) fun G ↦ ?_
  constructor
  · intro h
    refine ⟨fun x y hxy ↦ ?_, h.conn, inf_le_right, ?_⟩
    · have hx := h.edge_mem x y hxy
      have hy := h.edge_mem y x hxy.symm
      have := hxy.ne
      rw [sup_adj, hstar, completeOn_adj]
      grind
    · obtain ⟨i, hi, hoi⟩ := h.exists_adj
      intro hbot
      have : (G ⊓ T.sup (edge o)).Adj o i := ⟨hoi, hstar.2 (Or.inl ⟨rfl, hi⟩)⟩
      rw [hbot] at this
      exact this
  · rintro ⟨h1, h2, -, h3⟩
    refine ⟨fun x y hxy ↦ ?_, h2, ?_⟩
    · have := h1 hxy
      rw [sup_adj, hstar, completeOn_adj] at this
      grind
    · obtain ⟨x, y, hxy⟩ := ne_bot_iff_exists_adj.1 h3
      rcases hstar.1 hxy.2 with ⟨rfl, hy⟩ | ⟨rfl, hx⟩
      · exact ⟨y, hy, hxy.1⟩
      · exact ⟨x, hx, hxy.1.symm⟩

/-- The sum over the graphs with the block `B` and the retraction `r`. -/
private lemma twoConnSum_mul_prod_connSum_eq_sum (f : Sym2 V → R) {T B : Finset V} {o : V}
    {r : V → V} (ho : o ∉ T) (hr : IsRetraction T B r)
    [DecidablePred fun G : SimpleGraph V ↦ IsBlockDecomp G T o B r] :
    twoConnSum f (insert o B) * ∏ b ∈ B, connSum f {x ∈ T | r x = b} =
      ∑ G : SimpleGraph V with IsBlockDecomp G T o B r, G.weight f := by
  classical
  let E : V → SimpleGraph V := fun b ↦ completeOn {x ∈ T | r x = b}
  have hE : ∀ {x y}, (B.sup E).Adj x y ↔ x ≠ y ∧ x ∈ T ∧ y ∈ T ∧ r x = r y := by
    intro x y
    simp only [finset_sup_adj, E, completeOn_adj, Finset.mem_filter]
    constructor
    · rintro ⟨b, -, hne, ⟨hx, hxb⟩, hy, hyb⟩
      exact ⟨hne, hx, hy, hxb.trans hyb.symm⟩
    · rintro ⟨hne, hx, hy, h⟩
      exact ⟨r x, hr.1 x hx, hne, ⟨hx, rfl⟩, hy, h.symm⟩
  have hd1 : (B : Set V).PairwiseDisjoint E := by
    intro b _ c _ hbc
    rw [Function.onFun, disjoint_left]
    rintro x y ⟨-, hx, -⟩ ⟨-, hx', -⟩
    exact hbc ((Finset.mem_filter.1 hx).2.symm.trans (Finset.mem_filter.1 hx').2)
  have hd2 : Disjoint (completeOn (insert o B)) (B.sup E) := by
    rw [disjoint_left]
    rintro x y ⟨hne, hx, hy⟩ h
    obtain ⟨-, hxT, hyT, h⟩ := hE.1 h
    have hB : ∀ z ∈ insert o B, z ∈ T → r z = z := by
      intro z hz hzT
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact absurd hzT ho
      · exact hr.2.1 z hz
    rw [hB x hx hxT, hB y hy hyT] at h
    exact hne h
  have h1 : ∏ b ∈ B, connSum f {x ∈ T | r x = b} = ∑ G : SimpleGraph V with
      G ≤ B.sup E ∧ ∀ b ∈ B, (G ⊓ E b).IsConnectedOn {x ∈ T | r x = b}, G.weight f := by
    simp only [connSum_eq_sum]
    exact prod_sum_weight f B hd1 (fun b _ G hG ↦ hG.le_completeOn) (fun _ ↦ Iff.rfl)
  have h2 : twoConnSum f (insert o B) =
      ∑ G : SimpleGraph V with G.IsTwoConnectedOn (insert o B), G.weight f := by
    unfold twoConnSum
    congr!
  rw [h1, h2]
  refine sum_weight_mul_sum_weight f hd2 (fun G hG ↦ hG.2.1.le_completeOn) (fun G hG ↦ hG.1)
    fun G ↦ ?_
  have h3 : ∀ b ∈ B, G ⊓ B.sup E ⊓ E b = G ⊓ E b := fun b hb ↦ by
    rw [inf_assoc, inf_eq_right.2 (show E b ≤ B.sup E from Finset.le_sup hb)]
  constructor
  · intro h
    refine ⟨fun x y hxy ↦ ?_, h.block, inf_le_right, fun b hb ↦ ?_⟩
    · rw [sup_adj, hE, completeOn_adj]
      exact (h.edge_mem x y hxy).imp (fun h ↦ ⟨hxy.ne, h⟩) (fun h ↦ ⟨hxy.ne, h⟩)
    · rw [h3 b hb]
      exact h.conn b hb
  · rintro ⟨h4, h5, -, h6⟩
    refine ⟨fun x y hxy ↦ ?_, h5, fun b hb ↦ ?_⟩
    · have := h4 hxy
      rw [sup_adj, hE, completeOn_adj] at this
      exact this.imp And.right And.right
    · rw [← h3 b hb]
      exact h6 b hb

/-- **Decomposition at the block of a root.** The left side is the sum of the weights of the connected
graphs on `o` and `T` that remain connected on `T` without `o`. -/
theorem connSum_mul_prod_sub_one (f : Sym2 V → R) {T : Finset V} {o : V} (ho : o ∉ T)
    (hT : T.Nonempty) :
    connSum f T * (∏ i ∈ T, (1 + f s(o, i)) - 1) =
      ∑ B ∈ T.powerset with B.Nonempty, ∑ r ∈ retractions T B,
        twoConnSum f (insert o B) * ∏ b ∈ B, connSum f {x ∈ T | r x = b} := by
  classical
  have hr : ∀ {B : Finset V} {r : V → V}, r ∈ retractions T B ↔ IsRetraction T B r := by
    intro B r
    rw [retractions, mem_filter_univ, IsRetraction]
  rw [connSum_mul_prod_sub_one_eq_sum f ho, Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl
    fun r hrB ↦ twoConnSum_mul_prod_connSum_eq_sum f ho (hr.1 hrB), Finset.sum_sigma']
  simp only [Finset.sum_filter (s := (univ : Finset (SimpleGraph V)))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  by_cases hG : IsRootedOn G T o
  · obtain ⟨B, hBT, hB, r, hrB, hdec⟩ := hG.exists_isBlockDecomp ho
    have hmem : (⟨B, r⟩ : Σ _ : Finset V, V → V) ∈
        ({B ∈ T.powerset | B.Nonempty} : Finset (Finset V)).sigma (retractions T) := by
      simp [hBT, hB, hr.2 hrB]
    rw [Finset.sum_eq_single_of_mem _ hmem, ite_eq_left hG, ite_eq_left hdec]
    rintro ⟨B', r'⟩ hmem' hne
    refine ite_eq_right fun hdec' ↦ hne ?_
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hmem'
    obtain ⟨rfl, rfl⟩ := hdec.unique hdec' ho hBT hmem'.1.1 hrB (hr.1 hmem'.2)
    rfl
  · rw [ite_eq_right hG]
    refine (Finset.sum_eq_zero ?_).symm
    rintro ⟨B, r⟩ hmem
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hmem
    exact ite_eq_right fun hdec ↦ hG (hdec.isRootedOn ho hmem.1.1 hmem.1.2 (hr.1 hmem.2))

end Sums

end SimpleGraph
