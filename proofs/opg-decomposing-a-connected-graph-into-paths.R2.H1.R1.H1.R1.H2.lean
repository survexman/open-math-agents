import OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R2_H1_R1_H1_R1

open SimpleGraph
open private OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star from
  OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R2

namespace S092


/-- lift of the A-side star into the full star -/
def liftA {V : Type} (G : SimpleGraph V) (A : Set V) (r : V) (hr : r ∈ A) :
    (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) (G.induce A) ⟨r,hr⟩ →g (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) G r where
  toFun := fun z => z.map (fun p => (p.1, p.2.val))
  map_rel' := by
    intro u v h
    rcases u with _ | ⟨i, a⟩ <;> rcases v with _ | ⟨j, b⟩
    · exact (h : False).elim
    · have h' : b = ⟨r, hr⟩ := h
      show ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) G r).Adj none (some (j, b.val))
      exact (congrArg Subtype.val h' : b.val = r)
    · have h' : a = ⟨r, hr⟩ := h
      show ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) G r).Adj (some (i, a.val)) none
      exact (congrArg Subtype.val h' : a.val = r)
    · have h' : i = j ∧ (G.induce A).Adj a b := h
      show ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) G r).Adj (some (i, a.val)) (some (j, b.val))
      exact ⟨h'.1, h'.2⟩

lemma liftA_inj {V : Type} (G : SimpleGraph V) (A : Set V) (r : V) (hr : r ∈ A) :
    Function.Injective (liftA G A r hr) := by
  intro u v h
  exact Option.map_injective (f := fun p : Fin 1 × A => (p.1, p.2.val))
    (fun p q hpq => by
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext hpq.1 (Subtype.ext hpq.2)) h

/-- lift of the B-side star minus its pendant edge -/
def liftB {V : Type} (G : SimpleGraph V) (B : Set V) (x : V) (hx : x ∈ B) (r : V) :
    ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) (G.induce B) ⟨x,hx⟩).deleteEdges {s(none, some (0, ⟨x,hx⟩))} →g (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) G r where
  toFun := fun z => z.map (fun p => (p.1, p.2.val))
  map_rel' := by
    intro u v h
    rw [deleteEdges_adj] at h
    obtain ⟨h, hn⟩ := h
    rcases u with _ | ⟨i, a⟩ <;> rcases v with _ | ⟨j, b⟩
    · exact (h : False).elim
    · have h' : b = ⟨x, hx⟩ := h
      have hj : j = 0 := Subsingleton.elim _ _
      subst h' hj
      exact (hn rfl).elim
    · have h' : a = ⟨x, hx⟩ := h
      have hi : i = 0 := Subsingleton.elim _ _
      subst h' hi
      exact (hn (Set.mem_singleton_iff.mpr Sym2.eq_swap)).elim
    · have h' : i = j ∧ (G.induce B).Adj a b := h
      show ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) G r).Adj (some (i, a.val)) (some (j, b.val))
      exact ⟨h'.1, h'.2⟩

lemma liftB_inj {V : Type} (G : SimpleGraph V) (B : Set V) (x : V) (hx : x ∈ B) (r : V) :
    Function.Injective (liftB G B x hx r) := by
  intro u v h
  exact Option.map_injective (f := fun p : Fin 1 × B => (p.1, p.2.val))
    (fun p q hpq => by
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext hpq.1 (Subtype.ext hpq.2)) h

/-- `none` has only the pendant edge. -/
lemma none_edge {V : Type} (G : SimpleGraph V) (B : Set V) (x : V) (hx : x ∈ B)
    (e : Sym2 (Option (Fin 1 × ↥B))) (he : e ∈ ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) (G.induce B) ⟨x,hx⟩).edgeSet)
    (hn : none ∈ e) : e = s(none, some (0, ⟨x,hx⟩)) := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_edgeSet] at he
    rcases Sym2.mem_iff.mp hn with rfl | rfl
    · rcases b with _ | ⟨j, c⟩
      · exact (he : False).elim
      · have h' : c = ⟨x, hx⟩ := he
        have hj : j = 0 := Subsingleton.elim _ _
        subst h' hj
        rfl
    · rcases a with _ | ⟨j, c⟩
      · exact (he : False).elim
      · have h' : c = ⟨x, hx⟩ := he
        have hj : j = 0 := Subsingleton.elim _ _
        subst h' hj
        exact Sym2.eq_swap

private lemma memA {V : Type} (G : SimpleGraph V) (A : Set V) (r : V) (hr : r ∈ A)
    {e' : Sym2 (Option (Fin 1 × ↥A))} {k : Fin 1} {c : V}
    (hm : some (k, c) ∈ Sym2.map (liftA G A r hr) e') : c ∈ A := by
  rw [Sym2.mem_map] at hm
  obtain ⟨y, -, hy⟩ := hm
  rcases y with _ | ⟨i, d⟩
  · have hy' : (none : Option (Fin 1 × V)) = some (k, c) := hy
    cases hy'
  · have hy' : some (i, d.val) = some (k, c) := hy
    cases hy'
    exact d.2

private lemma memB {V : Type} (G : SimpleGraph V) (B : Set V) (x : V) (hx : x ∈ B) (r : V)
    {e' : Sym2 (Option (Fin 1 × ↥B))} {k : Fin 1} {c : V}
    (hm : some (k, c) ∈ Sym2.map (liftB G B x hx r) e') : c ∈ B := by
  rw [Sym2.mem_map] at hm
  obtain ⟨y, -, hy⟩ := hm
  rcases y with _ | ⟨i, d⟩
  · have hy' : (none : Option (Fin 1 × V)) = some (k, c) := hy
    cases hy'
  · have hy' : some (i, d.val) = some (k, c) := hy
    cases hy'
    exact d.2

private lemma noneB {V : Type} (G : SimpleGraph V) (B : Set V) (x : V) (hx : x ∈ B) (r : V)
    {e' : Sym2 (Option (Fin 1 × ↥B))}
    (he : e' ∈ (((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) (G.induce B) ⟨x,hx⟩).deleteEdges {s(none, some (0, ⟨x,hx⟩))}).edgeSet)
    (hm : none ∈ Sym2.map (liftB G B x hx r) e') : False := by
  rw [Sym2.mem_map] at hm
  obtain ⟨y, hy0, hy⟩ := hm
  rcases y with _ | ⟨i, d⟩
  · rw [edgeSet_deleteEdges] at he
    exact he.2 (none_edge G B x hx e' he.1 hy0)
  · have hy' : some (i, d.val) = (none : Option (Fin 1 × V)) := hy
    cases hy'

lemma classify {V : Type} (G : SimpleGraph V) (A B : Set V) (x r : V) (hr : r ∈ A) (hx : x ∈ B)
    (hU : A ∪ B = Set.univ) (hI : A ∩ B = {x})
    (hE : ∀ a b, G.Adj a b → (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B))
    (e : Sym2 (Option (Fin 1 × V))) (he : e ∈ ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) G r).edgeSet) :
    ((∃ e' ∈ ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) (G.induce A) ⟨r,hr⟩).edgeSet, Sym2.map (liftA G A r hr) e' = e) ∧
      ¬ ∃ e' ∈ (((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) (G.induce B) ⟨x,hx⟩).deleteEdges {s(none, some (0, ⟨x,hx⟩))}).edgeSet,
        Sym2.map (liftB G B x hx r) e' = e) ∨
    ((¬ ∃ e' ∈ ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) (G.induce A) ⟨r,hr⟩).edgeSet, Sym2.map (liftA G A r hr) e' = e) ∧
      ∃ e' ∈ (((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) (G.induce B) ⟨x,hx⟩).deleteEdges {s(none, some (0, ⟨x,hx⟩))}).edgeSet,
        Sym2.map (liftB G B x hx r) e' = e) := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet] at he
    have both : ∀ a b : V, a ∈ A → b ∈ A → a ∈ B → b ∈ B → G.Adj a b → False := by
      intro a b ha hb ha' hb' hab
      have h1 : a ∈ A ∩ B := ⟨ha, ha'⟩
      have h2 : b ∈ A ∩ B := ⟨hb, hb'⟩
      rw [hI] at h1 h2
      rw [Set.mem_singleton_iff] at h1 h2
      subst h1 h2
      exact G.ne_of_adj hab rfl
    rcases u with _ | ⟨i, a⟩ <;> rcases v with _ | ⟨j, b⟩
    · exact (he : False).elim
    · have h' : b = r := he
      have hj : j = 0 := Subsingleton.elim _ _
      subst h' hj
      left
      refine ⟨⟨s(none, some (0, ⟨b, hr⟩)), rfl, rfl⟩, ?_⟩
      rintro ⟨e', he', hmap⟩
      exact noneB G B x hx b he' (hmap ▸ Sym2.mem_mk_left _ _)
    · have h' : a = r := he
      have hi : i = 0 := Subsingleton.elim _ _
      subst h' hi
      left
      refine ⟨⟨s(some (0, ⟨a, hr⟩), none), rfl, rfl⟩, ?_⟩
      rintro ⟨e', he', hmap⟩
      exact noneB G B x hx a he' (hmap ▸ Sym2.mem_mk_right _ _)
    · have h' : i = j ∧ G.Adj a b := he
      obtain ⟨rfl, hab⟩ := h'
      rcases hE a b hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left
        refine ⟨⟨s(some (i, ⟨a, ha⟩), some (i, ⟨b, hb⟩)), ⟨rfl, hab⟩, rfl⟩, ?_⟩
        rintro ⟨e', -, hmap⟩
        have ha' := memB G B x hx r (hmap ▸ Sym2.mem_mk_left _ _ : some (i, a) ∈ _)
        have hb' := memB G B x hx r (hmap ▸ Sym2.mem_mk_right _ _ : some (i, b) ∈ _)
        exact both a b ha hb ha' hb' hab
      · right
        refine ⟨?_, ⟨s(some (i, ⟨a, ha⟩), some (i, ⟨b, hb⟩)), ?_, rfl⟩⟩
        · rintro ⟨e', -, hmap⟩
          have ha' := memA G A r hr (hmap ▸ Sym2.mem_mk_left _ _ : some (i, a) ∈ _)
          have hb' := memA G A r hr (hmap ▸ Sym2.mem_mk_right _ _ : some (i, b) ∈ _)
          exact both a b ha' hb' ha hb hab
        · rw [edgeSet_deleteEdges]
          refine ⟨⟨rfl, hab⟩, ?_⟩
          intro hm
          rw [Set.mem_singleton_iff] at hm
          have := Sym2.mem_mk_left (some (i, (⟨a, ha⟩ : B))) (some (i, ⟨b, hb⟩))
          rw [hm] at this
          rcases Sym2.mem_iff.mp this with h | h
          · cases h
          · have h2 := Sym2.mem_mk_right (some (i, (⟨a, ha⟩ : B))) (some (i, ⟨b, hb⟩))
            rw [hm] at h2
            rcases Sym2.mem_iff.mp h2 with h3 | h3
            · cases h3
            · rw [← h3] at h
              cases h
              exact G.ne_of_adj hab rfl

lemma odd_deg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (B : Set V) (x : V)
    (hx : x ∈ B) [Fintype B] [DecidableRel ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) (G.induce B) ⟨x,hx⟩).Adj]
    (hev : Even ((G.induce B).neighborSet ⟨x,hx⟩).ncard) :
    Odd (((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) (G.induce B) ⟨x,hx⟩).degree (some (0, ⟨x,hx⟩))) := by
  classical
  have hset : ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) (G.induce B) ⟨x,hx⟩).neighborSet (some (0, ⟨x,hx⟩)) =
      insert none ((fun b => some ((0 : Fin 1), b)) '' (G.induce B).neighborSet ⟨x,hx⟩) := by
    ext w
    rcases w with _ | ⟨i, c⟩
    · simp only [Set.mem_insert_iff, true_or, iff_true]
      exact (rfl : (⟨x, hx⟩ : B) = ⟨x, hx⟩)
    · have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simp only [Set.mem_insert_iff, reduceCtorEq, false_or, Set.mem_image, Option.some.injEq,
        Prod.mk.injEq, true_and, exists_eq_right, mem_neighborSet]
      exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hset,
    Set.ncard_insert_of_notMem (by simp), Set.ncard_image_of_injective _ (by
      intro a b h; simpa using h)]
  exact hev.add_one


open SimpleGraph

namespace S092

/-- count-form decomposition predicate (inlined everywhere, no def in final file). -/
-- LDec F L := (∀ p ∈ L, p.2.2.IsPath) ∧ ∀ e ∈ F.edgeSet, (L.map fun p => p.2.2.edges.count e).sum = 1

lemma count_path {W : Type} [DecidableEq W] {F : SimpleGraph W} {u v : W} (p : F.Walk u v)
    (hp : p.IsPath) (e : Sym2 W) : p.edges.count e = if e ∈ p.edges then 1 else 0 := by
  split_ifs with h
  · exact List.count_eq_one_of_mem hp.isTrail.edges_nodup h
  · exact List.count_eq_zero_of_not_mem h

lemma sum_ite_eq_one {m : ℕ} (Q : Fin m → Prop) [DecidablePred Q] :
    (∑ i, if Q i then 1 else 0 : ℕ) = 1 ↔ ∃! i, Q i := by
  rw [Finset.sum_boole, Nat.cast_id, Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_, fun y hy => ?_⟩
    · have : a ∈ Finset.univ.filter Q := by rw [ha]; simp
      simpa using this
    · have : y ∈ Finset.univ.filter Q := by simpa using hy
      rw [ha] at this
      simpa using this
  · rintro ⟨a, ha, hu⟩
    refine ⟨a, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hy => hu y hy, fun hy => hy ▸ ha⟩

lemma toList {W : Type} [DecidableEq W] (F : SimpleGraph W) (m : ℕ)
    (h : ∃ P : Fin m → Σ u v : W, F.Walk u v,
      (∀ i, (P i).2.2.IsPath) ∧ ∀ e ∈ F.edgeSet, ∃! i, e ∈ (P i).2.2.edges) :
    ∃ L : List (Σ u v : W, F.Walk u v), L.length = m ∧ (∀ p ∈ L, p.2.2.IsPath) ∧
      ∀ e ∈ F.edgeSet, (L.map fun p => p.2.2.edges.count e).sum = 1 := by
  obtain ⟨P, hP, hE⟩ := h
  refine ⟨List.ofFn P, by simp, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact hP i
  · intro e he
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_apply]
    rw [Finset.sum_congr rfl (fun i _ => count_path _ (hP i) e)]
    exact (sum_ite_eq_one _).mpr (hE e he)

lemma ofList {W : Type} [DecidableEq W] (F : SimpleGraph W) (L : List (Σ u v : W, F.Walk u v))
    (hp : ∀ p ∈ L, p.2.2.IsPath)
    (hc : ∀ e ∈ F.edgeSet, (L.map fun p => p.2.2.edges.count e).sum = 1) :
    ∃ P : Fin L.length → Σ u v : W, F.Walk u v,
      (∀ i, (P i).2.2.IsPath) ∧ ∀ e ∈ F.edgeSet, ∃! i, e ∈ (P i).2.2.edges := by
  refine ⟨fun i => L.get i, fun i => hp _ (List.get_mem _ _), ?_⟩
  intro e he
  have h := hc e he
  have hL : L.map (fun p => p.2.2.edges.count e) =
      List.ofFn (fun i : Fin L.length => (L.get i).2.2.edges.count e) := by
    apply List.ext_get <;> simp
  rw [hL, List.sum_ofFn] at h
  rw [Finset.sum_congr rfl (fun i _ => count_path _ (hp _ (List.get_mem L i)) e)] at h
  exact (sum_ite_eq_one _).mp h

lemma countP_eq_sum {W : Type} [Fintype W] [DecidableEq W] (F : SimpleGraph W)
    [DecidableRel F.Adj] (v : W) (l : List (Sym2 W)) (hl : ∀ e ∈ l, e ∈ F.edgeSet) :
    l.countP (fun e => v ∈ e) = ∑ e ∈ F.incidenceFinset v, l.count e := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons, ih (fun e he => hl e (List.mem_cons_of_mem _ he))]
    simp only [List.count_cons, Finset.sum_add_distrib]
    congr 1
    have ha := hl a List.mem_cons_self
    simp only [beq_iff_eq]
    rw [Finset.sum_ite_eq]
    by_cases hv : v ∈ a
    · simp [hv, mem_incidenceFinset]; exact ⟨ha, hv⟩
    · simp [hv, mem_incidenceFinset]; exact fun h => hv h.2

lemma list_sum_finset_sum {α β : Type} (L : List α) (s : Finset β) (g : α → β → ℕ) :
    (L.map fun p => ∑ e ∈ s, g p e).sum = ∑ e ∈ s, (L.map fun p => g p e).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, Finset.sum_add_distrib]

/-- degree = sum of incidence counts over a decomposition. -/
lemma degree_sum {W : Type} [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj]
    (L : List (Σ u v : W, F.Walk u v))
    (hc : ∀ e ∈ F.edgeSet, (L.map fun p => p.2.2.edges.count e).sum = 1) (v : W) :
    (L.map fun p => p.2.2.edges.countP (fun e => v ∈ e)).sum = F.degree v := by
  have h1 : (L.map fun p => p.2.2.edges.countP (fun e => v ∈ e)) =
      L.map fun p => ∑ e ∈ F.incidenceFinset v, p.2.2.edges.count e := by
    apply List.map_congr_left
    intro p _
    exact countP_eq_sum F v _ (fun e he => p.2.2.edges_subset_edgeSet he)
  rw [h1, list_sum_finset_sum, ← card_incidenceFinset_eq_degree, Finset.card_eq_sum_ones]
  apply Finset.sum_congr rfl
  intro e he
  exact hc e ((mem_incidenceFinset _ _ _).mp he).1

lemma append_path {W : Type} {F : SimpleGraph W} {u v w : W} (p : F.Walk u v) (q : F.Walk v w)
    (hp : p.IsPath) (hq : q.IsPath) (hd : ∀ z ∈ p.support, z ∈ q.support → z = v) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  have hqs := hq.support_nodup
  rw [Walk.support_eq_cons] at hqs
  refine ⟨hp.support_nodup, (List.nodup_cons.mp hqs).2, ?_⟩
  intro a ha b hb hab
  subst hab
  have := hd a ha (Walk.support_eq_cons q ▸ List.mem_cons_of_mem _ hb)
  subst this
  exact (List.nodup_cons.mp hqs).1 hb

end S092


open SimpleGraph

namespace S092

lemma pick {α : Type} [DecidableEq α] (L : List α) (f : α → ℕ) (h : (L.map f).sum = 1) :
    ∃ p ∈ L, f p = 1 ∧ ∀ q ∈ L.erase p, f q = 0 := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons] at h
    by_cases ha : f a = 0
    · rw [ha, zero_add] at h
      obtain ⟨p, hp, hp1, hq⟩ := ih h
      have hpa : p ≠ a := by rintro rfl; omega
      refine ⟨p, List.mem_cons_of_mem _ hp, hp1, ?_⟩
      intro q hq'
      rw [List.erase_cons_tail (by simpa using hpa.symm)] at hq'
      rcases List.mem_cons.mp hq' with rfl | hq'
      · exact ha
      · exact hq q hq'
    · have h1 : f a = 1 := by omega
      have h0 : (L.map f).sum = 0 := by omega
      refine ⟨a, List.mem_cons_self .., h1, ?_⟩
      intro q hq'
      rw [List.erase_cons_head] at hq'
      exact List.sum_eq_zero_iff.mp h0 _ (List.mem_map_of_mem hq')

lemma sum_erase {α : Type} [DecidableEq α] (L : List α) (f : α → ℕ) {p : α} (hp : p ∈ L) :
    (L.map f).sum = f p + ((L.erase p).map f).sum := by
  rw [((List.perm_cons_erase hp).map f).sum_eq]
  simp

lemma exists_odd {α : Type} (L : List α) (f : α → ℕ) (h : Odd (L.map f).sum) :
    ∃ q ∈ L, Odd (f q) := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons] at h
    by_cases ha : Odd (f a)
    · exact ⟨a, List.mem_cons_self .., ha⟩
    · have : Odd (L.map f).sum := by
        rcases Nat.even_or_odd ((L.map f).sum) with h2 | h2
        · exfalso
          have he : Even (f a) := Nat.not_odd_iff_even.mp ha
          exact Nat.not_even_iff_odd.mpr h (he.add h2)
        · exact h2
      obtain ⟨q, hq, hq'⟩ := ih this
      exact ⟨q, List.mem_cons_of_mem _ hq, hq'⟩

lemma orient {W : Type} {F : SimpleGraph W} {u w z : W} (p : F.Walk u w) (hz : z = u ∨ z = w) :
    ∃ w' : W, ∃ q : F.Walk z w', (p.IsPath → q.IsPath) ∧ q.edges.Perm p.edges ∧
      (∀ v, v ∈ q.support ↔ v ∈ p.support) := by
  rcases hz with rfl | rfl
  · exact ⟨w, p, id, List.Perm.refl _, fun _ => Iff.rfl⟩
  · refine ⟨u, p.reverse, fun h => h.reverse, ?_, fun v => by simp⟩
    rw [Walk.edges_reverse]; exact List.reverse_perm _

lemma mem_edge_of_mem_support {W : Type} {F : SimpleGraph W} {u w : W} (p : F.Walk u w) (v : W)
    (hv : v ∈ p.support) (hne : v ≠ u) : ∃ e ∈ p.edges, v ∈ e := by
  induction p with
  | nil => simp at hv; exact absurd hv hne
  | @cons a b c h p ih =>
    rw [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact absurd rfl hne
    by_cases hvb : v = b
    · subst hvb; exact ⟨s(a, v), by simp, Sym2.mem_mk_right _ _⟩
    · obtain ⟨e, he, hve⟩ := ih hv hvb
      exact ⟨e, by simp [he], hve⟩

open Classical in
lemma cnt_map {W W' : Type} [DecidableEq W] [DecidableEq W'] {F : SimpleGraph W} (g : W → W')
    (hg : Function.Injective g) (L : List (Σ u v : W, F.Walk u v))
    (hc : ∀ e ∈ F.edgeSet, (L.map fun p => p.2.2.edges.count e).sum = 1) (e : Sym2 W') :
    (L.map fun p => (p.2.2.edges.map (Sym2.map g)).count e).sum =
      if ∃ e' ∈ F.edgeSet, Sym2.map g e' = e then 1 else 0 := by
  have hinj : Function.Injective (Sym2.map g) := Sym2.map.injective hg
  split_ifs with h
  · obtain ⟨e', he', rfl⟩ := h
    rw [← hc e' he']
    congr 1
    apply List.map_congr_left
    intro p _
    exact List.count_map_of_injective _ _ hinj _
  · apply List.sum_eq_zero
    intro n hn
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hn
    apply List.count_eq_zero_of_not_mem
    intro hm
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hm
    exact h ⟨e', p.2.2.edges_subset_edgeSet he', rfl⟩

end S092


namespace S092

theorem splice : OMA.R_opg_decomposing_a_connected_graph_into_paths_R2_H1_R1_H1_R1.H2 := by
  classical
  intro V _ G A B x r hr hx hU hI hE hxa0 hev m k hDA hDB
  obtain ⟨a, haA, hxa⟩ := hxa0
  have hxA : x ∈ A := by
    have : x ∈ A ∩ B := by rw [hI]; rfl
    exact this.1
  let gA : Option (Fin 1 × A) → Option (Fin 1 × V) := fun z => z.map (fun p => (p.1, p.2.val))
  let gB : Option (Fin 1 × B) → Option (Fin 1 × V) := fun z => z.map (fun p => (p.1, p.2.val))
  have gAi : Function.Injective gA := liftA_inj G A r hr
  have gBi : Function.Injective gB := liftB_inj G B x hx r
  obtain ⟨LA, hLAm, hLAp, hLAc⟩ := toList ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) (G.induce A) ⟨r,hr⟩) m hDA
  obtain ⟨LB, hLBk, hLBp, hLBc⟩ := toList ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) (G.induce B) ⟨x,hx⟩) k hDB
  let x' : Option (Fin 1 × B) := some (0, ⟨x,hx⟩)
  let e0 : Sym2 (Option (Fin 1 × B)) := s(none, x')
  have he0 : e0 ∈ ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) (G.induce B) ⟨x,hx⟩).edgeSet := by
    show ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) (G.induce B) ⟨x,hx⟩).Adj none x'
    exact rfl
  let FA : (Σ u v, ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) (G.induce A) ⟨r,hr⟩).Walk u v) → (Σ u v, ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) G r).Walk u v) :=
    fun p => ⟨_, _, p.2.2.map (liftA G A r hr)⟩
  let FB : (Σ u v, ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) (G.induce B) ⟨x,hx⟩).Walk u v) → (Σ u v, ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) G r).Walk u v) :=
    fun p => if h : ∀ e ∈ p.2.2.edges, e ∉ ({e0} : Set _) then
      ⟨_, _, (p.2.2.toDeleteEdges {e0} h).map (liftB G B x hx r)⟩ else ⟨none, none, Walk.nil⟩
  have hFAe : ∀ p, (FA p).2.2.edges = p.2.2.edges.map (Sym2.map gA) := fun p =>
    Walk.edges_map _ _
  have hFBe : ∀ p, e0 ∉ p.2.2.edges → (FB p).2.2.edges = p.2.2.edges.map (Sym2.map gB) := by
    intro p hp
    have h : ∀ e ∈ p.2.2.edges, e ∉ ({e0} : Set _) := by
      intro e he hm; rw [Set.mem_singleton_iff] at hm; exact hp (hm ▸ he)
    show (dite _ _ _ : Σ u v, ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) G r).Walk u v).2.2.edges = _
    rw [dif_pos h, Walk.edges_map, Walk.edges_transfer]
    rfl
  have hFAp : ∀ p, p.2.2.IsPath → (FA p).2.2.IsPath := fun p h => h.map (liftA_inj G A r hr)
  have hFBp : ∀ p, e0 ∉ p.2.2.edges → p.2.2.IsPath → (FB p).2.2.IsPath := by
    intro p hp hpp
    have h : ∀ e ∈ p.2.2.edges, e ∉ ({e0} : Set _) := by
      intro e he hm; rw [Set.mem_singleton_iff] at hm; exact hp (hm ▸ he)
    show (dite _ _ _ : Σ u v, ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) G r).Walk u v).2.2.IsPath
    rw [dif_pos h]
    exact Walk.IsPath.map (liftB_inj G B x hx r) (Walk.IsPath.toDeleteEdges _ {e0} hpp h)
  -- key count identity
  have hkey : ∀ e ∈ ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) G r).edgeSet,
      (LA.map fun p => (p.2.2.edges.map (Sym2.map gA)).count e).sum +
      (LB.map fun p => (p.2.2.edges.map (Sym2.map gB)).count e).sum =
      1 + if Sym2.map gB e0 = e then 1 else 0 := by
    intro e he
    rw [cnt_map gA gAi LA hLAc e, cnt_map gB gBi LB hLBc e]
    rcases classify G A B x r hr hx hU hI hE e he with ⟨hA, hnB⟩ | ⟨hnA, hB⟩ <;>
    simp only [show (⇑(liftA G A r hr)) = gA from rfl, show ⇑(liftB G B x hx r) = gB from rfl]
      at *
    · rw [if_pos hA]
      by_cases h0 : Sym2.map gB e0 = e
      · rw [if_pos h0, if_pos ⟨e0, he0, h0⟩]
      · rw [if_neg h0, if_neg]
        rintro ⟨e', he', hm⟩
        apply hnB
        refine ⟨e', ?_, hm⟩
        rw [edgeSet_deleteEdges]
        refine ⟨he', ?_⟩
        rintro rfl
        exact h0 hm
    · obtain ⟨e', he', hm⟩ := hB
      rw [if_neg hnA, if_pos ⟨e', (by rw [edgeSet_deleteEdges] at he'; exact he'.1), hm⟩]
      rw [if_neg]
      intro h0
      rw [edgeSet_deleteEdges] at he'
      apply he'.2
      have : Sym2.map gB e0 = Sym2.map gB e' := h0.trans hm.symm
      exact (Sym2.map.injective gBi this).symm
  -- pick P0
  obtain ⟨P0, hP0, hP0c, hP0r⟩ := pick LB (fun p => p.2.2.edges.count e0) (hLBc e0 he0)
  have hnone : P0.2.2.edges.countP (fun e => none ∈ e) = 1 := by
    have hc1 : P0.2.2.edges.count e0 = 1 := hP0c
    refine Eq.trans ?_ hc1
    rw [List.count]
    apply List.countP_congr
    intro e he
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · exact none_edge G B x hx e (P0.2.2.edges_subset_edgeSet he)
    · rintro rfl; exact Sym2.mem_mk_left _ _
  have ht := (hLBp P0 hP0).isTrail.even_countP_edges_iff none
  rw [hnone] at ht
  have hend : none = P0.1 ∨ none = P0.2.1 := by
    by_contra hc
    push_neg at hc
    exact (by decide : ¬ Even 1) (ht.mpr (fun _ => ⟨hc.1, hc.2⟩))
  obtain ⟨w, p0, hp0path, hp0perm, -⟩ := orient P0.2.2 hend
  have hp0path := hp0path (hLBp P0 hP0)
  have hp0c : p0.edges.count e0 = 1 := by rw [hp0perm.count_eq]; exact hP0c
  cases p0 with
  | nil => simp at hp0c
  | @cons _ v1 _ h p0' =>
  rcases v1 with _ | ⟨i, b⟩
  · exact (h : False).elim
  have hb : b = ⟨x,hx⟩ := h
  have hi : i = 0 := Subsingleton.elim _ _
  subst hb hi
  have hp0'path := ((Walk.cons_isPath_iff h p0').mp hp0path).1
  have hp0'none := ((Walk.cons_isPath_iff h p0').mp hp0path).2
  have he0p0' : e0 ∉ p0'.edges := by
    intro hm
    have h1 : (Walk.cons h p0').edges.count e0 = 1 + p0'.edges.count e0 := by
      rw [Walk.edges_cons, List.count_cons_self]; omega
    have h2 : 0 < p0'.edges.count e0 := List.count_pos_iff.mpr hm
    omega
  have hP0map : ∀ e, (P0.2.2.edges.map (Sym2.map gB)).count e =
      (if Sym2.map gB e0 = e then 1 else 0) + (p0'.edges.map (Sym2.map gB)).count e := by
    intro e
    rw [((hp0perm.map (Sym2.map gB)).count_eq e).symm, Walk.edges_cons, List.map_cons,
      List.count_cons]
    have hb : (Sym2.map gB s(none, x') == e) = decide (Sym2.map gB e0 = e) := rfl
    rw [hb]
    by_cases hh : Sym2.map gB e0 = e
    · rw [if_pos hh, decide_eq_true hh]; simp only [if_true]; omega
    · rw [if_neg hh, decide_eq_false hh]; simp only [Bool.false_eq_true, if_false]; omega
  have hrestB : ∀ q ∈ LB.erase P0, e0 ∉ q.2.2.edges := by
    intro q hq hm
    have := hP0r q hq
    exact (List.count_pos_iff.mpr hm).ne' this
  by_cases hw : w = x'
  · -- case 1: the pendant path is just the pendant edge
    subst hw
    have hnil : p0' = Walk.nil := Walk.isPath_iff_eq_nil.mp hp0'path
    subst hnil
    let L := LA.map FA ++ (LB.erase P0).map FB
    have hpL : ∀ p ∈ L, p.2.2.IsPath := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact hFAp q (hLAp q hq)
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact hFBp q (hrestB q hq) (hLBp q (List.mem_of_mem_erase hq))
    have hcL : ∀ e ∈ ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) G r).edgeSet, (L.map fun p => p.2.2.edges.count e).sum = 1 := by
      intro e he
      have hk := hkey e he
      have hs := sum_erase LB (fun p => (p.2.2.edges.map (Sym2.map gB)).count e) hP0
      rw [hP0map e] at hs
      simp only [Walk.edges_nil, List.map_nil, List.count_nil, add_zero] at hs
      simp only [L, List.map_append, List.sum_append, List.map_map]
      have eA : (LA.map ((fun p => p.2.2.edges.count e) ∘ FA)) =
          LA.map fun p => (p.2.2.edges.map (Sym2.map gA)).count e := by
        apply List.map_congr_left; intro p _; simp only [Function.comp, hFAe]
      have eB : ((LB.erase P0).map ((fun p => p.2.2.edges.count e) ∘ FB)) =
          (LB.erase P0).map fun p => (p.2.2.edges.map (Sym2.map gB)).count e := by
        apply List.map_congr_left; intro p hp; simp only [Function.comp, hFBe p (hrestB p hp)]
      rw [eA, eB]
      omega
    obtain ⟨P, hP1, hP2⟩ := ofList ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) G r) L hpL hcL
    refine ⟨L.length, ?_, P, hP1, hP2⟩
    have h1 := List.length_erase_of_mem hP0
    have h2 : 0 < LB.length := List.length_pos_of_mem hP0
    simp only [L, List.length_append, List.length_map]
    omega
  · -- case 2: the pendant path continues inside B
    have hx'ne : x' ≠ none := Option.some_ne_none _
    have hdeg := degree_sum ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) (G.induce B) ⟨x,hx⟩) LB hLBc x'
    have hodd := odd_deg G B x hx hev
    rw [← hdeg, sum_erase LB _ hP0] at hodd
    have hP0even : Even (P0.2.2.edges.countP (fun e => x' ∈ e)) := by
      rw [← hp0perm.countP_eq]
      exact (hp0path.isTrail.even_countP_edges_iff x').mpr
        (fun _ => ⟨hx'ne, fun h' => hw h'.symm⟩)
    have hrestodd : Odd (((LB.erase P0).map fun p => p.2.2.edges.countP (fun e => x' ∈ e)).sum) := by
      rcases Nat.even_or_odd (((LB.erase P0).map fun p =>
          p.2.2.edges.countP (fun e => x' ∈ e)).sum) with h2 | h2
      · exact absurd (hP0even.add h2) (Nat.not_even_iff_odd.mpr hodd)
      · exact h2
    obtain ⟨P1, hP1, hP1odd⟩ := exists_odd _ _ hrestodd
    have hP1mem : P1 ∈ LB := List.mem_of_mem_erase hP1
    have ht1 := (hLBp P1 hP1mem).isTrail.even_countP_edges_iff x'
    have hend1 : x' = P1.1 ∨ x' = P1.2.1 := by
      by_contra hc
      push_neg at hc
      exact (Nat.not_even_iff_odd.mpr hP1odd) (ht1.mpr (fun _ => ⟨hc.1, hc.2⟩))
    obtain ⟨z, p1, hp1path, hp1perm, -⟩ := orient P1.2.2 hend1
    have hp1path := hp1path (hLBp P1 hP1mem)
    have he0p1 : e0 ∉ p1.edges := by
      intro hm; exact hrestB P1 hP1 (hp1perm.subset hm)
    have hp1none : none ∉ p1.support := by
      intro hm
      obtain ⟨e, he, hne⟩ := mem_edge_of_mem_support p1 none hm hx'ne.symm
      have := none_edge G B x hx e (p1.edges_subset_edgeSet he) hne
      rw [this] at he
      exact he0p1 he
    have h0 : ∀ e ∈ p0'.edges, e ∉ ({e0} : Set _) := by
      intro e he hm; rw [Set.mem_singleton_iff] at hm; exact he0p0' (hm ▸ he)
    have h1 : ∀ e ∈ p1.edges, e ∉ ({e0} : Set _) := by
      intro e he hm; rw [Set.mem_singleton_iff] at hm; exact he0p1 (hm ▸ he)
    -- the A-side path through x
    let eQ : Sym2 (Option (Fin 1 × A)) := s(some (0, ⟨x,hxA⟩), some (0, ⟨a,haA⟩))
    have heQ : eQ ∈ ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) (G.induce A) ⟨r,hr⟩).edgeSet := by
      show ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) (G.induce A) ⟨r,hr⟩).Adj (some (0, ⟨x,hxA⟩)) (some (0, ⟨a,haA⟩))
      exact ⟨rfl, hxa⟩
    obtain ⟨Q, hQ, hQc, -⟩ := pick LA (fun p => p.2.2.edges.count eQ) (hLAc eQ heQ)
    have hQpath := hLAp Q hQ
    have heQQ : eQ ∈ Q.2.2.edges := by
      have hc : Q.2.2.edges.count eQ = 1 := hQc
      exact List.count_pos_iff.mp (by omega)
    let Qs := Q.2.2.map (liftA G A r hr)
    let xS : Option (Fin 1 × V) := some (0, x)
    have hxS : xS ∈ Qs.support := by
      rw [Walk.support_map]
      exact List.mem_map_of_mem (f := liftA G A r hr) (Q.2.2.fst_mem_support_of_mem_edges heQQ)
    have hQspath : Qs.IsPath := hQpath.map (liftA_inj G A r hr)
    let Q1 := Qs.takeUntil xS hxS
    let Q2 := Qs.dropUntil xS hxS
    have hQedges : Qs.edges = Q1.edges ++ Q2.edges := by
      rw [← Walk.edges_append, Walk.take_spec]
    let p0B := (p0'.toDeleteEdges {e0} h0).map (liftB G B x hx r)
    let p1B := (p1.toDeleteEdges {e0} h1).map (liftB G B x hx r)
    have hp0B : p0B.edges = p0'.edges.map (Sym2.map gB) := by
      rw [Walk.edges_map, Walk.edges_transfer]; rfl
    have hp1B : p1B.edges = p1.edges.map (Sym2.map gB) := by
      rw [Walk.edges_map, Walk.edges_transfer]; rfl
    have hcommon : ∀ zz, (∃ u, liftA G A r hr u = zz) →
        (∃ v, v ≠ none ∧ liftB G B x hx r v = zz) → zz = xS := by
      rintro zz ⟨u, rfl⟩ ⟨v, hv, huv⟩
      rcases v with _ | ⟨j, c⟩
      · exact absurd rfl hv
      rcases u with _ | ⟨i, d⟩
      · have h' : some (j, c.val) = (none : Option (Fin 1 × V)) := huv
        cases h'
      have h' : some (j, c.val) = some (i, d.val) := huv
      simp only [Option.some.injEq, Prod.mk.injEq] at h'
      have hdx : d.val ∈ A ∩ B := ⟨d.2, h'.2 ▸ c.2⟩
      rw [hI, Set.mem_singleton_iff] at hdx
      show some (i, d.val) = some (0, x)
      rw [hdx, Subsingleton.elim i 0]
    have hW1 : (Q1.append p0B).IsPath := by
      apply append_path _ _ (hQspath.takeUntil hxS)
        (Walk.IsPath.map (liftB_inj G B x hx r) (Walk.IsPath.toDeleteEdges _ {e0} hp0'path h0))
      intro zz hz1 hz2
      apply hcommon zz
      · have := Qs.support_takeUntil_subset_support hxS hz1
        rw [Walk.support_map] at this
        obtain ⟨u, -, hu⟩ := List.mem_map.mp this
        exact ⟨u, hu⟩
      · have hz2' : zz ∈ ((p0'.toDeleteEdges {e0} h0).map (liftB G B x hx r)).support := hz2
        rw [Walk.support_map, Walk.support_transfer] at hz2'
        obtain ⟨v, hv, hv'⟩ := List.mem_map.mp hz2'
        exact ⟨v, fun h => hp0'none (h ▸ hv), hv'⟩
    have hW2 : (Q2.reverse.append p1B).IsPath := by
      apply append_path _ _ ((hQspath.dropUntil hxS).reverse)
        (Walk.IsPath.map (liftB_inj G B x hx r) (Walk.IsPath.toDeleteEdges _ {e0} hp1path h1))
      intro zz hz1 hz2
      apply hcommon zz
      · rw [Walk.support_reverse, List.mem_reverse] at hz1
        have := Qs.support_dropUntil_subset_support hxS hz1
        rw [Walk.support_map] at this
        obtain ⟨u, -, hu⟩ := List.mem_map.mp this
        exact ⟨u, hu⟩
      · have hz2' : zz ∈ ((p1.toDeleteEdges {e0} h1).map (liftB G B x hx r)).support := hz2
        rw [Walk.support_map, Walk.support_transfer] at hz2'
        obtain ⟨v, hv, hv'⟩ := List.mem_map.mp hz2'
        exact ⟨v, fun h => hp1none (h ▸ hv), hv'⟩
    let W1 : (Σ u v, ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) G r).Walk u v) := ⟨_, _, Q1.append p0B⟩
    let W2 : (Σ u v, ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) G r).Walk u v) := ⟨_, _, Q2.reverse.append p1B⟩
    have hrest2 : ∀ q ∈ (LB.erase P0).erase P1, q ∈ LB.erase P0 :=
      fun q hq => List.mem_of_mem_erase hq
    let L := W1 :: W2 :: ((LA.erase Q).map FA ++ ((LB.erase P0).erase P1).map FB)
    have hLp : ∀ p ∈ L, p.2.2.IsPath := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hW1
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hW2
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact hFAp q (hLAp q (List.mem_of_mem_erase hq))
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact hFBp q (hrestB q (hrest2 q hq))
          (hLBp q (List.mem_of_mem_erase (hrest2 q hq)))
    have hLc : ∀ e ∈ ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) G r).edgeSet, (L.map fun p => p.2.2.edges.count e).sum = 1 := by
      intro e he
      have hk := hkey e he
      have hsA := sum_erase LA (fun p => (p.2.2.edges.map (Sym2.map gA)).count e) hQ
      have hsB := sum_erase LB (fun p => (p.2.2.edges.map (Sym2.map gB)).count e) hP0
      have hsB2 := sum_erase (LB.erase P0)
        (fun p => (p.2.2.edges.map (Sym2.map gB)).count e) hP1
      try simp only at hsA hsB hsB2
      rw [hP0map e] at hsB
      have hQe : (Q.2.2.edges.map (Sym2.map gA)).count e =
          Q1.edges.count e + Q2.edges.count e := by
        rw [← List.count_append, ← hQedges, Walk.edges_map]; rfl
      have hP1e : (P1.2.2.edges.map (Sym2.map gB)).count e =
          (p1.edges.map (Sym2.map gB)).count e := ((hp1perm.map _).count_eq e).symm
      have eA : (LA.erase Q).map ((fun p => p.2.2.edges.count e) ∘ FA) =
          (LA.erase Q).map fun p => (p.2.2.edges.map (Sym2.map gA)).count e := by
        apply List.map_congr_left; intro p _; simp only [Function.comp, hFAe]
      have eB : ((LB.erase P0).erase P1).map ((fun p => p.2.2.edges.count e) ∘ FB) =
          ((LB.erase P0).erase P1).map fun p => (p.2.2.edges.map (Sym2.map gB)).count e := by
        apply List.map_congr_left; intro p hp
        simp only [Function.comp, hFBe p (hrestB p (hrest2 p hp))]
      simp only [L, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
        List.map_map]
      rw [eA, eB]
      have hW1e : W1.2.2.edges.count e = Q1.edges.count e + (p0'.edges.map (Sym2.map gB)).count e := by
        show (Q1.append p0B).edges.count e = _
        refine (congrArg (List.count e) (Walk.edges_append Q1 p0B)).trans ?_
        rw [List.count_append]
        exact congrArg (fun t => List.count e Q1.edges + t) (congrArg (List.count e) hp0B)
      have hW2e : W2.2.2.edges.count e = Q2.edges.count e + (p1.edges.map (Sym2.map gB)).count e := by
        show (Q2.reverse.append p1B).edges.count e = _
        refine (congrArg (List.count e) (Walk.edges_append Q2.reverse p1B)).trans ?_
        rw [List.count_append, Walk.edges_reverse, List.count_reverse]
        exact congrArg (fun t => List.count e Q2.edges + t) (congrArg (List.count e) hp1B)
      rw [hW1e, hW2e]
      omega
    obtain ⟨P, hP1', hP2'⟩ := ofList ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)) G r) L hLp hLc
    refine ⟨L.length, ?_, P, hP1', hP2'⟩
    have l1 := List.length_erase_of_mem hQ
    have l2 := List.length_erase_of_mem hP0
    have l3 := List.length_erase_of_mem hP1
    have l4 : 0 < LA.length := List.length_pos_of_mem hQ
    have l5 : 0 < (LB.erase P0).length := List.length_pos_of_mem hP1
    simp only [L, List.length_cons, List.length_append, List.length_map]
    omega


end S092

end S092

theorem OMA.solution : OMA.R_opg_decomposing_a_connected_graph_into_paths_R2_H1_R1_H1_R1.H2 :=
  S092.S092.splice
