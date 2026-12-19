import OMAReductions.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R2

-- Step Erdos65.erdos_65.parts.ii.R1.H2.R1.H2.R2.H1: the Erdős–Gallai cycle theorem.
-- The Pósa–Kopylov endpoint bound (OMA.CycleLinkage.endpoint_bound and its dependencies) is copied
-- verbatim from the merged proofs/Arxiv.2606.03696.bondy_conjecture.R1.H1.R1.H2.lean (author @zaileron).




section

namespace OMA.BondyK

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma chain_sub {R : V → V → Prop} {l l₁ : List V} (h : l.IsChain R) (hs : l₁ <:+: l) :
    l₁.IsChain R := by
  obtain ⟨s, t, rfl⟩ := hs
  exact (List.isChain_append.mp (List.isChain_append.mp h).1).2.1

lemma chain_pre {R : V → V → Prop} {l l₁ : List V} (h : l.IsChain R) (hs : l₁ <+: l) :
    l₁.IsChain R := by
  obtain ⟨t, rfl⟩ := hs
  exact (List.isChain_append.mp h).1

def ABP (G : SimpleGraph V) (A B : Finset V) (l : List V) : Prop :=
  l.Nodup ∧ l.IsChain G.Adj ∧ (∃ a ∈ A, l.head? = some a) ∧ (∃ b ∈ B, l.getLast? = some b)

def Sep (G : SimpleGraph V) (A B S : Finset V) : Prop :=
  ∀ l, ABP G A B l → ∃ x ∈ l, x ∈ S

lemma getLast?_app_cons (p q : List V) (y : V) :
    (p ++ y :: q).getLast? = (y :: q).getLast? := by
  rw [List.getLast?_append, List.getLast?_cons]; rfl

lemma erase_loops {R : V → V → Prop} : ∀ l : List V, l.IsChain R →
    ∃ l' : List V, l'.Nodup ∧ l'.IsChain R ∧ l'.head? = l.head? ∧
      l'.getLast? = l.getLast? ∧ ∀ z ∈ l', z ∈ l
  | [], _ => ⟨[], List.nodup_nil, List.isChain_nil, rfl, rfl, fun _ h => h⟩
  | z :: t, h => by
    obtain ⟨t', hnd, hch, hhd, hlast, hsub⟩ := erase_loops t (List.isChain_cons.mp h).2
    by_cases hz : z ∈ t'
    · obtain ⟨u, w, rfl⟩ := List.append_of_mem hz
      have ht : t ≠ [] := by
        rintro rfl; exact absurd (hsub z (by simp)) (by simp)
      obtain ⟨c, hc⟩ : ∃ c, t.getLast? = some c := by
        cases h' : t.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp h') ht
        | some c => exact ⟨c, rfl⟩
      refine ⟨z :: w, hnd.sublist (List.sublist_append_right u _), hch.right_of_append, rfl,
        ?_, ?_⟩
      · rw [getLast?_app_cons] at hlast
        rw [hlast, hc, List.getLast?_cons, hc]; rfl
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub a (by simp [ha]))
    · refine ⟨z :: t', List.nodup_cons.mpr ⟨hz, hnd⟩,
        hch.cons (fun y hy => (List.isChain_cons.mp h).1 y (by rw [← hhd]; exact hy)), rfl,
        by rw [List.getLast?_cons, List.getLast?_cons, hlast], ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub a ha)

lemma sep_chain {A B S : Finset V} (hS : Sep G A B S) {l : List V}
    (hch : l.IsChain G.Adj) (hA : ∃ a ∈ A, l.head? = some a)
    (hB : ∃ b ∈ B, l.getLast? = some b) : ∃ z ∈ l, z ∈ S := by
  obtain ⟨l', hnd, hch', hhd, hlast, hsub⟩ := erase_loops l hch
  obtain ⟨z, hz, hzS⟩ := hS l' ⟨hnd, hch', by rw [hhd]; exact hA, by rw [hlast]; exact hB⟩
  exact ⟨z, hsub z hz, hzS⟩

lemma abp_mono {H : SimpleGraph V} (hle : H ≤ G) {A B : Finset V} {l : List V}
    (h : ABP H A B l) : ABP G A B l :=
  ⟨h.1, h.2.1.imp (fun _ _ h => hle h), h.2.2⟩

lemma abp_reverse {A B : Finset V} {l : List V} (h : ABP G A B l) : ABP G B A l.reverse := by
  obtain ⟨hnd, hch, ⟨a, ha, hha⟩, ⟨b, hb, hlb⟩⟩ := h
  exact ⟨List.nodup_reverse.mpr hnd, List.isChain_reverse.mpr (hch.imp fun _ _ h => h.symm),
    ⟨b, hb, by simpa using hlb⟩, ⟨a, ha, by simpa using hha⟩⟩

lemma sep_reverse {A B S : Finset V} (h : Sep G A B S) : Sep G B A S := fun l hl => by
  obtain ⟨z, hz, hzS⟩ := h l.reverse (abp_reverse hl)
  exact ⟨z, List.mem_reverse.mp hz, hzS⟩

lemma exists_bad {R R' : V → V → Prop} : ∀ l : List V, l.IsChain R → ¬ l.IsChain R' →
    ∃ p u v q, l = p ++ u :: v :: q ∧ R u v ∧ ¬ R' u v
  | [], _, h' => absurd List.isChain_nil h'
  | [a], _, h' => absurd (List.isChain_singleton a) h'
  | a :: b :: t, h, h' => by
    rw [List.isChain_cons_cons] at h
    by_cases hab : R' a b
    · have : ¬ (b :: t).IsChain R' := fun hc => h' (List.isChain_cons_cons.mpr ⟨hab, hc⟩)
      obtain ⟨p, u, v, q, hl, h1, h2⟩ := exists_bad (b :: t) h.2 this
      exact ⟨a :: p, u, v, q, by rw [hl]; rfl, h1, h2⟩
    · exact ⟨[], a, b, t, rfl, h.1, hab⟩

lemma chain_del {H : SimpleGraph V} {x y : V}
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y))
    {l : List V} (hl : l.IsChain G.Adj) (hy : y ∉ l ∨ x ∉ l) : l.IsChain H.Adj :=
  hl.imp_of_mem_imp fun u v hu hv huv => (hH u v).mpr ⟨huv, fun he => by
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 h2 <;> tauto⟩

lemma nodup_aux {p q : List V} {a b : V} (h : (p ++ a :: b :: q).Nodup) : b ∉ p ++ [a] := by
  intro hb
  rw [List.nodup_append] at h
  rcases List.mem_append.mp hb with hb | hb
  · exact h.2.2 b hb b (by simp) rfl
  · have := List.nodup_cons.mp h.2.1
    simp at hb; subst hb; exact this.1 (by simp)

lemma nodup_aux2 {p q : List V} {a b : V} (h : (p ++ a :: b :: q).Nodup) : a ∉ b :: q :=
  (List.nodup_cons.mp (List.nodup_append.mp h).2.1).1

lemma abp_of_prefix {A B : Finset V} {m l : List V} (hp : m <+: l) (hnd : l.Nodup)
    (hA : ∃ a ∈ A, l.head? = some a) (hch : m.IsChain G.Adj)
    (hB : ∃ b ∈ B, m.getLast? = some b) : ABP G A B m := by
  refine ⟨hnd.sublist hp.sublist, hch, ?_, hB⟩
  obtain ⟨t, rfl⟩ := hp
  obtain ⟨b, -, hb⟩ := hB
  obtain ⟨a, ha, hha⟩ := hA
  cases m with
  | nil => simp at hb
  | cons c m => exact ⟨a, ha, by simpa using hha⟩

lemma sep_last {A X : Finset V} : Sep G A X X := fun l hl => by
  obtain ⟨b, hb, hlb⟩ := hl.2.2.2
  exact ⟨b, List.mem_of_getLast? hlb, hb⟩

lemma sep_of_pre {H : SimpleGraph V} {A B X T : Finset V}
    (hpre : ∀ l, ABP G A B l → ∃ m, m <+: l ∧ ABP H A X m) (hT : Sep H A X T) :
    Sep G A B T := fun l hl => by
  obtain ⟨m, hm, hmX⟩ := hpre l hl
  obtain ⟨z, hz, hzT⟩ := hT m hmX
  exact ⟨z, hm.subset hz, hzT⟩

lemma sep_of_suf {H : SimpleGraph V} {A B Y T : Finset V}
    (hsuf : ∀ l, ABP G A B l → ∃ m, m <:+ l ∧ ABP H Y B m) (hT : Sep H Y B T) :
    Sep G A B T := fun l hl => by
  obtain ⟨m, hm, hmX⟩ := hsuf l hl
  obtain ⟨z, hz, hzT⟩ := hT m hmX
  exact ⟨z, hm.subset hz, hzT⟩

lemma exists_first (P : V → Prop) : ∀ l : List V, (∃ z ∈ l, P z) →
    ∃ l1 z l2, l = l1 ++ z :: l2 ∧ P z ∧ ∀ w ∈ l1, ¬ P w
  | [], h => by simp at h
  | a :: t, h => by
    by_cases ha : P a
    · exact ⟨[], a, t, rfl, ha, by simp⟩
    · obtain ⟨z, hz, hPz⟩ := h
      have : ∃ z ∈ t, P z := by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd hPz ha
        · exact ⟨z, hz, hPz⟩
      obtain ⟨l1, z', l2, rfl, h1, h2⟩ := exists_first P t this
      exact ⟨a :: l1, z', l2, rfl, h1, by simp [ha]; exact h2⟩

lemma exists_last (P : V → Prop) (l : List V) (h : ∃ z ∈ l, P z) :
    ∃ l1 z l2, l = l1 ++ z :: l2 ∧ P z ∧ ∀ w ∈ l2, ¬ P w := by
  obtain ⟨l1, z, l2, hl, h1, h2⟩ := exists_first P l.reverse (by simpa using h)
  refine ⟨l2.reverse, z, l1.reverse, ?_, h1, by simpa using h2⟩
  rw [← List.reverse_reverse l, hl]; simp

lemma trim {A B : Finset V} {l : List V} (hl : ABP G A B l) :
    ∃ l', ABP G A B l' ∧ (∀ x ∈ l'.tail, x ∉ A) ∧ (∀ x ∈ l'.dropLast, x ∉ B) ∧
      ∀ x ∈ l', x ∈ l := by
  obtain ⟨hnd, hch, ⟨a, ha, hha⟩, ⟨b, hb, hlb⟩⟩ := hl
  obtain ⟨l1, b', l2, rfl, hb', hl1⟩ :=
    exists_first (· ∈ B) l ⟨b, List.mem_of_getLast? hlb, hb⟩
  have hmA : ∃ z ∈ l1 ++ [b'], z ∈ A := by
    refine ⟨a, ?_, ha⟩
    rcases l1 with _ | ⟨c, l1'⟩
    · simp at hha; simp [hha]
    · simp at hha; simp [hha]
  obtain ⟨m1, a', m2, hm, ha', hm2⟩ := exists_last (· ∈ A) (l1 ++ [b']) hmA
  have hL : l1 ++ b' :: l2 = m1 ++ (a' :: m2) ++ l2 := by
    rw [← hm]; simp
  have hinf : a' :: m2 <:+: l1 ++ b' :: l2 := ⟨m1, l2, hL.symm⟩
  refine ⟨a' :: m2, ⟨hnd.sublist hinf.sublist, chain_sub hch hinf, ⟨a', ha', rfl⟩,
    ⟨b', hb', ?_⟩⟩, hm2, ?_, fun z hz => hinf.subset hz⟩
  · rw [← getLast?_app_cons m1, ← hm]; simp
  · have : l1 = m1 ++ (a' :: m2).dropLast := by
      rw [← List.dropLast_append_cons, ← hm, List.dropLast_concat]
    intro z hz
    exact hl1 z (by rw [this]; exact List.mem_append_right _ hz)

lemma trim_family {A B : Finset V} {k : ℕ} {P : Fin k → List V} (hP : ∀ i, ABP G A B (P i))
    (hd : ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j) :
    ∃ P' : Fin k → List V, (∀ i, ABP G A B (P' i) ∧ (∀ x ∈ (P' i).tail, x ∉ A) ∧
        (∀ x ∈ (P' i).dropLast, x ∉ B)) ∧ ∀ i j, i ≠ j → ∀ x ∈ P' i, x ∉ P' j := by
  choose P' h1 h2 h3 h4 using fun i => trim (hP i)
  exact ⟨P', fun i => ⟨h1 i, h2 i, h3 i⟩,
    fun i j hij x hx hx' => hd i j hij x (h4 i x hx) (h4 j x hx')⟩

lemma base {A B : Finset V} {k : ℕ} (hE : ∀ u v, ¬ G.Adj u v)
    (hsep : ∀ S, Sep G A B S → k ≤ S.card) :
    ∃ P : Fin k → List V, (∀ i, ABP G A B (P i)) ∧ ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
  have hk : k ≤ (A ∩ B).card := hsep _ (fun l hl => by
    obtain ⟨hnd, hch, ⟨a, ha, hha⟩, ⟨b, hb, hlb⟩⟩ := hl
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hha
    cases t with
    | nil =>
      simp at hlb
      exact ⟨a, by simp, Finset.mem_inter.mpr ⟨ha, by rw [hlb]; exact hb⟩⟩
    | cons c t => exact absurd (List.isChain_cons_cons.mp hch).1 (hE a c))
  let e := (A ∩ B).equivFin.symm
  refine ⟨fun i => [(e (Fin.castLE hk i)).1], fun i => ⟨List.nodup_singleton _,
    List.isChain_singleton _, ⟨_, (Finset.mem_inter.mp (e _).2).1, rfl⟩,
    ⟨_, (Finset.mem_inter.mp (e _).2).2, rfl⟩⟩, ?_⟩
  intro i j hij x hx hx'
  simp only [List.mem_singleton] at hx hx'
  exact hij (Fin.castLE_injective hk (e.injective (Subtype.ext (hx.symm.trans hx'))))

lemma pre {H : SimpleGraph V} {x y : V}
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y))
    {A B S : Finset V} (hSH : Sep H A B S) {q : List V} (hq : (y :: q).IsChain H.Adj)
    (hqB : ∃ b ∈ B, (y :: q).getLast? = some b) (hqS : ∀ z ∈ y :: q, z ∉ S)
    {l : List V} (hl : ABP G A B l) : ∃ m, m <+: l ∧ ABP H A (insert x S) m := by
  obtain ⟨hnd, hch, hA, hB⟩ := hl
  have key : ∀ l1, l1 <+: l → l1.IsChain H.Adj → (∃ z ∈ l1, z ∈ S) →
      ∃ m, m <+: l ∧ ABP H A (insert x S) m := by
    rintro l1 hp hc ⟨z, hz, hzS⟩
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hz
    have hp' : s ++ [z] <+: s ++ z :: t := ⟨t, by simp⟩
    exact ⟨s ++ [z], hp'.trans hp, abp_of_prefix (hp'.trans hp) hnd hA (chain_pre hc hp')
      ⟨z, Finset.mem_insert_of_mem hzS, by simp⟩⟩
  by_cases hl : l.IsChain H.Adj
  · exact key l (List.prefix_refl l) hl (sep_chain hSH hl hA hB)
  · obtain ⟨p, u, v, q', rfl, huv, hnuv⟩ := exists_bad l hch hl
    have he : s(u, v) = s(x, y) := by
      by_contra hne; exact hnuv ((hH u v).mpr ⟨huv, hne⟩)
    have hp : p ++ [u] <+: p ++ u :: v :: q' := ⟨v :: q', by simp⟩
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1 h2
      exact ⟨p ++ [u], hp, abp_of_prefix hp hnd hA
        (chain_del hH (chain_pre hch hp) (Or.inl (nodup_aux hnd)))
        ⟨u, Finset.mem_insert_self _ _, by simp⟩⟩
    · subst h1 h2
      have hc : (p ++ [u]).IsChain H.Adj :=
        chain_del hH (chain_pre hch hp) (Or.inr (nodup_aux hnd))
      by_cases hm : ∃ z ∈ p ++ [u], z ∈ S
      · exact key _ hp hc hm
      · exfalso
        push Not at hm
        obtain ⟨z, hz, hzS⟩ := sep_chain hSH (l := p ++ u :: q)
          (List.isChain_split.mpr ⟨hc, hq⟩) (by simpa using hA)
          (by rw [getLast?_app_cons]; exact hqB)
        rcases List.mem_append.mp hz with hz | hz
        · exact hm z (List.mem_append_left _ hz) hzS
        · exact hqS z hz hzS

lemma suf {H : SimpleGraph V} {x y : V}
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y))
    {A B S : Finset V} (hSH : Sep H A B S) {p : List V} (hp : (p ++ [x]).IsChain H.Adj)
    (hpA : ∃ a ∈ A, (p ++ [x]).head? = some a) (hpS : ∀ z ∈ p ++ [x], z ∉ S)
    {l : List V} (hl : ABP G A B l) : ∃ m, m <:+ l ∧ ABP H (insert y S) B m := by
  have hH' : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(y, x) := by
    intro u v; rw [Sym2.eq_swap (a := y)]; exact hH u v
  have e : x :: p.reverse = (p ++ [x]).reverse := by simp
  obtain ⟨m, hm, hmA⟩ := pre (x := y) (y := x) (q := p.reverse) hH' (sep_reverse hSH)
    (by rw [e]; exact List.isChain_reverse.mpr (hp.imp fun _ _ h => h.symm))
    (by rw [e, List.getLast?_reverse]; exact hpA)
    (fun z hz => hpS z (by rw [e] at hz; simp at hz ⊢; tauto)) (abp_reverse hl)
  exact ⟨m.reverse, List.reverse_prefix.mp (by simpa using hm), by simpa using abp_reverse hmA⟩

lemma mem_tail_of {c d : List V} {v z : V} (hz : z ∈ d) : z ∈ (c ++ v :: d).tail := by
  cases c <;> simp [hz]

lemma glue {H : SimpleGraph V} (hle : H ≤ G) {x y : V} (hxy : G.Adj x y) {A B S : Finset V}
    (hx : x ∉ S) (hy : y ∉ S) (hSH : Sep H A B S) {k : ℕ} (hk : S.card + 1 = k)
    {P Q : Fin k → List V}
    (hP : ∀ i, ABP H A (insert x S) (P i) ∧ ∀ z ∈ (P i).dropLast, z ∉ insert x S)
    (hPd : ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j)
    (hQ : ∀ j, ABP H (insert y S) B (Q j) ∧ ∀ z ∈ (Q j).tail, z ∉ insert y S)
    (hQd : ∀ i j, i ≠ j → ∀ z ∈ Q i, z ∉ Q j) :
    ∃ R : Fin k → List V, (∀ i, ABP G A B (R i)) ∧ ∀ i j, i ≠ j → ∀ z ∈ R i, z ∉ R j := by
  have hxy' : x ≠ y := G.ne_of_adj hxy
  choose lt hltX hlt using fun i => (hP i).1.2.2.2
  choose hd hhdY hhd using fun j => (hQ j).1.2.2.1
  have hPdec : ∀ i, ∃ a, P i = a ++ [lt i] := fun i => List.getLast?_eq_some_iff.mp (hlt i)
  have hQdec : ∀ j, ∃ d, Q j = hd j :: d := fun j => List.head?_eq_some_iff.mp (hhd j)
  have hltmem : ∀ i, lt i ∈ P i := fun i => List.mem_of_getLast? (hlt i)
  have hhdmem : ∀ j, hd j ∈ Q j := fun j => List.mem_of_head? (hhd j)
  have hPS : ∀ i, ∀ z ∈ P i, z ∈ S → z = lt i := by
    intro i z hz hzS
    obtain ⟨a, ha⟩ := hPdec i
    rw [ha] at hz
    rcases List.mem_append.mp hz with h | h
    · exact absurd (Finset.mem_insert_of_mem hzS)
        ((hP i).2 z (by rw [ha, List.dropLast_concat]; exact h))
    · simpa using h
  have hQS : ∀ j, ∀ z ∈ Q j, z ∈ S → z = hd j := by
    intro j z hz hzS
    obtain ⟨d, hd'⟩ := hQdec j
    rw [hd'] at hz
    rcases List.mem_cons.mp hz with h | h
    · exact h
    · exact absurd (Finset.mem_insert_of_mem hzS) ((hQ j).2 z (by rw [hd']; exact h))
  have meet : ∀ i j, ∀ v ∈ P i, v ∈ Q j → v ∈ S := by
    intro i j v hvP hvQ
    by_contra hvS
    obtain ⟨a, b, hab⟩ := List.append_of_mem hvP
    obtain ⟨c, d, hcd⟩ := List.append_of_mem hvQ
    have h1 : (a ++ [v]).IsChain H.Adj := chain_pre (hP i).1.2.1 ⟨b, by rw [hab]; simp⟩
    have h2 : (v :: d).IsChain H.Adj := (hQ j).1.2.1.suffix ⟨c, hcd.symm⟩
    obtain ⟨a0, ha0, hha0⟩ := (hP i).1.2.2.1
    obtain ⟨b0, hb0, hlb0⟩ := (hQ j).1.2.2.2
    obtain ⟨z, hz, hzS⟩ := sep_chain hSH (List.isChain_split.mpr ⟨h1, h2⟩)
      ⟨a0, ha0, by rw [hab] at hha0; simpa using hha0⟩
      ⟨b0, hb0, by rw [hcd, getLast?_app_cons] at hlb0; rw [getLast?_app_cons]; exact hlb0⟩
    rcases List.mem_append.mp hz with hz | hz
    · exact (hP i).2 z (by rw [hab, List.dropLast_append_cons]; exact List.mem_append_left _ hz)
        (Finset.mem_insert_of_mem hzS)
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact hvS hzS
      · exact (hQ j).2 z (by rw [hcd]; exact mem_tail_of hz) (Finset.mem_insert_of_mem hzS)
  have hdinj : Function.Injective hd := by
    intro j j' h
    by_contra hne
    exact hQd j j' hne (hd j) (hhdmem j) (h ▸ hhdmem j')
  have hY : (insert y S).card = k := by rw [Finset.card_insert_of_notMem hy, hk]
  have hsurj : ∀ w ∈ insert y S, ∃ j, hd j = w := by
    have himg : Finset.univ.image hd = insert y S := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
        exact hhdY j
      · rw [Finset.card_image_of_injective _ hdinj, Finset.card_univ, Fintype.card_fin, hY]
    intro w hw
    rw [← himg] at hw
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hw
    exact ⟨j, hj⟩
  obtain ⟨f, hf⟩ : ∃ f : V → V, f = fun v => if v = x then y else v := ⟨_, rfl⟩
  have hfx : f x = y := by simp [hf]
  have hfS : ∀ v, v ≠ x → f v = v := by intro v hv; simp [hf, hv]
  have hltS : ∀ i, lt i ≠ x → lt i ∈ S := fun i h =>
    (Finset.mem_insert.mp (hltX i)).resolve_left h
  have hfY : ∀ i, f (lt i) ∈ insert y S := by
    intro i
    by_cases h : lt i = x
    · rw [h, hfx]; exact Finset.mem_insert_self _ _
    · rw [hfS _ h]; exact Finset.mem_insert_of_mem (hltS i h)
  choose σ hσ using fun i => hsurj _ (hfY i)
  have hσinj : Function.Injective σ := by
    intro i i' h
    have h1 : f (lt i) = f (lt i') := by rw [← hσ i, ← hσ i', h]
    have h2 : lt i = lt i' := by
      by_cases ha : lt i = x <;> by_cases hb : lt i' = x
      · rw [ha, hb]
      · rw [ha, hfx, hfS _ hb] at h1; exact absurd (h1 ▸ hltS i' hb) hy
      · rw [hb, hfx, hfS _ ha] at h1; exact absurd (h1.symm ▸ hltS i ha) hy
      · rwa [hfS _ ha, hfS _ hb] at h1
    by_contra hne
    exact hPd i i' hne _ (hltmem i) (h2 ▸ hltmem i')
  obtain ⟨R, hR⟩ : ∃ R : Fin k → List V, R = fun i =>
      if lt i = x then P i ++ Q (σ i) else P i ++ (Q (σ i)).tail := ⟨_, rfl⟩
  have memR : ∀ i z, z ∈ R i → z ∈ P i ∨ z ∈ Q (σ i) := by
    intro i z hz
    rw [hR] at hz
    simp only at hz
    split_ifs at hz
    · exact List.mem_append.mp hz
    · rcases List.mem_append.mp hz with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_of_mem_tail h)
  have hRabp : ∀ i, ABP G A B (R i) := by
    intro i
    obtain ⟨a, ha⟩ := hPdec i
    obtain ⟨d, hd'⟩ := hQdec (σ i)
    have hPch : (P i).IsChain G.Adj := (hP i).1.2.1.imp fun _ _ h => hle h
    have hQch : (Q (σ i)).IsChain G.Adj := (hQ (σ i)).1.2.1.imp fun _ _ h => hle h
    have hPnd := (hP i).1.1
    have hQnd := (hQ (σ i)).1.1
    obtain ⟨a0, ha0, hha0⟩ := (hP i).1.2.2.1
    obtain ⟨b0, hb0, hlb0⟩ := (hQ (σ i)).1.2.2.2
    rw [ha] at hPch hPnd hha0
    rw [hd'] at hQch hQnd hlb0
    by_cases hx' : lt i = x
    · have hdy : hd (σ i) = y := by rw [hσ i, hx', hfx]
      have hRi : R i = a ++ [lt i] ++ hd (σ i) :: d := by
        rw [hR]; simp only [if_pos hx']; rw [ha, hd']
      rw [hRi]
      refine ⟨?_, ?_, ⟨a0, ha0, by simpa using hha0⟩,
        ⟨b0, hb0, by rw [getLast?_app_cons]; exact hlb0⟩⟩
      · rw [List.nodup_append]
        refine ⟨hPnd, hQnd, ?_⟩
        rintro z hz z' hz' rfl
        have hzS := meet i (σ i) z (by rw [ha]; exact hz) (by rw [hd']; exact hz')
        have := hPS i z (by rw [ha]; exact hz) hzS
        exact hx (by rw [← hx', ← this]; exact hzS)
      · refine hPch.append hQch ?_
        intro u hu w hw
        simp at hu hw
        rw [← hu, ← hw, hx', hdy]; exact hxy
    · have hdl : hd (σ i) = lt i := by rw [hσ i, hfS _ hx']
      have hRi : R i = a ++ lt i :: d := by
        rw [hR]; simp only [if_neg hx']; rw [ha, hd', hdl]; simp
      rw [hdl] at hQch hQnd hlb0
      rw [hRi]
      refine ⟨?_, List.isChain_split.mpr ⟨hPch, hQch⟩, ⟨a0, ha0, by simpa using hha0⟩,
        ⟨b0, hb0, by rw [getLast?_app_cons]; exact hlb0⟩⟩
      have e : a ++ lt i :: d = (a ++ [lt i]) ++ d := by simp
      rw [e, List.nodup_append]
      refine ⟨hPnd, (List.nodup_cons.mp hQnd).2, ?_⟩
      rintro z hz z' hz' rfl
      have hzQ : z ∈ Q (σ i) := by rw [hd', hdl]; exact List.mem_cons_of_mem _ hz'
      have hzS := meet i (σ i) z (by rw [ha]; exact hz) hzQ
      have := hQS (σ i) z hzQ hzS
      rw [hdl] at this
      exact (List.nodup_cons.mp hQnd).1 (this ▸ hz')
  refine ⟨R, hRabp, ?_⟩
  have cross : ∀ i i', i ≠ i' → ∀ z ∈ P i, z ∉ Q (σ i') := by
    intro i i' hii' z h1 h2
    have hzS := meet i (σ i') z h1 h2
    have e1 := hPS i z h1 hzS
    have e2 := hQS (σ i') z h2 hzS
    have hne : lt i ≠ x := fun h => hx (by rw [← h, ← e1]; exact hzS)
    have : hd (σ i) = hd (σ i') := by rw [hσ i, hfS _ hne, ← e1, e2]
    exact hii' (hσinj (hdinj this))
  intro i i' hii' z hz hz'
  rcases memR i z hz with h1 | h1 <;> rcases memR i' z hz' with h2 | h2
  · exact hPd i i' hii' z h1 h2
  · exact cross i i' hii' z h1 h2
  · exact cross i' i (Ne.symm hii') z h2 h1
  · exact hQd (σ i) (σ i') (fun h => hii' (hσinj h)) z h1 h2

lemma step {H : SimpleGraph V} {x y : V} (hle : H ≤ G) (hxy : G.Adj x y)
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y))
    (ih : ∀ (A B : Finset V) (k : ℕ), (∀ S, Sep H A B S → k ≤ S.card) →
      ∃ P : Fin k → List V, (∀ i, ABP H A B (P i)) ∧ ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j)
    {A B : Finset V} {k : ℕ} (hsep : ∀ S, Sep G A B S → k ≤ S.card)
    {S : Finset V} (hSH : Sep H A B S) (hSk : S.card < k)
    {p q : List V} (hl0 : ABP G A B (p ++ x :: y :: q)) (hav : ∀ z ∈ p ++ x :: y :: q, z ∉ S) :
    ∃ P : Fin k → List V, (∀ i, ABP G A B (P i)) ∧ ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j := by
  obtain ⟨hnd, hch, hA, hB⟩ := hl0
  have hx : x ∉ S := hav x (by simp)
  have hy : y ∉ S := hav y (by simp)
  have hp : p ++ [x] <+: p ++ x :: y :: q := ⟨y :: q, by simp⟩
  have hs : y :: q <:+ p ++ x :: y :: q := ⟨p ++ [x], by simp⟩
  have hpch : (p ++ [x]).IsChain H.Adj :=
    chain_del hH (chain_pre hch hp) (Or.inl (nodup_aux hnd))
  have hqch : (y :: q).IsChain H.Adj :=
    chain_del hH (hch.suffix hs) (Or.inr (nodup_aux2 hnd))
  have hpre : ∀ l, ABP G A B l → ∃ m, m <+: l ∧ ABP H A (insert x S) m := fun l hl =>
    pre hH hSH hqch (by rw [← getLast?_app_cons p]; simpa using hB)
      (fun z hz => hav z (by simp at hz ⊢; tauto)) hl
  have hsuf : ∀ l, ABP G A B l → ∃ m, m <:+ l ∧ ABP H (insert y S) B m := fun l hl =>
    suf hH hSH hpch (by simpa using hA) (fun z hz => hav z (by simp at hz ⊢; tauto)) hl
  have hXk : k ≤ (insert x S).card := hsep _ (sep_of_pre hpre sep_last)
  have hk : S.card + 1 = k := by rw [Finset.card_insert_of_notMem hx] at hXk; omega
  obtain ⟨P, hP, hPd⟩ := ih A (insert x S) k (fun T hT => hsep T (sep_of_pre hpre hT))
  obtain ⟨Q, hQ, hQd⟩ := ih (insert y S) B k (fun T hT => hsep T (sep_of_suf hsuf hT))
  obtain ⟨P', hP', hP'd⟩ := trim_family hP hPd
  obtain ⟨Q', hQ', hQ'd⟩ := trim_family hQ hQd
  exact glue hle hxy hx hy hSH hk (fun i => ⟨(hP' i).1, (hP' i).2.2⟩) hP'd
    (fun j => ⟨(hQ' j).1, (hQ' j).2.1⟩) hQ'd

theorem menger_aux (G : SimpleGraph V) : ∀ (A B : Finset V) (k : ℕ),
    (∀ S, Sep G A B S → k ≤ S.card) →
    ∃ P : Fin k → List V, (∀ i, ABP G A B (P i)) ∧ ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
  induction G using WellFoundedLT.induction with
  | _ G ih =>
  intro A B k hsep
  by_cases hE : ∃ x y, G.Adj x y
  swap
  · push Not at hE; exact base hE hsep
  obtain ⟨x, y, hxy⟩ := hE
  obtain ⟨H, hHdef⟩ : ∃ H, H = G.deleteEdges {s(x, y)} := ⟨_, rfl⟩
  have hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y) := by
    intro u v; rw [hHdef, deleteEdges_adj]; simp
  have hle : H ≤ G := hHdef ▸ deleteEdges_le _
  have hlt : H < G := lt_of_le_of_ne hle (fun h => ((hH x y).mp (by rw [h]; exact hxy)).2 rfl)
  by_cases hc : ∀ S, Sep H A B S → k ≤ S.card
  · obtain ⟨P, hP, hPd⟩ := ih H hlt A B k hc
    exact ⟨P, fun i => abp_mono hle (hP i), hPd⟩
  · push Not at hc
    obtain ⟨S, hSH, hSk⟩ := hc
    have hnG : ¬ Sep G A B S := fun h => absurd (hsep S h) (by omega)
    simp only [Sep, not_forall, not_exists, not_and] at hnG
    obtain ⟨l0, hl0, hav⟩ := hnG
    have hnH : ¬ l0.IsChain H.Adj := fun hc => by
      obtain ⟨z, hz, hzS⟩ := hSH l0 ⟨hl0.1, hc, hl0.2.2⟩; exact hav z hz hzS
    obtain ⟨p, u, v, q, rfl, huv, hnuv⟩ := exists_bad l0 hl0.2.1 hnH
    have he : s(u, v) = s(x, y) := by
      by_contra hne; exact hnuv ((hH u v).mpr ⟨huv, hne⟩)
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hl0 hav
    · exact step hle hxy hH (ih H hlt) hsep hSH hSk hl0 hav
    · exact step hle hxy.symm (fun a b => by rw [hH a b, Sym2.eq_swap (a := x) (b := y)])
        (ih H hlt) hsep hSH hSk hl0 hav

theorem menger [DecidableRel G.Adj] (A B : Finset V) (k : ℕ)
    (hsep : ∀ S : Finset V, (∀ l, ABP G A B l → ∃ x ∈ l, x ∈ S) → k ≤ S.card) :
    ∃ P : Fin k → List V, (∀ i, ABP G A B (P i)) ∧
      ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
  exact menger_aux G A B k hsep

theorem menger_trim [DecidableRel G.Adj] (A B : Finset V) (k : ℕ)
    (hsep : ∀ S : Finset V, (∀ l, ABP G A B l → ∃ x ∈ l, x ∈ S) → k ≤ S.card) :
    ∃ P : Fin k → List V, (∀ i, ABP G A B (P i) ∧ (∀ x ∈ (P i).tail, x ∉ A) ∧
        (∀ x ∈ (P i).dropLast, x ∉ B)) ∧
      ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
  obtain ⟨P, hP, hPd⟩ := menger A B k hsep
  exact trim_family hP hPd

end OMA.BondyK

namespace OMA.CycleLinkage

open SimpleGraph Finset OMA.BondyK

variable {V : Type*} [DecidableEq V] [Fintype V] {m : ℕ}

variable {G : SimpleGraph V} {roots : Finset V}

section Peeling

variable (G : SimpleGraph V) [DecidableRel G.Adj]

private abbrev inside (x : V) (W : Finset V) := ((G.neighborFinset x) ∩ W).card

/-- The endpoint inequality specialized to graphs of circumference at most m. -/
def EndpointBound (m : ℕ) : Prop :=
  ∀ (x y : V) (p : G.Walk x y), p.IsPath → m < p.support.length →
    inside G x p.support.toFinset + inside G y p.support.toFinset ≤ m

end Peeling

end OMA.CycleLinkage

namespace OMA.CycleIncidence
open Finset SimpleGraph
open scoped BigOperators

variable {V : Type*} [DecidableEq V] [Fintype V] {B : SimpleGraph V} [DecidableRel B.Adj]

variable {m t : ℕ} {q : Fin m → V}

omit [DecidableEq V] [Fintype V] [DecidableRel B.Adj] in
theorem join_simple {s u v : V} {p : B.Walk s u} {d : B.Walk u v}
    (hp : p.IsPath) (hd : d.IsPath) (sep : p.support.Disjoint d.support.tail) :
    (p.append d).IsPath := by
  rw [SimpleGraph.Walk.isPath_def,SimpleGraph.Walk.support_append,List.nodup_append']
  exact ⟨hp.support_nodup, hd.support_nodup.tail, sep⟩

end OMA.CycleIncidence

namespace OMA.BondyK

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def VL (G : SimpleGraph V) (H : Finset V) (P : List V) : Prop :=
  P.Nodup ∧ P.IsChain G.Adj ∧ ∀ z ∈ P, z ∈ H

section Helpers

theorem chain_rev {l : List V} (h : l.IsChain G.Adj) : l.reverse.IsChain G.Adj :=
  List.isChain_reverse.2 (h.imp fun _ _ hab => hab.symm)

theorem chain_join {A B : List V} {a b : V} (hA : A.IsChain G.Adj) (hB : B.IsChain G.Adj)
    (ha : A.getLast? = some a) (hb : B.getLast? = some b) (hab : G.Adj a b) :
    (A ++ B.reverse).IsChain G.Adj := by
  rw [List.isChain_append]
  refine ⟨hA, chain_rev hB, ?_⟩
  intro x hx y hy
  rw [ha, Option.mem_def, Option.some.injEq] at hx
  rw [List.head?_reverse, hb, Option.mem_def, Option.some.injEq] at hy
  subst hx hy; exact hab

theorem getElem?_getD {Q : List V} {d : V} {i : ℕ} (hi : i < Q.length) :
    Q[i]? = some (Q.getD i d) := by
  rw [List.getD_eq_getElem _ _ hi, List.getElem?_eq_getElem hi]

theorem take_succ_getD {Q : List V} {d : V} {i : ℕ} (hi : i < Q.length) :
    Q.take (i+1) = Q.take i ++ [Q.getD i d] := by
  rw [List.take_succ, List.getElem?_eq_getElem hi, List.getD_eq_getElem _ _ hi]; rfl

theorem drop_getD {Q : List V} {d : V} {i : ℕ} (hi : i < Q.length) :
    Q.drop i = Q.getD i d :: Q.drop (i+1) := by
  rw [List.drop_eq_getElem_cons hi, List.getD_eq_getElem _ _ hi]

theorem exists_getD {Q : List V} {d z : V} (hz : z ∈ Q) : ∃ i < Q.length, Q.getD i d = z := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  exact ⟨i, hi, List.getD_eq_getElem _ _ hi⟩

theorem getLast?_take_getD {Q : List V} {d : V} {i : ℕ} (hi : i < Q.length) :
    (Q.take (i+1)).getLast? = some (Q.getD i d) := by
  rw [take_succ_getD (d := d) hi]; simp

variable {H : Finset V} {Q : List V}

variable {d : V} {T : ℕ → List V}

variable [DecidableRel G.Adj]

end Helpers

def CL (G : SimpleGraph V) (l : List V) : Prop :=
  l.IsChain G.Adj ∧ ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, G.Adj x y

lemma walk_of_chain : ∀ (l : List V) (x : V), (x :: l).IsChain G.Adj →
    ∃ y, ∃ p : G.Walk x y, p.support = x :: l ∧ (x :: l).getLast? = some y
  | [], x, _ => ⟨x, Walk.nil, rfl, rfl⟩
  | z :: l, x, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨y, p, hp, hl⟩ := walk_of_chain l z h.2
    exact ⟨y, Walk.cons h.1 p, by simp [hp], by simpa using hl⟩

lemma start_edge {u v w : V} (p : G.Walk u v) (hp : p.IsPath) (h : s(u, w) ∈ p.edges) :
    w = p.getVert 1 := by
  cases p with
  | nil => simp at h
  | @cons _ x _ hadj q =>
    rw [Walk.edges_cons, List.mem_cons] at h
    rw [Walk.cons_isPath_iff] at hp
    rcases h with h | h
    · rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
      · simp [h2]
      · exact absurd h1 (G.ne_of_adj hadj)
    · exact absurd (q.fst_mem_support_of_mem_edges h) hp.2

lemma cycle_of_CL (l : List V) (hnd : l.Nodup) (hc : CL G l) (h3 : 3 ≤ l.length) :
    ∃ a, ∃ w : G.Walk a a, w.IsCycle ∧ w.length = l.length := by
  obtain _ | ⟨x, t⟩ := l
  · simp at h3
  obtain ⟨y, p, hp, hl⟩ := walk_of_chain t x hc.1
  have hyx : G.Adj y x := hc.2 y hl x rfl
  have hpath : p.IsPath := Walk.IsPath.mk' (by rw [hp]; exact hnd)
  have hlen : p.length + 1 = (x :: t).length := by
    rw [← hp, Walk.length_support]
  refine ⟨y, Walk.cons hyx p, ?_, by simp [hlen]⟩
  rw [Walk.cons_isCycle_iff]
  refine ⟨hpath, fun he => ?_⟩
  rw [Sym2.eq_swap] at he
  have h1 := start_edge p hpath he
  have hy : p.getVert p.length = y := p.getVert_length
  have := hpath.getVert_injOn (show 1 ∈ {i | i ≤ p.length} by simp; omega)
    (show p.length ∈ {i | i ≤ p.length} by simp) (by rw [hy, ← h1])
  omega

structure Cy (G : SimpleGraph V) (c : ℕ) (f : ℕ → V) : Prop where
  three : 3 ≤ c
  per : ∀ t, f (t + c) = f t
  adj : ∀ t, G.Adj (f t) (f (t + 1))
  inj : ∀ i j, i < c → j < c → f i = f j → i = j
  long : ∀ l : List V, l.Nodup → CL G l → l.length ≤ c

variable {c : ℕ} {f : ℕ → V}

lemma Cy.mod (hD : Cy G c f) (t : ℕ) : f t = f (t % c) := by
  conv_lhs => rw [← Nat.mod_add_div t c]
  induction t / c with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hD.per, ih]

lemma Cy.eq_iff (hD : Cy G c f) (i j : ℕ) : f i = f j ↔ i % c = j % c := by
  have hc : 0 < c := by have := hD.three; omega
  constructor
  · intro h
    rw [hD.mod i, hD.mod j] at h
    exact hD.inj _ _ (Nat.mod_lt _ hc) (Nat.mod_lt _ hc) h
  · intro h
    rw [hD.mod i, hD.mod j, h]

lemma Cy.ne_of_window (hD : Cy G c f) {b i j : ℕ} (hi1 : b ≤ i) (hi2 : i < b + c) (hj1 : b ≤ j)
    (hj2 : j < b + c) (hij : i ≠ j) : f i ≠ f j := by
  intro h
  rw [hD.eq_iff] at h
  have hc : 0 < c := by have := hD.three; omega
  rcases Nat.lt_or_ge i j with hl | hl
  · have : (j - i) % c = 0 := by
      have := Nat.sub_mod_eq_zero_of_mod_eq h.symm
      exact this
    have h1 : 0 < j - i := by omega
    have h2 : j - i < c := by omega
    rw [Nat.mod_eq_of_lt h2] at this
    omega
  · have : (i - j) % c = 0 := Nat.sub_mod_eq_zero_of_mod_eq h
    have h1 : 0 < i - j := by omega
    have h2 : i - j < c := by omega
    rw [Nat.mod_eq_of_lt h2] at this
    omega

def up (f : ℕ → V) (s k : ℕ) : List V := (List.range' s k).map f

def dn (f : ℕ → V) (s k : ℕ) : List V := ((List.range' s k).map f).reverse

lemma chain_up (hD : Cy G c f) (s k : ℕ) : (up f s k).IsChain G.Adj := by
  induction k generalizing s with
  | zero => simp [up]
  | succ k ih =>
    cases k with
    | zero => simp [up]
    | succ k =>
      have := ih (s + 1)
      simp only [up, List.range'_succ, List.map_cons] at this ⊢
      exact List.IsChain.cons_cons (hD.adj s) this

@[simp] lemma up_length (s k : ℕ) : (up f s k).length = k := by simp [up]
@[simp] lemma dn_length (s k : ℕ) : (dn f s k).length = k := by simp [dn]

lemma up_head (s k : ℕ) : (up f s (k + 1)).head? = some (f s) := by
  simp [up, List.range'_succ]
lemma up_last (s k : ℕ) : (up f s (k + 1)).getLast? = some (f (s + k)) := by
  simp [up, List.getLast?_map, List.getLast?_range']
lemma nodup_map_window (hD : Cy G c f) (I : List ℕ) (b : ℕ) (hI : ∀ i ∈ I, b ≤ i ∧ i < b + c)
    (hnd : I.Nodup) : (I.map f).Nodup := by
  rw [List.nodup_map_iff_inj_on hnd]
  intro i hi j hj hij
  by_contra hne
  exact hD.ne_of_window (hI i hi).1 (hI i hi).2 (hI j hj).1 (hI j hj).2 hne hij

lemma reroute (hD : Cy G c f) (l O : List V) (I : List ℕ) (b : ℕ) (hperm : l.Perm (O ++ I.map f))
    (hcl : CL G l) (hO : O.Nodup) (hOff : ∀ x ∈ O, ∀ t, f t ≠ x)
    (hI : ∀ i ∈ I, b ≤ i ∧ i < b + c) (hInd : I.Nodup) : O.length + I.length ≤ c := by
  have hnd : l.Nodup := by
    rw [hperm.nodup_iff, List.nodup_append]
    refine ⟨hO, nodup_map_window hD I b hI hInd, ?_⟩
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    exact hOff x hx i hxy.symm
  have := hD.long l hnd hcl
  rw [hperm.length_eq, List.length_append, List.length_map] at this
  exact this

structure OffL (G : SimpleGraph V) (f : ℕ → V) (X : List V) : Prop where
  ne : X ≠ []
  nd : X.Nodup
  ch : X.IsChain G.Adj
  off : ∀ x ∈ X, ∀ t, f t ≠ x

lemma R1 (hD : Cy G c f) {X : List V} (hX : OffL G f X) {b j : ℕ} (hj : 1 ≤ j) (hjc : j ≤ c)
    (h1 : ∀ z ∈ X.head?, G.Adj (f b) z) (h2 : ∀ z ∈ X.getLast?, G.Adj z (f (b + j))) :
    X.length + 1 ≤ j := by
  obtain ⟨k, hk⟩ : ∃ k, c - j = k := ⟨_, rfl⟩
  have key := reroute hD (X ++ up f (b + j) (k + 1)) X (List.range' (b + j) (k + 1)) (b + 1)
    (by simp [up]) ?_ hX.nd hX.off ?_ List.nodup_range'
  · simp at key; omega
  · refine ⟨List.IsChain.append hX.ch (chain_up hD _ _) ?_, ?_⟩
    · intro x hx y hy
      rw [up_head] at hy; cases hy; exact h2 x hx
    · intro x hx y hy
      rw [List.getLast?_append, up_last] at hx
      simp at hx; subst hx
      have hb : f (b + j + k) = f b := by
        rw [show b + j + k = b + c by omega, hD.per]
      rw [hb]
      rw [List.head?_append] at hy
      obtain ⟨x0, l0, hx0⟩ := List.ne_nil_iff_exists_cons.mp hX.ne
      rw [hx0] at hy h1; simp at hy h1; subst hy; exact h1
  · intro i hi; simp at hi; omega

lemma OffL.head (hX : OffL G f X) : ∃ x0, X.head? = some x0 := by
  obtain ⟨x0, l0, rfl⟩ := List.ne_nil_iff_exists_cons.mp hX.ne
  exact ⟨x0, rfl⟩

def PH (G : SimpleGraph V) (f : ℕ → V) (x y : V) (K : ℕ) : Prop :=
  ∃ X : List V, OffL G f X ∧ K ≤ X.length ∧ (∀ z ∈ X.head?, G.Adj x z) ∧
    (∀ z ∈ X.getLast?, G.Adj z y)

lemma PH.symm {x y : V} {K : ℕ} (h : PH G f x y K) : PH G f y x K := by
  obtain ⟨X, hX, hK, h1, h2⟩ := h
  refine ⟨X.reverse, ⟨by simpa using hX.ne, List.nodup_reverse.mpr hX.nd, ?_, ?_⟩, by simpa, ?_, ?_⟩
  · rw [List.isChain_reverse]; exact hX.ch.imp (fun _ _ h => h.symm)
  · intro x hx; exact hX.off x (List.mem_reverse.mp hx)
  · intro z hz; rw [List.head?_reverse] at hz; exact (h2 z hz).symm
  · intro z hz; rw [List.getLast?_reverse] at hz; exact (h1 z hz).symm

def HP (G : SimpleGraph V) (H : Finset V) (x y : V) (X : List V) : Prop :=
  X.Nodup ∧ X.IsChain G.Adj ∧ (∀ z ∈ X, z ∈ H) ∧ X.head? = some x ∧ X.getLast? = some y

structure Comp (G : SimpleGraph V) (f : ℕ → V) (H : Finset V) : Prop where
  off : ∀ x ∈ H, ∀ t, f t ≠ x
  cl : ∀ x ∈ H, ∀ y, G.Adj x y → y ∈ H ∨ ∃ t, f t = y
  conn : ∀ x ∈ H, ∀ y ∈ H, ∃ X, HP G H x y X

variable {H : Finset V}

section count

variable [DecidableRel G.Adj]

end count

section degsum

variable [DecidableRel G.Adj]

end degsum

section link

variable [DecidableRel G.Adj]

structure Link (G : SimpleGraph V) (H : Finset V) (Q : List V) (R : ℕ → List V) (u : ℕ → V) :
    Prop where
  vl : VL G H Q
  r : ∀ i < Q.length, VL G H (R i) ∧ (R i).head? = Q[i]? ∧ (R i).getLast? = some (u i) ∧
    ∀ x ∈ R i, x ∈ Q → Q[i]? = some x
  disj : ∀ i < Q.length, ∀ j < Q.length, i ≠ j → ∀ x ∈ R i, x ∉ R j

lemma decomp (Q : List V) {a b : ℕ} (hab : a < b) (hb : b < Q.length) :
    ∃ Q1 M Q2, Q = Q1 ++ Q[a] :: (M ++ Q[b] :: Q2) ∧ M.length = b - a - 1 := by
  refine ⟨Q.take a, (Q.drop (a + 1)).take (b - a - 1), Q.drop (b + 1), ?_, ?_⟩
  · have e1 : Q.drop a = Q[a] :: Q.drop (a + 1) := List.drop_eq_getElem_cons (by omega)
    have e2 : (Q.drop (a + 1)).drop (b - a - 1) = Q[b] :: Q.drop (b + 1) := by
      rw [List.drop_drop, show a + 1 + (b - a - 1) = b by omega]
      exact List.drop_eq_getElem_cons hb
    calc Q = Q.take a ++ Q.drop a := (List.take_append_drop a Q).symm
      _ = Q.take a ++ Q[a] :: ((Q.drop (a + 1)).take (b - a - 1) ++
          (Q.drop (a + 1)).drop (b - a - 1)) := by rw [e1, List.take_append_drop]
      _ = _ := by rw [e2]
  · simp only [List.length_take, List.length_drop]; omega

lemma getLast?_cons_of {a x : V} {M : List V} (h : M.getLast? = some x) :
    (a :: M).getLast? = some x := by
  cases M with
  | nil => simp at h
  | cons m M' => rw [List.getLast?_cons_cons]; exact h

lemma ph_link (hC : Comp G f H) {Q : List V} {R : ℕ → List V} {u : ℕ → V}
    (hL : Link G H Q R u) {a b : ℕ} (hab : a < b) (hb : b < Q.length) {x y : V}
    (hx : G.Adj (u a) x) (hy : G.Adj (u b) y) : PH G f x y (b - a + 1) := by
  obtain ⟨Q1, M, Q2, hQ, hM⟩ := decomp Q hab hb
  obtain ⟨qa, hqa⟩ : ∃ qa, qa = Q[a] := ⟨_, rfl⟩
  obtain ⟨qb, hqb⟩ : ∃ qb, qb = Q[b] := ⟨_, rfl⟩
  rw [← hqa, ← hqb] at hQ
  have gqa : Q[a]? = some qa := by rw [hqa]; exact List.getElem?_eq_getElem _
  have gqb : Q[b]? = some qb := by rw [hqb]; exact List.getElem?_eq_getElem _
  obtain ⟨hRa, hRah, hRal, hRaQ⟩ := hL.r a (by omega)
  obtain ⟨hRb, hRbh, hRbl, hRbQ⟩ := hL.r b hb
  rw [gqa] at hRah hRaQ
  rw [gqb] at hRbh hRbQ
  have hdis := hL.disj a (by omega) b hb (by omega)
  obtain ⟨hQn, hQc, hQH⟩ := hL.vl
  rw [hQ] at hQn hQc hQH
  have hinf : (qa :: (M ++ [qb])) <:+: Q1 ++ qa :: (M ++ qb :: Q2) :=
    ⟨Q1, Q2, by simp⟩
  have hch : (qa :: (M ++ [qb])).IsChain G.Adj := chain_sub hQc hinf
  have hnd : (qa :: (M ++ [qb])).Nodup := hQn.sublist hinf.sublist
  have hMQ : ∀ z ∈ M, z ∈ Q := by
    intro z hz; rw [hQ]; simp [hz]
  have hMH : ∀ z ∈ M, z ∈ H := fun z hz => hQH z (by simp [hz])
  have hqaM : qa ∉ M := by
    intro h; exact (List.nodup_cons.mp hnd).1 (List.mem_append_left _ h)
  have hqbM : qb ∉ M := by
    intro h
    have := (List.nodup_cons.mp hnd).2
    rw [List.nodup_append] at this
    exact this.2.2 qb h qb (by simp) rfl
  have hMnd : M.Nodup := ((List.nodup_cons.mp hnd).2).sublist (List.sublist_append_left _ _)
  have hRane : R a ≠ [] := by intro h; rw [h] at hRah; simp at hRah
  refine ⟨(R a).reverse ++ (M ++ R b), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [hRane]
  · rw [List.nodup_append, List.nodup_append]
    refine ⟨List.nodup_reverse.mpr hRa.1, ⟨hMnd, hRb.1, ?_⟩, ?_⟩
    · intro z hz w hw hzw; subst hzw
      have := hRbQ z hw (hMQ z hz)
      exact hqbM (by cases this; exact hz)
    · intro z hz w hw hzw; subst hzw
      rw [List.mem_reverse] at hz
      rcases List.mem_append.mp hw with hw | hw
      · have := hRaQ z hz (hMQ z hw); cases this; exact hqaM hw
      · exact hdis z hz hw
  · rw [List.isChain_append, List.isChain_append]
    refine ⟨List.isChain_reverse.mpr (hRa.2.1.imp (fun _ _ h => h.symm)), ⟨?_, hRb.2.1, ?_⟩, ?_⟩
    · exact chain_sub hch ⟨[qa], [qb], by simp⟩
    · intro z hz w hw
      rw [hRbh] at hw; cases hw
      have h2 : ((qa :: M) ++ [qb]).IsChain G.Adj := by simpa using hch
      rw [List.isChain_append] at h2
      exact h2.2.2 z (getLast?_cons_of hz) qb (by simp)
    · intro z hz w hw
      rw [List.getLast?_reverse, hRah] at hz; cases hz
      have h1 := (List.isChain_cons.mp hch).1
      apply h1
      cases M with
      | nil => simp at hw ⊢; rw [hRbh] at hw; simpa using hw
      | cons m M' => simpa using hw
  · intro z hz t ht
    rcases List.mem_append.mp hz with hz | hz
    · exact hC.off z (hRa.2.2 z (List.mem_reverse.mp hz)) t ht
    · rcases List.mem_append.mp hz with hz | hz
      · exact hC.off z (hMH z hz) t ht
      · exact hC.off z (hRb.2.2 z hz) t ht
  · have h1 : 1 ≤ (R a).length := List.length_pos_iff.mpr hRane
    have h2 : 1 ≤ (R b).length := List.length_pos_iff.mpr (by intro h; rw [h] at hRbh; simp at hRbh)
    simp only [List.length_append, List.length_reverse]; omega
  · intro z hz
    have : ((R a).reverse ++ (M ++ R b)).head? = some (u a) := by
      rw [List.head?_append, List.head?_reverse, hRal]; rfl
    rw [this] at hz; cases hz; exact hx.symm
  · intro z hz
    have : ((R a).reverse ++ (M ++ R b)).getLast? = some (u b) := by
      rw [List.getLast?_append, List.getLast?_append, hRbl]; rfl
    rw [this] at hz; cases hz; exact hy

def Sx (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V) (u : ℕ → V) (p t : ℕ) : Finset ℕ :=
  (Finset.range p).filter (fun i => G.Adj (u i) (f t))

lemma gap (hD : Cy G c f) (hC : Comp G f H) {Q : List V} {R : ℕ → List V} {u : ℕ → V}
    (hL : Link G H Q R u) {x y : ℕ} (hxy : x < y) (hyc : y ≤ x + c)
    (hA : (Sx G f u Q.length x).Nonempty) (hB : (Sx G f u Q.length y).Nonempty) :
    (Sx G f u Q.length x).card + (Sx G f u Q.length y).card + 2 ≤ 2 * (y - x) := by
  set A := Sx G f u Q.length x with hAdef
  set B := Sx G f u Q.length y with hBdef
  have memA : ∀ i ∈ A, i < Q.length ∧ G.Adj (u i) (f x) := by
    intro i hi; simpa [hAdef, Sx] using hi
  have memB : ∀ i ∈ B, i < Q.length ∧ G.Adj (u i) (f y) := by
    intro i hi; simpa [hBdef, Sx] using hi
  have useR : ∀ K, PH G f (f x) (f y) K → K + 1 ≤ y - x := by
    intro K ⟨X, hX, hK, h1, h2⟩
    have := R1 hD hX (b := x) (j := y - x) (by omega) (by omega) h1
      (by rw [show x + (y - x) = y by omega]; exact h2)
    omega
  have pair : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → (a < b → b - a + 2 ≤ y - x) ∧ (b < a → a - b + 2 ≤ y - x) := by
    intro a ha b hb hab
    obtain ⟨ha1, ha2⟩ := memA a ha
    obtain ⟨hb1, hb2⟩ := memB b hb
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := useR _ (ph_link hC hL h hb1 ha2 hb2); omega
    · have := useR _ (ph_link hC hL h ha1 hb2 ha2).symm; omega
  set a1 := A.min' hA
  set a2 := A.max' hA
  set b1 := B.min' hB
  set b2 := B.max' hB
  have ha1 : a1 ∈ A := A.min'_mem hA
  have ha2 : a2 ∈ A := A.max'_mem hA
  have hb1 : b1 ∈ B := B.min'_mem hB
  have hb2 : b2 ∈ B := B.max'_mem hB
  have hcA : A.card ≤ a2 + 1 - a1 := by
    have : A ⊆ Finset.Icc a1 a2 := fun i hi =>
      Finset.mem_Icc.mpr ⟨A.min'_le i hi, A.le_max' i hi⟩
    have := Finset.card_le_card this; rwa [Nat.card_Icc] at this
  have hcB : B.card ≤ b2 + 1 - b1 := by
    have : B ⊆ Finset.Icc b1 b2 := fun i hi =>
      Finset.mem_Icc.mpr ⟨B.min'_le i hi, B.le_max' i hi⟩
    have := Finset.card_le_card this; rwa [Nat.card_Icc] at this
  have o1 : a1 ≤ a2 := A.min'_le a2 ha2
  have o2 : b1 ≤ b2 := B.min'_le b2 hb2
  by_cases e1 : a1 = b2
  · by_cases e2 : a2 = b1
    · -- all four coincide: single indices
      have hA1 : A.card ≤ 1 := by omega
      have hB1 : B.card ≤ 1 := by omega
      obtain ⟨hi1, hi2⟩ := memA a1 ha1
      obtain ⟨-, hi3⟩ := memB b2 hb2
      rw [← e1] at hi3
      have : 2 ≤ y - x := by
        have := useR 1 ⟨[u a1], ⟨by simp, by simp, by simp, fun z hz t ht => ?_⟩, by simp,
          by intro z hz; simp at hz; subst hz; exact hi2.symm,
          by intro z hz; simp at hz; subst hz; exact hi3⟩
        · omega
        · simp at hz; subst hz
          obtain ⟨hR, hRh, hRl, -⟩ := hL.r a1 hi1
          exact hC.off _ (hR.2.2 _ (List.mem_of_getLast? hRl)) t ht
      omega
    · have := pair a2 ha2 b1 hb1 e2; omega
  · by_cases e2 : a2 = b1
    · have := pair a1 ha1 b2 hb2 e1; omega
    · have := pair a1 ha1 b2 hb2 e1; have := pair a2 ha2 b1 hb1 e2; omega

end link

section resid

variable [DecidableRel G.Adj]

end resid

section linked

variable [DecidableRel G.Adj]

end linked

section cyc

end cyc

section main

variable [DecidableRel G.Adj]

end main

section glue

variable [DecidableRel G.Adj]

end glue

end OMA.BondyK

end

section
open SimpleGraph Finset OMA.BondyK

namespace OMA.CycleLinkage

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}

private theorem crossing_length {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (hm : 2 ≤ m) (limit : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ m)
    {i j : ℕ} (ij : i ≤ j) (hj : j < p.length)
    (blue : G.Adj (p.support.getD i x) y)
    (red : G.Adj x (p.support.getD (j+1) x)) :
    p.support.length - j + i ≤ m := by
  let l := p.support
  have len : l.length = p.length + 1 := p.length_support
  have hi : i < l.length := by omega
  have hj' : j+1 < l.length := by omega
  let a := l.take (i+1)
  let b := l.drop (j+1)
  have ha : a.getLast? = some (l.getD i x) := getLast?_take_getD hi
  have hb : b.getLast? = some y := by
    rw [List.getLast?_drop, if_neg (by omega : ¬l.length ≤ j+1)]
    exact List.getLast?_eq_some_getLast (p.support_ne_nil) |>.trans (by rw [Walk.getLast_support])
  have headA : a.head? = some x := by
    simp only [a, List.head?_take, Nat.add_one_ne_zero, if_false]
    change p.support.head? = some x
    rw [← p.cons_tail_support]; rfl
  have headB : b.head? = some (l.getD (j+1) x) := by
    simp only [b, List.head?_drop]
    exact getElem?_getD hj'
  have lengthEq : (a ++ b.reverse).length = p.support.length - j + i := by
    simp only [a,b,List.length_append,List.length_reverse,List.length_take,List.length_drop]
    change min (i+1) l.length + (l.length - (j+1)) = l.length - j + i
    omega
  by_cases large : 3 ≤ (a ++ b.reverse).length
  · have nd := hp.support_nodup
    have dis := List.disjoint_take_drop nd (show i+1 ≤ j+1 by omega)
    have simple : (a ++ b.reverse).Nodup := by
      rw [List.nodup_append]
      exact ⟨nd.sublist (List.take_sublist ..), List.nodup_reverse.mpr (nd.sublist (List.drop_sublist ..)),
        fun u hu v hv eq => dis hu (eq ▸ List.mem_reverse.mp hv)⟩
    have chain := p.isChain_adj_support
    have circ : CL G (a ++ b.reverse) := by
      refine ⟨chain_join (chain.take _) (chain.drop _) ha hb blue, ?_⟩
      intro u hu v hv
      rw [List.getLast?_append, List.getLast?_reverse, headB] at hu
      rw [List.head?_append, headA] at hv
      change some (l.getD (j+1) x) = some u at hu
      change some x = some v at hv
      rw [← Option.some.inj hu, ← Option.some.inj hv]
      exact red.symm
    obtain ⟨z,c,cycle,eq⟩ := cycle_of_CL _ simple circ large
    simpa only [eq,lengthEq] using limit z c cycle
  · omega

/-- If a blue position precedes a red position, the two endpoint degrees
on the path fit in the circumference. The cut positions exclude the
uncoloured gap between a consecutive blue and red. -/
theorem endpoint_of_crossing [DecidableRel G.Adj] (hm : 2 ≤ m)
    (limit : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ m)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (large : m < p.support.length)
    (crossing : ∃ i j, i ≤ j ∧ j < p.length ∧ G.Adj (p.support.getD i x) y ∧
      G.Adj x (p.support.getD (j+1) x)) :
    (G.neighborFinset x ∩ p.support.toFinset).card +
      (G.neighborFinset y ∩ p.support.toFinset).card ≤ m := by
  classical
  let l := p.support
  let R := (range p.length).filter (fun j => G.Adj x (l.getD (j+1) x))
  let B := (range p.length).filter (fun i => G.Adj (l.getD i x) y)
  have len : l.length = p.length + 1 := p.length_support
  have hR {j} : j ∈ R ↔ j < p.length ∧ G.Adj x (l.getD (j+1) x) := by simp [R]
  have hB {i} : i ∈ B ↔ i < p.length ∧ G.Adj (l.getD i x) y := by simp [B]
  have xcount : (G.neighborFinset x ∩ l.toFinset).card ≤ R.card := by
    apply le_trans (card_le_card (t := R.image (fun j => l.getD (j+1) x)) ?_) card_image_le
    intro v h
    obtain ⟨adj,mem⟩ := mem_inter.mp h
    obtain ⟨j,hj,hv⟩ := exists_getD (d := x) (List.mem_toFinset.mp mem)
    have h0 : l.getD 0 x = x := by change p.support.getD 0 x = x; rw [← p.cons_tail_support]; rfl
    have nz : j ≠ 0 := by rintro rfl; exact (G.mem_neighborFinset .. |>.mp adj).ne (h0.symm.trans hv)
    have e : j-1+1=j := by omega
    exact mem_image.mpr ⟨j-1,hR.mpr ⟨by omega,by rw [e,hv]; exact (G.mem_neighborFinset ..).mp adj⟩,by rwa [e]⟩
  have ycount : (G.neighborFinset y ∩ l.toFinset).card ≤ B.card := by
    apply le_trans (card_le_card (t := B.image (fun i => l.getD i x)) ?_) card_image_le
    intro v h
    obtain ⟨adj,mem⟩ := mem_inter.mp h
    obtain ⟨i,hi,hv⟩ := exists_getD (d := x) (List.mem_toFinset.mp mem)
    have last : l.getD p.length x = y := by
      rw [List.getD_eq_getElem _ _ (by omega), ← p.getVert_eq_support_getElem (le_refl _)]
      exact p.getVert_length
    have ne : i ≠ p.length := by
      rintro rfl
      exact (G.mem_neighborFinset .. |>.mp adj).ne (last.symm.trans hv)
    exact mem_image.mpr ⟨i,hB.mpr ⟨by omega, by rw [hv]; exact ((G.mem_neighborFinset ..).mp adj).symm⟩,hv⟩
  have dis : Disjoint R B := disjoint_left.mpr (by
    intro j hr hb
    have le := crossing_length p hp hm limit (le_refl j) (hR.mp hr).1 (hB.mp hb).2 (hR.mp hr).2
    have lt : j < p.support.length := by have := (hR.mp hr).1; rw [Walk.length_support]; omega
    omega)
  obtain ⟨i,j,hij,hj,hblue,hred⟩ := crossing
  have hiB : i ∈ B := hB.mpr ⟨by omega,hblue⟩
  have hjR : j ∈ R := hR.mpr ⟨hj,hred⟩
  let rights := R.filter (i ≤ ·)
  have jr : j ∈ rights := mem_filter.mpr ⟨hjR,hij⟩
  let r := rights.min' ⟨_,jr⟩
  have rmem : r ∈ rights := min'_mem .. 
  obtain ⟨rR,hir⟩ := mem_filter.mp rmem
  let lefts := B.filter (· ≤ r)
  have il : i ∈ lefts := mem_filter.mpr ⟨hiB,hir⟩
  let b := lefts.max' ⟨_,il⟩
  have bmem : b ∈ lefts := max'_mem ..
  obtain ⟨bB,hbr⟩ := mem_filter.mp bmem
  have hib : i ≤ b := le_max' _ _ il
  have sub : R ∪ B ⊆ range (b+1) ∪ Ico r p.length := by
    intro k hk
    by_cases low : k ≤ b
    · exact mem_union_left _ (mem_range.mpr (by omega))
    apply mem_union_right
    rcases mem_union.mp hk with h | h
    · exact mem_Ico.mpr ⟨min'_le _ _ (mem_filter.mpr ⟨h,by omega⟩ : k ∈ rights), (hR.mp h).1⟩
    · have high : r < k := by
        by_contra! e
        exact low (le_max' _ _ (mem_filter.mpr ⟨h,e⟩ : k ∈ lefts))
      exact mem_Ico.mpr ⟨high.le,(hB.mp h).1⟩
  have cells := (card_le_card sub).trans (card_union_le ..)
  rw [card_union_of_disjoint dis, card_range, Nat.card_Ico] at cells
  have bound := crossing_length p hp hm limit hbr (hR.mp rR).1 (hB.mp bB).2 (hR.mp rR).2
  have hr := (hR.mp rR).1
  change (G.neighborFinset x ∩ l.toFinset).card + (G.neighborFinset y ∩ l.toFinset).card ≤ m
  rw [Walk.length_support] at bound
  omega

end OMA.CycleLinkage
end

section
open SimpleGraph Finset OMA.BondyK

namespace OMA.CycleLinkage

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Project a walk through a vertex identification, omitting collapsed steps. -/
private theorem project_walk {W : Type*} (f : V → W) {u v : V} (p : G.Walk u v) :
    ∃ q : (G.map f).Walk (f u) (f v), ∀ z ∈ q.support, ∃ w ∈ p.support, f w = z := by
  classical
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | @cons x y v e p ih =>
    obtain ⟨q,hq⟩ := ih
    by_cases eq : f x = f y
    · refine ⟨q.copy eq.symm rfl, ?_⟩
      intro z hz
      rw [Walk.support_copy] at hz
      obtain ⟨w,hw,rfl⟩ := hq z hz
      exact ⟨w,List.mem_cons_of_mem _ hw,rfl⟩
    · refine ⟨q.cons (map_adj_apply' e eq), ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨x, List.mem_cons_self, rfl⟩
      obtain ⟨w,hw,rfl⟩ := hq z hz
      exact ⟨w,List.mem_cons_of_mem _ hw,rfl⟩

private theorem meets_separator {T U S : Finset V} (sep : Sep G T U S)
    {x y : V} (hx : x ∈ T) (hy : y ∈ U) (p : G.Walk x y) :
    ∃ w ∈ p.support, w ∈ S := by
  apply sep_chain sep p.isChain_adj_support
  · refine ⟨x,hx,?_⟩
    rw [← p.cons_tail_support]; rfl
  · exact ⟨y,hy,(List.getLast?_eq_some_getLast p.support_ne_nil).trans (by rw [Walk.getLast_support])⟩

/-- Collapse each of two disjoint terminal regions to a vertex. Menger in
the image gives two disjoint connectors, with one end in each of the two
specified classes on both sides. The middle walk survives deletion of
either collapsed region. -/
theorem anchored_connectors (conn : G.IsKConnected 2)
    (L R : Finset V) (apart : Disjoint L R) {x y a b : V} (hx : x ∈ L) (hy : y ∈ R)
    (mid : G.Walk a b) (outside : ∀ z ∈ mid.support, z ∉ L ∧ z ∉ R) :
    let f := fun v => if v ∈ L then x else if v ∈ R then y else v
    ∃ P : Fin 2 → List V, (∀ i, ABP (G.map f) {x,a} {y,b} (P i) ∧
      (∀ z ∈ (P i).tail, z ∉ ({x,a}:Finset V)) ∧
      (∀ z ∈ (P i).dropLast, z ∉ ({y,b}:Finset V))) ∧
      ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j := by
  classical
  intro f
  apply menger_trim
  intro S sep
  by_contra! small
  have fy : f y = y := by simp [f,(show y ∉ L from fun h => disjoint_left.mp apart h hy),hy]
  have fx : f x = x := by simp [f,hx]
  have fixed (z : V) (hz : z ∈ mid.support) : f z = z := by
    obtain ⟨hl,hr⟩ := outside z hz
    simp [f,hl,hr]
  by_cases port : x ∈ S ∨ y ∈ S
  · obtain ⟨q,hq⟩ := project_walk f mid
    have ha := fixed a mid.start_mem_support
    have hb := fixed b mid.end_mem_support
    obtain ⟨z,hz,hs⟩ := meets_separator sep (by simp [ha] : f a ∈ ({x,a}:Finset V))
      (by simp [hb] : f b ∈ ({y,b}:Finset V)) q
    obtain ⟨w,hw,rfl⟩ := hq z hz
    rw [fixed w hw] at hs
    obtain ⟨hl,hr⟩ := outside w hw
    have same {v} (hv : v ∈ S) : w=v := by
      by_contra ne
      have n := card_le_card (show ({w,v}:Finset V) ⊆ S by
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption)
      rw [card_pair ne] at n
      omega
    rcases port with h | h
    · exact hl (same h ▸ hx)
    · exact hr (same h ▸ hy)
  · push Not at port
    obtain ⟨p⟩ := (conn.2 S small).preconnected ⟨x,port.1⟩ ⟨y,port.2⟩
    let w := p.map (Embedding.induce (G := G) ((S:Set V)ᶜ)).toHom
    obtain ⟨q,hq⟩ := project_walk f w
    obtain ⟨z,hz,hs⟩ := meets_separator sep (by change f x ∈ ({x,a}:Finset V); simp [fx])
      (by change f y ∈ ({y,b}:Finset V); simp [fy]) q
    obtain ⟨v,hv,rfl⟩ := hq z hz
    have clear : v ∉ S := by
      change v ∈ (p.map _).support at hv
      rw [Walk.support_map] at hv
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hv
      exact z.2
    by_cases hl : v ∈ L
    · exact port.1 (by simpa [f,hl] using hs)
    by_cases hr : v ∈ R
    · exact port.2 (by simpa [f,hl,hr] using hs)
    exact clear (by simpa [f,hl,hr] using hs)

private theorem lift_chain {W : Type*} (f : V → W) :
    ∀ l : List W, l.IsChain (G.map f).Adj →
      (∀ z ∈ l, ∃ w, f w = z) →
      (∀ z ∈ l.tail.dropLast, ∀ u v, f u = z → f v = z → u = v) →
      ∃ q : List V, q.IsChain G.Adj ∧ q.map f = l
  | [],_,_,_ => ⟨[], List.isChain_nil,rfl⟩
  | [z],_,image,_ => by
    obtain ⟨w,hw⟩ := image z (by simp)
    exact ⟨[w],List.isChain_singleton _,by simp [hw]⟩
  | [x,y],chain,_,_ => by
    have adj := (List.isChain_cons_cons.mp chain).1
    obtain ⟨_,u,v,e,rfl,rfl⟩ := (map_adj' f G x y).mp adj
    exact ⟨[u,v],by simpa using e,rfl⟩
  | x :: y :: z :: t,chain,image,one => by
    obtain ⟨adj,rest⟩ := List.isChain_cons_cons.mp chain
    obtain ⟨q,hq,mapq⟩ := lift_chain f (y::z::t) rest
      (fun v hv => image v (List.mem_cons_of_mem _ hv))
      (fun v hv => one v (List.mem_cons_of_mem y hv))
    obtain ⟨_,u,v,e,hu,hv⟩ := (map_adj' f G x y).mp adj
    cases q with
    | nil => simp at mapq
    | cons w q =>
      have e1 := (List.cons.inj mapq).1
      have vy := one y (by simp) v w hv e1
      exact ⟨u::w::q,List.isChain_cons_cons.mpr ⟨vy ▸ e,hq⟩,by rw [List.map_cons,mapq,hu]⟩

/-- Two internally trimmed disjoint paths in the original graph, meeting
the prescribed inner boundary vertex on each side. The other endpoints
can be chosen anywhere in their respective terminal regions. -/
theorem anchored_paths (conn : G.IsKConnected 2)
    (L R : Finset V) (apart : Disjoint L R) {x y a b : V} (hx : x ∈ L) (hy : y ∈ R)
    (mid : G.Walk a b) (outside : ∀ z ∈ mid.support, z ∉ L ∧ z ∉ R) :
    ∃ P : Fin 2 → List V,
      (∀ i, ABP G (insert a L) (insert b R) (P i) ∧
        (∀ z ∈ (P i).tail, z ∉ insert a L) ∧ (∀ z ∈ (P i).dropLast, z ∉ insert b R)) ∧
      (∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j) ∧
      (∃ i, (P i).head? = some a) ∧ (∃ i, (P i).getLast? = some b) := by
  classical
  let f := fun v => if v ∈ L then x else if v ∈ R then y else v
  have ha := outside a mid.start_mem_support
  have hb := outside b mid.end_mem_support
  have noY : y ∉ L := fun h => disjoint_left.mp apart h hy
  have xy : x ≠ y := fun eq => noY (eq ▸ hx)
  have one {z w : V} (hz : z ≠ x) (hz' : z ≠ y) (eq : f w=z) : w=z := by
    dsimp [f] at eq
    split_ifs at eq with h h
    · exact (hz eq.symm).elim
    · exact (hz' eq.symm).elim
    · exact eq
  have left {v} : f v ∈ ({x,a}:Finset V) ↔ v ∈ insert a L := by
    by_cases hl : v ∈ L
    · simp [f,hl]
    by_cases hr : v ∈ R
    · have va : v ≠ a := fun eq => ha.2 (eq ▸ hr)
      have ya : y ≠ a := fun eq => ha.2 (eq ▸ hy)
      simp [f,hl,hr,xy.symm,va,ya]
    · have vx : v ≠ x := fun eq => hl (eq ▸ hx)
      simp [f,hl,hr,vx]
  have right {v} : f v ∈ ({y,b}:Finset V) ↔ v ∈ insert b R := by
    by_cases hl : v ∈ L
    · have vr : v ∉ R := fun h => disjoint_left.mp apart hl h
      have vb : v ≠ b := fun eq => hb.1 (eq ▸ hl)
      have xb : x ≠ b := fun eq => hb.1 (eq ▸ hx)
      simp [f,hl,vr,xy,vb,xb]
    by_cases hr : v ∈ R
    · simp [f,hl,hr]
    · have vy : v ≠ y := fun eq => hr (eq ▸ hy)
      simp [f,hl,hr,vy]
  obtain ⟨Q,props,dis⟩ := anchored_connectors conn L R apart hx hy mid outside
  have hq (i : Fin 2) : ABP (G.map f) {x,a} {y,b} (Q i) := (props i).1
  have lift (i : Fin 2) : ∃ p : List V, p.IsChain G.Adj ∧ p.map f = Q i := by
    apply lift_chain f _ (hq i).2.1
    · intro z hz
      by_cases far : z=x ∨ z=y
      · rcases far with eq | eq
        · exact ⟨x,by simp [f,hx,eq]⟩
        · exact ⟨y,by simp [f,noY,hy,eq]⟩
      by_cases interior : z ∈ (Q i).tail
      · obtain ⟨u,hu⟩ := (hq i).2.2.1
        obtain ⟨hu,head⟩ := hu
        obtain ⟨t,eq⟩ := List.head?_eq_some_iff.mp head
        have ch := (hq i).2.1
        rw [eq] at ch interior
        have step : ∀ t : List V, ∀ u, (u::t).IsChain (G.map f).Adj →
            ∀ z ∈ t, ∃ w, f w = z := by
          intro t
          induction t with
          | nil => simp
          | cons v t ih =>
            intro u chain z hz
            obtain ⟨adj,rest⟩ := List.isChain_cons_cons.mp chain
            rcases List.mem_cons.mp hz with rfl | hz
            · obtain ⟨_,u',v',_,_,e⟩ := (map_adj' f G u z).mp adj
              exact ⟨v',e⟩
            · exact ih v rest z hz
        exact step t u ch z interior
      · obtain ⟨u,hu,head⟩ := (hq i).2.2.1
        obtain ⟨t,eq⟩ := List.head?_eq_some_iff.mp head
        rw [eq] at hz interior
        have same := (List.mem_cons.mp hz).resolve_right interior
        subst z
        rcases mem_insert.mp hu with eu | hu
        · exact ⟨x,by simp [f,hx,eu]⟩
        · have e := mem_singleton.mp hu
          exact ⟨a,by simp [f,ha,e]⟩
    · intro z hz u v hu hv
      have lt := (props i).2.1 z (List.mem_of_mem_dropLast hz)
      have rt := (props i).2.2 z (by
        have h : (Q i).tail.dropLast = (Q i).dropLast.tail := by
          cases Q i with
          | nil => rfl
          | cons z t => cases t <;> rfl
        exact List.mem_of_mem_tail (h ▸ hz))
      have nx : z ≠ x := fun e => lt (e ▸ mem_insert_self ..)
      have ny : z ≠ y := fun e => rt (e ▸ mem_insert_self ..)
      exact (one nx ny hu).trans (one nx ny hv).symm
  choose P ch mapP using lift
  have toQ {i z} (h : z ∈ P i) : f z ∈ Q i := mapP i ▸ List.mem_map_of_mem h
  have path (i) : ABP G (insert a L) (insert b R) (P i) := by
    obtain ⟨nd,_,⟨u,hu,head⟩,⟨v,hv,last⟩⟩ := hq i
    rw [← mapP i,List.head?_map] at head
    rw [← mapP i,List.getLast?_map] at last
    obtain ⟨u',head',eq⟩ := Option.map_eq_some_iff.mp head
    obtain ⟨v',last',eq'⟩ := Option.map_eq_some_iff.mp last
    exact ⟨List.Nodup.of_map f (mapP i ▸ nd),ch i,⟨u',left.mp (eq ▸ hu),head'⟩,
      ⟨v',right.mp (eq' ▸ hv),last'⟩⟩
  have disP (i j) (ne : i ≠ j) (z) (hi : z ∈ P i) (hj : z ∈ P j) : False :=
    dis i j ne _ (toQ hi) (toQ hj)
  refine ⟨P,fun i => ⟨path i,?_,?_⟩,disP,?_,?_⟩
  · intro z hz h
    apply (props i).2.1 (f z) _ (left.mpr h)
    rw [← mapP i, ← List.map_tail]
    exact List.mem_map_of_mem hz
  · intro z hz h
    apply (props i).2.2 (f z) _ (right.mpr h)
    rw [← mapP i, ← List.map_dropLast]
    exact List.mem_map_of_mem hz
  · by_contra! neg
    have all (i : Fin 2) : x ∈ Q i := by
      obtain ⟨v,h,head⟩ := (path i).2.2.1
      have vl := (mem_insert.mp h).resolve_left (fun e => neg i (e ▸ head))
      have := toQ (List.mem_of_head? head)
      simpa [f,vl] using this
    exact dis 0 1 (by decide) x (all 0) (all 1)
  · by_contra! neg
    have all (i : Fin 2) : y ∈ Q i := by
      obtain ⟨v,h,last⟩ := (path i).2.2.2
      have vr := (mem_insert.mp h).resolve_left (fun e => neg i (e ▸ last))
      have nl : v ∉ L := fun hl => disjoint_left.mp apart hl vr
      have := toQ (List.mem_of_getLast? last)
      simpa [f,nl,vr] using this
    exact dis 0 1 (by decide) y (all 0) (all 1)

end OMA.CycleLinkage
end

section
open SimpleGraph Finset OMA.BondyK

namespace OMA.CycleLinkage

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem walk_with_support {l : List V} (chain : l.IsChain G.Adj)
    {x y : V} (head : l.head? = some x) (last : l.getLast? = some y) :
    ∃ w : G.Walk x y, w.support = l := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp head
  obtain ⟨v,w,hw,hv⟩ := walk_of_chain t x chain
  rw [last] at hv
  cases Option.some.inj hv
  exact ⟨w,hw⟩

/-- Reroute a terminal interval from any vertex other than its last
vertex. Only nonneighbours of its first vertex are skipped. -/
theorem interval_spokes {l : List V} {x a u : V} (simple : l.Nodup)
    (chain : l.IsChain G.Adj) (head : l.head? = some x) (last : l.getLast? = some a)
    (spoke : G.Adj x a) (hu : u ∈ l) (ne : u ≠ a) :
    ∃ w : G.Walk u a, w.IsPath ∧ (∀ z ∈ w.support, z ∈ l) ∧ x ∈ w.support ∧
      ∀ z ∈ l, G.Adj x z → z ∈ w.support := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem hu
  have eq : s ++ u::t = (s ++ [u]) ++ t := by simp
  have ht : t ≠ [] := by
    intro e
    rw [e] at last
    simp at last
    exact ne last
  have endT : t.getLast? = some a := by
    rw [eq,List.getLast?_append_of_ne_nil _ ht] at last
    exact last
  obtain ⟨d,v,e,split,adj,skip⟩ := exists_first (G.Adj x) t
    ⟨a,List.mem_of_getLast? endT,spoke⟩
  let left := s ++ [u]
  let right := v :: e
  have parts : s ++ u::t = left ++ (d ++ right) := by simp [left,right,split]
  rw [parts] at simple chain head last
  obtain ⟨ndL,_,dis⟩ := List.nodup_append.mp simple
  have ndR := (List.nodup_append.mp (List.nodup_append.mp simple).2.1).2.1
  have nr : right ≠ [] := List.cons_ne_nil v e
  have nl : left ≠ [] := by simp [left]
  have hl : left.head? = some x := by
    rwa [List.head?_append_of_ne_nil _ nl] at head
  have hr : right.getLast? = some a := by
    rwa [List.getLast?_append_of_ne_nil _ (by simp [right]),List.getLast?_append_of_ne_nil _ nr] at last
  let route := left.reverse ++ right
  have rchain : route.IsChain G.Adj := by
    refine List.isChain_append.mpr ⟨chain_rev chain.left_of_append,
      chain.right_of_append.right_of_append,?_⟩
    intro z hz w hw
    rw [List.getLast?_reverse,hl] at hz
    change some v = some w at hw
    rwa [← Option.some.inj hz, ← Option.some.inj hw]
  have rnd : route.Nodup := List.nodup_append.mpr
    ⟨List.nodup_reverse.mpr ndL,ndR,fun z hz w hw eq => dis z (List.mem_reverse.mp hz)
      w (List.mem_append_right d hw) eq⟩
  have rh : route.head? = some u := by simp [route,left,List.head?_append,List.head?_reverse]
  have rt : route.getLast? = some a := by simpa [route,List.getLast?_append_of_ne_nil _ nr] using hr
  obtain ⟨w,hw⟩ := walk_with_support rchain rh rt
  refine ⟨w,Walk.IsPath.mk' (hw ▸ rnd),?_,?_,?_⟩
  · intro z hz
    rw [hw] at hz
    rw [parts]
    rcases List.mem_append.mp hz with h | h
    · exact List.mem_append_left _ (List.mem_reverse.mp h)
    · exact List.mem_append_right _ (List.mem_append_right _ h)
  · rw [hw]; exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_of_head? hl))
  · intro z hz hadj
    rw [parts] at hz
    rw [hw]
    rcases List.mem_append.mp hz with h | h
    · exact List.mem_append_left _ (List.mem_reverse.mpr h)
    rcases List.mem_append.mp h with h | h
    · exact (skip z h hadj).elim
    · exact List.mem_append_right _ h

theorem interval_priced [DecidableRel G.Adj] {S : Finset V} {l : List V} {x a u : V}
    (simple : l.Nodup) (chain : l.IsChain G.Adj) (head : l.head? = some x)
    (last : l.getLast? = some a) (spoke : G.Adj x a) (hu : u ∈ l) (ne : u ≠ a)
    (covers : ∀ z ∈ S, G.Adj x z → z ∈ l) :
    ∃ w : G.Walk u a, w.IsPath ∧ (∀ z ∈ w.support, z ∈ l) ∧
      (G.neighborFinset x ∩ S).card ≤ w.length := by
  obtain ⟨w,hw,hsub,hx,neighbors⟩ := interval_spokes simple chain head last spoke hu ne
  refine ⟨w,hw,hsub,?_⟩
  have sub : insert x (G.neighborFinset x ∩ S) ⊆ w.support.toFinset := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact List.mem_toFinset.mpr hx
    obtain ⟨adj,mem⟩ := mem_inter.mp hz
    have hadj := (G.mem_neighborFinset ..).mp adj
    exact List.mem_toFinset.mpr (neighbors z (covers z mem hadj) hadj)
  have c := card_le_card sub
  rw [card_insert_of_notMem (by simp),List.toFinset_card_of_nodup hw.support_nodup,
    Walk.length_support] at c
  omega

private theorem start_clear {u v : V} {p : G.Walk u v} (hp : p.IsPath) : u ∉ p.support.tail := by
  have nd := hp.support_nodup
  rw [← p.cons_tail_support] at nd
  exact (List.nodup_cons.mp nd).1

/-- Close two interval paths with two disjoint connectors. The intervals
may meet at the junction of a trivial connector. -/
theorem connector_cycle_bound {s a b t : V} (left : G.Walk s a) (inner : G.Walk a b)
    (right : G.Walk b t) (outer : G.Walk s t) (hl : left.IsPath) (hi : inner.IsPath)
    (hr : right.IsPath) (ho : outer.IsPath) (A B : Finset V)
    (inA : ∀ z ∈ left.support, z ∈ A) (inB : ∀ z ∈ right.support, z ∈ B)
    (ia : ∀ z ∈ inner.support, z ∈ A → z=a) (ib : ∀ z ∈ inner.support, z ∈ B → z=b)
    (oa : ∀ z ∈ outer.support, z ∈ A → z=s) (ob : ∀ z ∈ outer.support, z ∈ B → z=t)
    (apart : outer.support.Disjoint inner.support) (overlap : ∀ z ∈ A, z ∈ B → z=b)
    {m : ℕ} (hm : 2 ≤ m) (limit : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ m) :
    left.length + right.length ≤ m := by
  by_contra! bad
  have li := OMA.CycleIncidence.join_simple hl hi (by
    intro z hz hz'
    exact start_clear hi (ia z (List.mem_of_mem_tail hz') (inA z hz) ▸ hz'))
  have lir := OMA.CycleIncidence.join_simple li hr (by
    intro z hz hz'
    have hB := inB z (List.mem_of_mem_tail hz')
    rcases (left.mem_support_append_iff inner).mp hz with h | h
    · exact start_clear hr (overlap z (inA z h) hB ▸ hz')
    · exact start_clear hr (ib z h hB ▸ hz'))
  let long := (left.append inner).append right
  have dis : long.support.tail.Disjoint outer.reverse.support.tail := by
    intro z hz hz'
    have hOuter : z ∈ outer.support := by simpa using List.mem_of_mem_tail hz'
    have h := List.mem_of_mem_tail hz
    rcases ((left.append inner).mem_support_append_iff right).mp h with h | h
    · rcases (left.mem_support_append_iff inner).mp h with h | h
      · have eq := oa z hOuter (inA z h)
        subst z
        exact start_clear (p := long) lir hz
      · exact apart hOuter h
    · exact start_clear ho.reverse (ob z hOuter (inB z h) ▸ hz')
  have big : 1 < long.length := by dsimp [long]; simp only [Walk.length_append]; omega
  have cycle := lir.isCycle_append ho.reverse dis (Or.inl big)
  have bound := limit _ _ cycle
  simp only [Walk.length_append,Walk.length_reverse] at bound
  omega

end OMA.CycleLinkage
end

section
open SimpleGraph Finset OMA.BondyK

namespace OMA.CycleLinkage

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}

/-- Price the two interval paths on opposite sides of a central segment.
If the boundary vertices coincide the connector at that vertex is trivial. -/
theorem separated_bound (conn : G.IsKConnected 2) (hm : 2 ≤ m)
    (limit : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ m)
    (L R : Finset V) (apart : Disjoint L R) {x y a b : V} (hx : x ∈ L) (hy : y ∈ R)
    (mid : G.Walk a b) (outside : ∀ z ∈ mid.support, z ∉ L ∧ z ∉ R)
    {dx dy : ℕ}
    (left : ∀ u ∈ L, ∃ p : G.Walk u a, p.IsPath ∧ (∀ z ∈ p.support, z ∈ insert a L) ∧ dx ≤ p.length)
    (right : ∀ v ∈ R, ∃ p : G.Walk v b, p.IsPath ∧ (∀ z ∈ p.support, z ∈ insert b R) ∧ dy ≤ p.length) :
    dx + dy ≤ m := by
  obtain ⟨P,props,dis,⟨i,hi⟩,⟨j,hj⟩⟩ := anchored_paths conn L R apart hx hy mid outside
  have ha := outside a mid.start_mem_support
  have hb := outside b mid.end_mem_support
  let o : Fin 2 := if i=0 then 1 else 0
  have ne : o ≠ i := by fin_cases i <;> decide
  have ij : j=i ∨ j=o := by fin_cases i <;> fin_cases j <;> decide
  have realize (k : Fin 2) :
      ∃ s t, ∃ w : G.Walk s t, w.support = P k ∧ w.IsPath ∧ s ∈ insert a L ∧ t ∈ insert b R ∧
        (P k).head? = some s ∧ (P k).getLast? = some t ∧
        (∀ z ∈ w.support, z ∈ insert a L → z=s) ∧
        (∀ z ∈ w.support, z ∈ insert b R → z=t) := by
    obtain ⟨⟨nd,chain,⟨s,hs,head⟩,⟨t,ht,last⟩⟩,ta,db⟩ := props k
    obtain ⟨w,hw⟩ := walk_with_support chain head last
    refine ⟨s,t,w,hw,Walk.IsPath.mk' (hw ▸ nd),hs,ht,head,last,?_,?_⟩
    · intro z hz hzA
      rw [hw] at hz
      obtain ⟨l,eq⟩ := List.head?_eq_some_iff.mp head
      rw [eq] at hz ta
      exact (List.mem_cons.mp hz).resolve_right (fun h => ta z h hzA)
    · intro z hz hzB
      rw [hw] at hz
      obtain ⟨l,eq⟩ := List.getLast?_eq_some_iff.mp last
      rw [eq,List.dropLast_concat] at db
      rw [eq,List.mem_append,List.mem_singleton] at hz
      exact hz.resolve_left (fun h => db z h hzB)
  obtain ⟨s₁,t₁,p₁,ep₁,hp₁,hs₁,ht₁,head₁,last₁,ia,ib⟩ := realize i
  obtain ⟨s₀,t₀,p₀,ep₀,hp₀,hs₀,ht₀,head₀,last₀,oa,ob⟩ := realize o
  have sa := Option.some.inj (head₁.symm.trans hi)
  subst s₁
  have apartP : p₀.support.Disjoint p₁.support := by rw [ep₀,ep₁]; exact dis o i ne
  have ns : s₀ ≠ a := fun e => apartP p₀.start_mem_support (e ▸ p₁.start_mem_support)
  have nt : t₀ ≠ t₁ := fun e => apartP p₀.end_mem_support (e ▸ p₁.end_mem_support)
  obtain ⟨lp,hl,lA,dl⟩ := left s₀ ((mem_insert.mp hs₀).resolve_left ns)
  have endB : t₁=b ∨ t₀=b := by
    rcases ij with rfl | rfl
    · exact Or.inl (Option.some.inj (last₁.symm.trans hj))
    · exact Or.inr (Option.some.inj (last₀.symm.trans hj))
  obtain ⟨rp,hr,rB,dr⟩ : ∃ rp : G.Walk t₁ t₀, rp.IsPath ∧
      (∀ z ∈ rp.support, z ∈ insert b R) ∧ dy ≤ rp.length := by
    rcases endB with e | e
    · subst t₁
      obtain ⟨r,hr,hB,hL⟩ := right t₀ ((mem_insert.mp ht₀).resolve_left nt)
      exact ⟨r.reverse,hr.reverse,by simpa using hB,by simpa using hL⟩
    · subst t₀
      exact right t₁ ((mem_insert.mp ht₁).resolve_left nt.symm)
  have overlap (z) (hA : z ∈ insert a L) (hB : z ∈ insert b R) : z=t₁ := by
    rcases mem_insert.mp hA with e | h
    · subst z
      exact ib a p₁.start_mem_support hB
    rcases mem_insert.mp hB with e | h'
    · exact (hb.1 (e ▸ h)).elim
    · exact (disjoint_left.mp apart h h').elim
  exact (Nat.add_le_add dl dr).trans (connector_cycle_bound lp p₁ rp p₀ hl hp₁ hr hp₀
    (insert a L) (insert b R) lA rB ia ib oa ob apartP overlap hm limit)

/-- The terminal intervals in an ordered path-neighbourhood configuration. -/
theorem endpoint_of_split [DecidableRel G.Adj] (conn : G.IsKConnected 2) (hm : 2 ≤ m)
    (limit : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ m)
    {x y a b : V} (p : G.Walk x y) (hp : p.IsPath) (L M R : List V)
    (eq : p.support = L ++ M ++ R) (leftHead : L.head? = some x)
    (rightLast : R.getLast? = some y) (first : M.head? = some a) (last : M.getLast? = some b)
    (xa : G.Adj x a) (yb : G.Adj y b)
    (xNeighbors : ∀ z ∈ p.support, G.Adj x z → z ∈ L ++ [a])
    (yNeighbors : ∀ z ∈ p.support, G.Adj y z → z ∈ R.reverse ++ [b]) :
    (G.neighborFinset x ∩ p.support.toFinset).card +
      (G.neighborFinset y ∩ p.support.toFinset).card ≤ m := by
  have simple := hp.support_nodup
  have chain := p.isChain_adj_support
  rw [eq] at simple chain
  have midSimple := (List.nodup_append.mp (List.nodup_append.mp simple).1).2.1
  have midChain := chain.left_of_append.right_of_append
  obtain ⟨mid,em⟩ := walk_with_support midChain first last
  have outside (z) (hz : z ∈ mid.support) : z ∉ L.toFinset ∧ z ∉ R.toFinset := by
    rw [em] at hz
    exact ⟨fun hl => (List.nodup_append.mp (List.nodup_append.mp simple).1).2.2
      z (List.mem_toFinset.mp hl) z hz rfl,
      fun hr => (List.nodup_append.mp simple).2.2 z (List.mem_append_right _ hz)
        z (List.mem_toFinset.mp hr) rfl⟩
  have apart : Disjoint L.toFinset R.toFinset := disjoint_left.mpr fun z hl hr =>
    (List.nodup_append.mp simple).2.2 z (List.mem_append_left _ (List.mem_toFinset.mp hl))
      z (List.mem_toFinset.mp hr) rfl
  apply separated_bound conn hm limit L.toFinset R.toFinset apart
    (List.mem_toFinset.mpr (List.mem_of_head? leftHead))
    (List.mem_toFinset.mpr (List.mem_of_getLast? rightLast)) mid outside
  · intro u hu
    obtain ⟨t,hM⟩ := List.head?_eq_some_iff.mp first
    have pre : L ++ [a] <+: L ++ M ++ R := ⟨t ++ R,by simp [hM]⟩
    have hd : (L ++ [a]).head? = some x := by simp [List.head?_append,leftHead]
    obtain ⟨w,hw,sub,deg⟩ := interval_priced (G := G) (simple.sublist pre.sublist)
      (chain_pre chain pre) hd (by simp) xa (List.mem_append_left [a] (List.mem_toFinset.mp hu))
      (fun e => (outside a mid.start_mem_support).1 (e ▸ hu))
      (fun z hz hadj => xNeighbors z (List.mem_toFinset.mp hz) hadj)
    exact ⟨w,hw,fun z hz => by simpa [or_comm] using sub z hz,deg⟩
  · intro v hv
    obtain ⟨t,hM⟩ := List.getLast?_eq_some_iff.mp last
    have suf : b :: R <:+ L ++ M ++ R := ⟨L ++ t,by simp [hM,List.append_assoc]⟩
    have nd := List.nodup_reverse.mpr (simple.sublist suf.sublist)
    have ch := chain_rev (chain_sub chain suf.isInfix)
    have hd : (R.reverse ++ [b]).head? = some y := by
      simp [List.head?_append,List.head?_reverse,rightLast]
    obtain ⟨w,hw,sub,deg⟩ := interval_priced (G := G) (by simpa using nd) (by simpa using ch)
      hd (by simp) yb (List.mem_append_left [b] (List.mem_reverse.mpr (List.mem_toFinset.mp hv)))
      (fun e => (outside b mid.end_mem_support).2 (e ▸ hv))
      (fun z hz hadj => yNeighbors z (List.mem_toFinset.mp hz) hadj)
    exact ⟨w,hw,fun z hz => by simpa [or_comm] using sub z hz,deg⟩

end OMA.CycleLinkage
end

section
open SimpleGraph Finset OMA.BondyK

namespace OMA.CycleLinkage

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}

/-- The two terminal neighbourhoods of a simple path in a two-connected
graph with bounded circumference satisfy the Pósa–Kopylov inequality. -/
theorem endpoint_bound [DecidableRel G.Adj] (conn : G.IsKConnected 2) (hm : 2 ≤ m)
    (limit : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ m) : EndpointBound G m := by
  classical
  intro x y p hp large
  let l := p.support
  let f := fun i => l.getD i x
  have len : l.length = p.length+1 := p.length_support
  have plen : 2 ≤ p.length := by rw [Walk.length_support] at large; omega
  have atIndex (i : ℕ) (h : i ≤ p.length) : f i = p.getVert i := by
    change p.support.getD i x = _
    rw [List.getD_eq_getElem _ _ (by rw [Walk.length_support]; omega), ← p.getVert_eq_support_getElem h]
  have head : l.head? = some x := by change p.support.head? = some x; rw [← p.cons_tail_support]; rfl
  have last : l.getLast? = some y :=
    (List.getLast?_eq_some_getLast p.support_ne_nil).trans (by rw [Walk.getLast_support])
  have f0 : f 0 = x := (atIndex 0 (by omega)).trans p.getVert_zero
  have fn : f p.length = y := (atIndex _ le_rfl).trans p.getVert_length
  let X := (range l.length).filter (fun i => G.Adj x (f i))
  let Y := (range l.length).filter (fun i => G.Adj y (f i))
  have inX {i} : i ∈ X ↔ i < l.length ∧ G.Adj x (f i) := by simp [X]
  have inY {i} : i ∈ Y ↔ i < l.length ∧ G.Adj y (f i) := by simp [Y]
  have firstStep : 1 ∈ X := inX.mpr ⟨by omega,by
    rw [← f0,atIndex _ (by omega),atIndex _ (by omega)]
    exact p.adj_getVert_succ (by omega)⟩
  have lastStep : p.length-1 ∈ Y := inY.mpr ⟨by omega,by
    rw [atIndex _ (by omega)]
    have e := p.adj_getVert_succ (show p.length-1 < p.length by omega)
    rw [show p.length-1+1=p.length by omega] at e
    simpa only [p.getVert_length] using e.symm⟩
  let a := X.max' ⟨_,firstStep⟩
  let b := Y.min' ⟨_,lastStep⟩
  have ax : a ∈ X := max'_mem ..
  have by' : b ∈ Y := min'_mem ..
  obtain ⟨an,xa⟩ := inX.mp ax
  obtain ⟨bn,yb⟩ := inY.mp by'
  have a0 : 0 < a := le_max' _ _ firstStep
  have bl : b < p.length := (min'_le _ _ lastStep).trans_lt (by omega)
  by_cases cross : b < a
  · apply endpoint_of_crossing hm limit p hp large
    refine ⟨b,a-1,by omega,by omega,yb.symm,?_⟩
    rwa [show a-1+1=a by omega]
  have ab : a ≤ b := by omega
  let L := l.take a
  let M := (l.drop a).take (b-a+1)
  let R := l.drop (b+1)
  have eq : p.support = L ++ M ++ R := by
    change l = l.take a ++ (l.drop a).take (b-a+1) ++ l.drop (b+1)
    rw [List.append_assoc,show b+1=a+(b-a+1) by omega,← List.drop_drop,
      List.take_append_drop,List.take_append_drop]
  have hL : L.head? = some x := by simp [L,List.head?_take,Nat.ne_of_gt a0,head]
  have hR : R.getLast? = some y := by
    rw [List.getLast?_drop,if_neg (by omega : ¬l.length ≤ b+1)]
    exact last
  have hM : M.head? = some (f a) := by
    simp only [M,List.head?_take,Nat.add_one_ne_zero,if_false,List.head?_drop]
    exact getElem?_getD an
  have eM : M.getLast? = some (f b) := by
    rw [List.getLast?_eq_getElem?]
    simp only [M,List.length_take,List.length_drop,List.getElem?_take,List.getElem?_drop]
    rw [show min (b-a+1) (l.length-a)=b-a+1 by omega,if_pos (by omega),
      show a + (b-a+1-1) = b by omega]
    exact getElem?_getD bn
  apply endpoint_of_split conn hm limit p hp L M R eq hL hR hM eM xa yb
  · intro z hz adj
    obtain ⟨i,hi,ei⟩ := exists_getD (d := x) hz
    change i < l.length at hi
    change f i = z at ei
    have ix : i ∈ X := inX.mpr ⟨hi,by rwa [ei]⟩
    have le : i ≤ a := le_max' _ _ ix
    change z ∈ l.take a ++ [l.getD a x]
    rw [← take_succ_getD an]
    have bound : i < (l.take (a+1)).length := by simp; omega
    have mem := List.getElem_mem (l := l.take (a+1)) bound
    rw [List.getElem_take,← List.getD_eq_getElem (d := x)] at mem
    exact ei ▸ mem
  · intro z hz adj
    obtain ⟨i,hi,ei⟩ := exists_getD (d := x) hz
    change i < l.length at hi
    change f i = z at ei
    have iy : i ∈ Y := inY.mpr ⟨hi,by rwa [ei]⟩
    have le : b ≤ i := min'_le _ _ iy
    have bound : i-b < (l.drop b).length := by simp; omega
    have mem := List.getElem_mem (l := l.drop b) bound
    rw [List.getElem_drop,← List.getD_eq_getElem (d := x),show b+(i-b)=i by omega] at mem
    have mem : z ∈ l.drop b := ei ▸ mem
    rw [drop_getD (d := x) bn] at mem
    simpa [R,f,List.mem_append,or_comm] using mem

end OMA.CycleLinkage
end

section
open SimpleGraph Finset
namespace E65M


theorem ncard_induce {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    (G.induce (T : Set V)).edgeSet.ncard = (G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ T)).card := by
  classical
  have hinj : Function.Injective (Sym2.map (Subtype.val : ↥(T : Set V) → V)) :=
    Sym2.map.injective (f := (Subtype.val : ↥(T : Set V) → V)) Subtype.val_injective
  rw [← Set.ncard_image_of_injective _ hinj, ← Set.ncard_coe_finset]
  congr 1
  ext e
  constructor
  · rintro ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ x y =>
      simp only [Sym2.map_mk, Finset.coe_filter, mem_edgeFinset, Set.mem_ofPred_eq, mem_edgeSet]
      simp only [mem_edgeSet, comap_adj, Function.Embedding.coe_subtype] at he'
      refine ⟨he', ?_⟩
      intro v hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact_mod_cast x.2
      · exact_mod_cast y.2
  · induction e using Sym2.ind with
    | _ a b =>
      simp only [Set.mem_image, Finset.coe_filter, mem_edgeFinset, Set.mem_ofPred_eq, mem_edgeSet]
      rintro ⟨hab, hT⟩
      have ha : a ∈ (T : Set V) := by exact_mod_cast hT a (Sym2.mem_mk_left a b)
      have hb : b ∈ (T : Set V) := by exact_mod_cast hT b (Sym2.mem_mk_right a b)
      refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, ?_⟩
      · simpa using hab
      · simp

theorem edge_split {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) (hcover : ∀ u v, G.Adj u v → (u ∈ X ∧ v ∈ X) ∨ (u ∈ Y ∧ v ∈ Y))
    (hsmall : (X ∩ Y).card ≤ 1) :
    G.edgeSet.ncard = (G.induce (X : Set V)).edgeSet.ncard + (G.induce (Y : Set V)).edgeSet.ncard := by
  classical
  rw [ncard_induce, ncard_induce, ← coe_edgeFinset, Set.ncard_coe_finset,
    ← Finset.card_union_of_disjoint]
  · congr 1
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_union, Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff]
      constructor
      · intro h
        refine (hcover a b h).elim (fun hX => Or.inl ⟨h, ?_⟩) (fun hY => Or.inr ⟨h, ?_⟩)
        · rintro v (rfl | rfl) <;> simp [hX]
        · rintro v (rfl | rfl) <;> simp [hY]
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · rw [Finset.disjoint_left]
    intro e he he'
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff] at he he'
      have haX := he.2 a (Or.inl rfl)
      have hbX := he.2 b (Or.inr rfl)
      have haY := he'.2 a (Or.inl rfl)
      have hbY := he'.2 b (Or.inr rfl)
      have hne : a ≠ b := G.ne_of_adj he.1
      have h2 : ({a, b} : Finset V) ⊆ X ∩ Y := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp_all
      have := Finset.card_le_card h2
      rw [Finset.card_pair hne] at this
      omega


theorem cycleLengths_induce {V : Type} (G : SimpleGraph V) (s : Set V) {m : ℕ}
    (h : m ∈ (G.induce s).cycleLengths) : m ∈ G.cycleLengths := by
  obtain ⟨a, w, hc, hl⟩ := h
  refine ⟨_, w.map (Embedding.induce (G := G) s).toHom, ?_, ?_⟩
  · exact (Walk.isCycle_map_iff_of_injective (Embedding.induce (G := G) s).injective).mpr hc
  · exact (Walk.length_map _ _).trans hl

theorem card_coe_finset {V : Type} [Fintype V] (T : Finset V) [Fintype ↑(T : Set V)] :
    Fintype.card ↑(T : Set V) = T.card := by
  rw [← Set.toFinset_card]
  simp




lemma cycle_tail_path {V : Type} {G : SimpleGraph V} {w : V} (c : G.Walk w w) (hc : c.IsCycle) :
    ∃ v, ∃ q : G.Walk v w, q.IsPath ∧ q.length + 1 = c.length ∧
      (∀ a, a ∈ q.support → a ∈ c.support) ∧ (∀ a, a ∈ c.support → a ∈ q.support) := by
  cases c with
  | nil => exact absurd hc Walk.not_isCycle_nil
  | cons h q =>
    refine ⟨_, q, ((Walk.cons_isCycle_iff q h).1 hc).1, by simp, fun a ha => by simp [ha], ?_⟩
    intro a ha
    rw [Walk.support_cons, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact q.end_mem_support
    · exact ha

lemma exists_max_path {V : Type} [Fintype V] (G : SimpleGraph V) [Nonempty V] :
    ∃ x y, ∃ p : G.Walk x y, p.IsPath ∧
      ∀ x' y' (q : G.Walk x' y'), q.IsPath → q.support.length ≤ p.support.length := by
  classical
  let P : ℕ → Prop := fun s => ∃ x y, ∃ p : G.Walk x y, p.IsPath ∧ p.support.length = s
  obtain ⟨v⟩ := ‹Nonempty V›
  have h1 : P 1 := ⟨v, v, Walk.nil, Walk.IsPath.nil, by simp⟩
  have h1le : 1 ≤ Fintype.card V := Fintype.card_pos
  obtain ⟨x, y, p, hp, hs⟩ := Nat.findGreatest_spec (P := P) h1le h1
  refine ⟨x, y, p, hp, fun x' y' q hq => ?_⟩
  rw [hs]
  exact Nat.le_findGreatest (P := P) hq.support_nodup.length_le_card ⟨x', y', q, hq, rfl⟩

lemma nbr_subset {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (hmax : ∀ x' y' (q : G.Walk x' y'), q.IsPath → q.support.length ≤ p.support.length) :
    G.neighborFinset x ⊆ p.support.toFinset := by
  intro a ha
  rw [mem_neighborFinset] at ha
  rw [List.mem_toFinset]
  by_contra hna
  have hq : (Walk.cons ha.symm p).IsPath := (Walk.cons_isPath_iff _ _).2 ⟨hp, hna⟩
  have := hmax _ _ _ hq
  simp at this

theorem two_conn_case {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : 2 ≤ k) (hn : k < Fintype.card V) (conn : IsKConnected G 2)
    (hdeg : ∀ v, k < 2 * G.degree v)
    (hEB : ∀ m : ℕ, 2 ≤ m → (∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ m) →
      ∀ (x y : V) (p : G.Walk x y), p.IsPath → m < p.support.length →
        ((G.neighborFinset x) ∩ p.support.toFinset).card + ((G.neighborFinset y) ∩ p.support.toFinset).card ≤ m) :
    ∃ (a : V) (w : G.Walk a a), w.IsCycle ∧ k < w.length := by
  by_contra hcon
  push Not at hcon
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨x, y, p, hp, hmax⟩ := exists_max_path G
  have hx := nbr_subset p hp hmax
  have hy : G.neighborFinset y ⊆ p.support.toFinset := by
    have := nbr_subset p.reverse hp.reverse (by
      intro x' y' q hq
      rw [Walk.support_reverse, List.length_reverse]
      exact hmax _ _ q hq)
    simpa [Walk.support_reverse] using this
  have hcx : ((G.neighborFinset x) ∩ p.support.toFinset).card = G.degree x := by
    rw [inter_eq_left.2 hx, card_neighborFinset_eq_degree]
  have hcy : ((G.neighborFinset y) ∩ p.support.toFinset).card = G.degree y := by
    rw [inter_eq_left.2 hy, card_neighborFinset_eq_degree]
  have dx := hdeg x
  have dy := hdeg y
  by_cases hks : k < p.support.length
  · have := hEB k hk hcon x y p hp hks
    omega
  · push Not at hks
    have hs3 : G.degree x + 1 ≤ p.support.length := by
      have h1 : insert x (G.neighborFinset x) ⊆ p.support.toFinset :=
        insert_subset_iff.2 ⟨List.mem_toFinset.2 p.start_mem_support, hx⟩
      have h2 := card_le_card h1
      rw [card_insert_of_notMem (by simp), card_neighborFinset_eq_degree] at h2
      exact h2.trans (List.toFinset_card_le _)
    by_cases hall : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ p.support.length - 1
    · have := hEB (p.support.length - 1) (by omega) hall x y p hp (by omega)
      omega
    · push Not at hall
      obtain ⟨z, c, hc, hcl⟩ := hall
      have hck := hcon z c hc
      obtain ⟨v0, q0, hq0, hq0l, -, hq0s⟩ := cycle_tail_path c hc
      have hex : ∃ u, u ∉ c.support := by
        by_contra hall2
        push Not at hall2
        have hsub : (Finset.univ : Finset V) ⊆ q0.support.toFinset := by
          intro a _
          rw [List.mem_toFinset]
          exact hq0s a (hall2 a)
        have h3 := card_le_card hsub
        rw [card_univ, List.toFinset_card_of_nodup hq0.support_nodup, Walk.length_support] at h3
        omega
      obtain ⟨u, hu⟩ := hex
      have hconn := conn.2 ∅ (by simp)
      have hr : G.Reachable z u := by
        have := hconn.preconnected ⟨z, by simp⟩ ⟨u, by simp⟩
        exact this.map (Embedding.induce _).toHom
      obtain ⟨wk⟩ := hr
      obtain ⟨d, -, hd1, hd2⟩ :=
        wk.exists_boundary_dart {a | a ∈ c.support} c.start_mem_support (by simpa using hu)
      simp only [Set.mem_ofPred_eq] at hd1 hd2
      have hrc := hc.rotate hd1
      obtain ⟨v1, q, hq, hql, hqs, -⟩ := cycle_tail_path (c.rotate d.fst hd1) hrc
      have hnot : d.snd ∉ q.support := fun h =>
        hd2 ((Walk.mem_support_rotate_iff _ _ _).1 (hqs _ h))
      have hpath := hq.concat hnot d.adj
      have := hmax _ _ _ hpath
      rw [Walk.length_rotate] at hql
      simp only [Walk.support_concat, List.length_append, List.length_cons, List.length_nil,
        Walk.length_support] at this hcl
      omega


theorem two_conn {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : 2 ≤ k) (hn : k < Fintype.card V) (conn : IsKConnected G 2)
    (hdeg : ∀ v, k < 2 * G.degree v) : ∃ m ∈ G.cycleLengths, k < m := by
  obtain ⟨a, w, hw, hl⟩ := two_conn_case G k hk hn conn hdeg
    (fun m hm lim x y p hp hlen => OMA.CycleLinkage.endpoint_bound conn hm lim x y p hp hlen)
  exact ⟨w.length, ⟨a, w, hw, rfl⟩, hl⟩

theorem edges_le {V : Type} [Fintype V] (G : SimpleGraph V) :
    2 * G.edgeSet.ncard ≤ Fintype.card V * (Fintype.card V - 1) := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  have h := G.card_edgeFinset_le_card_choose_two
  have : G.edgeSet.toFinset = G.edgeFinset := by ext; simp
  rw [this]
  rw [Nat.choose_two_right] at h
  have h3 := Nat.div_mul_le_self (Fintype.card V * (Fintype.card V - 1)) 2
  omega

theorem eg_aux : ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ),
    Fintype.card V = n → 2 ≤ k → k * (n - 1) < 2 * G.edgeSet.ncard →
    ∃ m ∈ G.cycleLengths, k < m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ G k hn hk he
  classical
  have hle := edges_le G
  rw [hn] at hle
  have hkn : k < n := by
    by_contra h
    push_neg at h
    have : n * (n - 1) ≤ k * (n - 1) := Nat.mul_le_mul_right _ h
    omega
  by_cases hlow : ∃ v, 2 * G.degree v ≤ k
  · obtain ⟨v, hv⟩ := hlow
    have hcard : Fintype.card ↑({v}ᶜ : Set V) = n - 1 := by
      rw [Fintype.card_compl_set, Set.card_singleton, hn]
    have hedge : (G.induce ({v}ᶜ : Set V)).edgeSet.ncard = G.edgeSet.ncard - G.degree v := by
      rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card' G.edgeSet]
      have e1 : (G.induce ({v}ᶜ : Set V)).edgeSet.toFinset = (G.induce ({v}ᶜ : Set V)).edgeFinset := by
        ext; simp
      have e2 : G.edgeSet.toFinset = G.edgeFinset := by ext; simp
      rw [e1, e2]
      exact (G.card_edgeFinset_induce_compl_singleton v).trans
        (G.card_edgeFinset_deleteIncidenceSet v)
    have hdle : G.degree v ≤ G.edgeSet.ncard := by
      rw [Set.ncard_eq_toFinset_card']
      have e2 : G.edgeSet.toFinset = G.edgeFinset := by ext; simp
      rw [e2, ← G.card_incidenceFinset_eq_degree v]
      exact Finset.card_le_card (G.incidenceFinset_subset v)
    obtain ⟨m, hm, hkm⟩ := ih (n - 1) (by omega) _ (G.induce ({v}ᶜ : Set V)) k hcard hk (by
      rw [hedge]
      have : k * (n - 1 - 1) + k = k * (n - 1) := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega)
    exact ⟨m, cycleLengths_induce G _ hm, hkm⟩
  push_neg at hlow
  by_cases hc : IsKConnected G 2
  · exact two_conn G k hk (by omega) hc hlow
  -- not 2-connected: find a separation
  have h2n : 2 < Fintype.card V := by omega
  have : ∃ S : Finset V, S.card < 2 ∧ ¬ (G.induce ((S : Set V)ᶜ)).Connected := by
    by_contra h
    push_neg at h
    exact hc ⟨h2n, h⟩
  obtain ⟨S, hS, hdis⟩ := this
  set H := G.induce ((S : Set V)ᶜ) with hH
  have hnp : ¬ H.Preconnected := by
    intro h
    apply hdis
    have hne : Nonempty ↥((S : Set V)ᶜ) := by
      by_contra h0
      rw [not_nonempty_iff] at h0
      have h1 : Fintype.card ↥((S : Set V)ᶜ) = 0 := Fintype.card_eq_zero
      rw [Fintype.card_compl_set, card_coe_finset] at h1
      omega
    exact ⟨h⟩
  obtain ⟨a, b, hab⟩ : ∃ a b, ¬ H.Reachable a b := by
    by_contra h0
    push_neg at h0
    exact hnp h0
  let A : Finset V := univ.filter (fun v => ∃ h : v ∈ ((S : Set V)ᶜ), H.Reachable a ⟨v, h⟩)
  have memA : ∀ v, v ∈ A ↔ ∃ h : v ∈ ((S : Set V)ᶜ), H.Reachable a ⟨v, h⟩ := by
    intro v; simp [A]
  have hAS : ∀ v ∈ A, v ∉ S := by
    intro v hv
    obtain ⟨h, -⟩ := (memA v).1 hv
    simpa using h
  have haA : a.1 ∈ A := (memA _).2 ⟨a.2, Reachable.refl _⟩
  have hbA : b.1 ∉ A := by
    intro h
    obtain ⟨h1, h2⟩ := (memA _).1 h
    exact hab h2
  have hbS : b.1 ∉ S := fun h => b.2 h
  have hstep : ∀ u v, G.Adj u v → u ∈ A → v ∉ S → v ∈ A := by
    intro u v huv hu hv
    obtain ⟨h1, h2⟩ := (memA u).1 hu
    have hv' : v ∈ ((S : Set V)ᶜ) := by simpa using hv
    refine (memA v).2 ⟨hv', h2.trans ?_⟩
    exact Adj.reachable (by simpa [hH] using huv)
  let X : Finset V := A ∪ S
  let Y : Finset V := Aᶜ
  have hcover : ∀ u v, G.Adj u v → (u ∈ X ∧ v ∈ X) ∨ (u ∈ Y ∧ v ∈ Y) := by
    intro u v huv
    by_cases hu : u ∈ A
    · left
      refine ⟨mem_union_left _ hu, ?_⟩
      by_cases hv : v ∈ S
      · exact mem_union_right _ hv
      · exact mem_union_left _ (hstep u v huv hu hv)
    · by_cases hv : v ∈ A
      · left
        refine ⟨?_, mem_union_left _ hv⟩
        by_cases hu' : u ∈ S
        · exact mem_union_right _ hu'
        · exact absurd (hstep v u huv.symm hv hu') hu
      · right
        exact ⟨mem_compl.2 hu, mem_compl.2 hv⟩
  have hXY : X ∩ Y = S := by
    ext v
    simp only [X, Y, mem_inter, mem_union, mem_compl]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
    · intro h
      exact ⟨Or.inr h, fun h' => hAS v h' h⟩
  have hsmall : (X ∩ Y).card ≤ 1 := by rw [hXY]; omega
  have hsplit := edge_split G X Y hcover hsmall
  have hcX : X.card = A.card + S.card := by
    apply card_union_of_disjoint
    rw [Finset.disjoint_left]
    intro v hv hvS
    exact hAS v hv hvS
  have hcY : Y.card + A.card = n := by
    have := Finset.card_compl A
    have h2 : A.card ≤ Fintype.card V := card_le_univ A
    simp only [Y]
    omega
  have hXn : X.card < n := by
    rw [← hn, ← card_univ]
    refine card_lt_card ⟨subset_univ _, fun h => ?_⟩
    have := h (mem_univ b.1)
    simp only [X, mem_union] at this
    rcases this with h1 | h1
    · exact hbA h1
    · exact hbS h1
  have hA1 : 1 ≤ A.card := card_pos.2 ⟨_, haA⟩
  have hY1 : 1 ≤ Y.card := card_pos.2 ⟨b.1, mem_compl.2 hbA⟩
  have hsum : k * (X.card - 1) + k * (Y.card - 1) ≤ k * (n - 1) := by
    rw [← mul_add]
    apply Nat.mul_le_mul_left
    omega
  by_cases hXe : k * (X.card - 1) < 2 * (G.induce (X : Set V)).edgeSet.ncard
  · obtain ⟨m, hm, hkm⟩ := ih X.card hXn _ (G.induce (X : Set V)) k (card_coe_finset X) hk hXe
    exact ⟨m, cycleLengths_induce G _ hm, hkm⟩
  · have hYe : k * (Y.card - 1) < 2 * (G.induce (Y : Set V)).edgeSet.ncard := by
      omega
    obtain ⟨m, hm, hkm⟩ := ih Y.card (by omega) _ (G.induce (Y : Set V)) k (card_coe_finset Y) hk hYe
    exact ⟨m, cycleLengths_induce G _ hm, hkm⟩

theorem eg : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ), 2 ≤ k →
    k * (Fintype.card V - 1) < 2 * G.edgeSet.ncard → ∃ m ∈ G.cycleLengths, k < m :=
  fun V _ G k hk he => eg_aux _ V G k rfl hk he

end E65M
end

theorem OMA.solution : OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R2.H1 := by
  intro V _ G k hk he
  exact E65M.eg V G k hk he
