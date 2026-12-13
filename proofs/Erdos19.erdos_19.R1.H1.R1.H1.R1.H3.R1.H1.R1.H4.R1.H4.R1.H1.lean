import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1

/-! Six pairwise-meeting large lines on 13 points with at least 55 lines form a pencil of
three-point lines; color each line by the sum of point labels in `Fin 13`. -/

namespace E19SixPencil

open Finset

theorem meet_of_not5 (T : Finset (Finset (Fin 13))) (hT6 : T.card = 6)
    (hno : ¬ ∃ c3 : ↑T → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).Nonempty := by
  intro A hA B hB hAB
  by_contra hdis
  apply hno
  have hcard : (T.erase B).card = 5 := by rw [card_erase_of_mem hB, hT6]
  let e := (T.erase B).equivFinOfCardEq hcard
  have hAe : A ∈ T.erase B := mem_erase.2 ⟨hAB, hA⟩
  refine ⟨fun X => if h : X.1 = B then e ⟨A, hAe⟩ else e ⟨X.1, mem_erase.2 ⟨h, X.2⟩⟩, ?_⟩
  intro X Y hXY hne
  by_cases hX : X.1 = B <;> by_cases hY : Y.1 = B
  · exact absurd (Subtype.ext (hX.trans hY.symm)) hXY
  · simp only [hX, hY, dif_pos, dif_neg, not_false_eq_true]
    intro heq
    have := congrArg Subtype.val (e.injective heq)
    simp only at this
    rw [hX, ← this] at hne
    exact hdis (by rw [inter_comm]; exact hne)
  · simp only [hX, hY, dif_pos, dif_neg, not_false_eq_true]
    intro heq
    have := congrArg Subtype.val (e.injective heq)
    simp only at this
    rw [hY, this] at hne
    exact hdis hne
  · simp only [hX, hY, dif_neg, not_false_eq_true]
    intro heq
    have := congrArg Subtype.val (e.injective heq)
    exact hXY (Subtype.ext this)

theorem sum_card_le (L : Finset (Finset (Fin 13)))
    (hmin : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (h55 : 55 ≤ L.card) (h6 : (L.filter fun b => 3 ≤ b.card).card = 6)
    (hmax : ∀ b ∈ L, b.card ≤ 5) :
    ∑ A ∈ L.filter (fun b => 3 ≤ b.card), A.card ≤ 21 := by
  set T := L.filter (fun b => 3 ≤ b.card) with hTdef
  set L2 := L.filter (fun b => ¬ 3 ≤ b.card) with hL2def
  have hsplit : T.card + L2.card = L.card := card_filter_add_card_filter_not _
  have hL2sub : L2 ⊆ (univ : Finset (Fin 13)).powersetCard 2 := by
    intro e he
    rw [hL2def, mem_filter] at he
    rw [mem_powersetCard]
    exact ⟨subset_univ _, by have := hmin e he.1; omega⟩
  have hBsub : T.biUnion (fun A => A.powersetCard 2) ⊆ (univ : Finset (Fin 13)).powersetCard 2 := by
    intro e he
    rw [mem_biUnion] at he
    obtain ⟨A, _, he⟩ := he
    rw [mem_powersetCard] at he ⊢
    exact ⟨subset_univ _, he.2⟩
  have hpd : (T : Set (Finset (Fin 13))).PairwiseDisjoint (fun A => A.powersetCard 2) := by
    intro A hA B hB hAB
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e heA heB
    rw [mem_powersetCard] at heA heB
    have hA' := (mem_filter.1 (mem_coe.1 hA)).1
    have hB' := (mem_filter.1 (mem_coe.1 hB)).1
    have h1 := hlin A hA' B hB' hAB
    have : e ⊆ A ∩ B := subset_inter heA.1 heB.1
    have := card_le_card this
    omega
  have hdisj : Disjoint L2 (T.biUnion (fun A => A.powersetCard 2)) := by
    rw [Finset.disjoint_left]
    intro e he he'
    rw [mem_biUnion] at he'
    obtain ⟨A, hA, heA⟩ := he'
    rw [mem_powersetCard] at heA
    rw [hL2def, mem_filter] at he
    rw [hTdef, mem_filter] at hA
    have hne : e ≠ A := by
      intro h; rw [h] at he; exact he.2 hA.2
    have h1 := hlin e he.1 A hA.1 hne
    rw [inter_eq_left.2 heA.1] at h1
    omega
  have hcardU := card_le_card (union_subset hL2sub hBsub)
  rw [card_union_of_disjoint hdisj, card_biUnion hpd, card_powersetCard, card_univ,
    Fintype.card_fin] at hcardU
  simp only [card_powersetCard] at hcardU
  have h78 : Nat.choose 13 2 = 78 := by decide
  rw [h78] at hcardU
  have hC : ∑ A ∈ T, A.card.choose 2 ≤ 29 := by omega
  have hper : ∀ A ∈ T, 3 * A.card ≤ A.card.choose 2 + 6 := by
    intro A hA
    rw [hTdef, mem_filter] at hA
    have h5 := hmax A hA.1
    have h3 := hA.2
    interval_cases h : A.card <;> decide
  have := sum_le_sum hper
  rw [← mul_sum, sum_add_distrib, sum_const, h6] at this
  simp at this
  omega

theorem pencil_of_counts (T : Finset (Finset (Fin 13)))
    (hT6 : T.card = 6)
    (hsz : ∀ A ∈ T, 3 ≤ A.card)
    (hmeet : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).card = 1)
    (hcov : T.biUnion id = Finset.univ)
    (hsum : ∑ A ∈ T, A.card ≤ 21) :
    ∃ c : Fin 13, ∀ A ∈ T, c ∈ A ∧ A.card = 3 := by
  classical
  set r : Fin 13 → ℕ := fun q => (T.filter (q ∈ ·)).card with hr
  have hdc : ∀ S : Finset (Fin 13), ∑ q ∈ S, r q = ∑ A ∈ T, (S ∩ A).card := by
    intro S
    simp only [hr, card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun A _ => ?_
    rw [← sum_filter, filter_mem_eq_inter]
  have hcount : ∀ q, 1 ≤ r q := by
    intro q
    have : q ∈ T.biUnion id := hcov ▸ mem_univ q
    obtain ⟨A, hA, hqA⟩ := mem_biUnion.mp this
    exact card_pos.mpr ⟨A, mem_filter.mpr ⟨hA, hqA⟩⟩
  have hle6 : ∀ q, r q ≤ 6 := fun q => hT6 ▸ card_filter_le _ _
  have hge : ∀ S : Finset (Fin 13), S.card ≤ ∑ q ∈ S, r q := by
    intro S; rw [card_eq_sum_ones]; exact sum_le_sum fun q _ => hcount q
  have htot : ∑ q, r q ≤ 21 := by
    rw [hdc]; simpa using hsum
  have hline : ∀ ℓ ∈ T, ∑ q ∈ ℓ, r q = ℓ.card + 5 := by
    intro ℓ hℓ
    rw [hdc, ← add_sum_erase T _ hℓ, inter_self]
    congr 1
    rw [sum_congr rfl (g := fun _ => 1), sum_const, card_erase_of_mem hℓ, hT6]
    · rfl
    intro A hA
    exact hmeet ℓ hℓ A (mem_of_mem_erase hA) (ne_of_mem_erase hA).symm
  have hpt : ∀ p, 7 * r p ≤ 9 + r p * r p := by
    intro p
    set L := T.filter (p ∈ ·) with hL
    have hLc : L.card = r p := rfl
    have hdisj : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → Disjoint (x.erase p) (y.erase p) := by
      intro x hx y hy hxy
      rw [mem_filter] at hx hy
      rw [Finset.disjoint_left]
      intro q hqx hqy
      have h1 := hmeet x hx.1 y hy.1 hxy
      have hpq : p ∈ x ∩ y := mem_inter.mpr ⟨hx.2, hy.2⟩
      have hqq : q ∈ x ∩ y := mem_inter.mpr ⟨mem_of_mem_erase hqx, mem_of_mem_erase hqy⟩
      exact ne_of_mem_erase hqx (card_le_one.mp h1.le q hqq p hpq)
    set U := L.biUnion (fun ℓ => ℓ.erase p) with hU
    have hUc : U.card = ∑ ℓ ∈ L, (ℓ.erase p).card := card_biUnion hdisj
    have hUs : ∑ q ∈ U, r q = ∑ ℓ ∈ L, ∑ q ∈ ℓ.erase p, r q := sum_biUnion (by
      intro x hx y hy hxy; exact hdisj x hx y hy hxy)
    have hper : ∀ ℓ ∈ L, ∑ q ∈ ℓ.erase p, r q + r p = (ℓ.erase p).card + 6 := by
      intro ℓ hℓ
      rw [mem_filter] at hℓ
      have h1 := hline ℓ hℓ.1
      rw [← sum_erase_add _ _ hℓ.2, ← card_erase_add_one hℓ.2] at h1
      omega
    have hsumL : ∑ ℓ ∈ L, (∑ q ∈ ℓ.erase p, r q + r p) = ∑ ℓ ∈ L, ((ℓ.erase p).card + 6) :=
      sum_congr rfl hper
    rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul, hLc,
      ← hUc, ← hUs] at hsumL
    have hsub : U ⊆ univ.erase p := by
      intro q hq
      obtain ⟨ℓ, _, hq⟩ := mem_biUnion.mp hq
      exact mem_erase.mpr ⟨ne_of_mem_erase hq, mem_univ _⟩
    have h2 := sum_sdiff (f := r) hsub
    have h3 := card_sdiff_add_card_eq_card hsub
    have h4 := hge ((univ.erase p) \ U)
    have h5 := sum_erase_add univ r (mem_univ p)
    have h6 : (univ.erase p).card = 12 := by rw [card_erase_of_mem (mem_univ _)]; simp
    nlinarith
  have hval : ∀ p, r p = 1 ∨ r p = 6 := by
    intro p
    have h1 := hpt p; have h2 := hcount p; have h3 := hle6 p
    generalize r p = k at *
    interval_cases k <;> omega
  obtain ⟨c, hc⟩ : ∃ c, r c = 6 := by
    obtain ⟨ℓ, hℓ⟩ : T.Nonempty := card_pos.mp (by omega)
    by_contra hne
    simp only [not_exists] at hne
    have := hline ℓ hℓ
    rw [sum_congr rfl (g := fun _ => 1) (fun q _ => (hval q).resolve_right (hne q)),
      ← card_eq_sum_ones] at this
    omega
  have hcall : T.filter (c ∈ ·) = T :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [hT6]; exact hc.ge)
  have hothers : ∀ q, q ≠ c → r q = 1 := by
    intro q hq
    rcases hval q with h | h
    · exact h
    exfalso
    have e1 := sum_erase_add univ r (mem_univ c)
    have e2 := sum_erase_add (univ.erase c) r (mem_erase.mpr ⟨hq, mem_univ q⟩)
    have e3 := hge ((univ.erase c).erase q)
    have e4 : ((univ.erase c).erase q).card = 11 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hq, mem_univ q⟩), card_erase_of_mem (mem_univ _)]
      simp
    omega
  have h18 : ∑ A ∈ T, A.card = 18 := by
    have e0 := hdc univ
    simp only [univ_inter] at e0
    rw [← e0, ← sum_erase_add univ r (mem_univ c),
      sum_congr rfl (g := fun _ => 1) (fun q hq => hothers q (ne_of_mem_erase hq)),
      ← card_eq_sum_ones, card_erase_of_mem (mem_univ _), hc]
    simp
  refine ⟨c, fun A hA => ⟨?_, ?_⟩⟩
  · have : A ∈ T.filter (c ∈ ·) := by rw [hcall]; exact hA
    exact (mem_filter.mp this).2
  · have e1 := add_sum_erase T card hA
    have e2 : ∑ B ∈ T.erase A, 3 ≤ ∑ B ∈ T.erase A, B.card :=
      sum_le_sum fun B hB => hsz B (mem_of_mem_erase hB)
    rw [sum_const, card_erase_of_mem hA, hT6, smul_eq_mul] at e2
    have := hsz A hA
    omega

private def colLab : Option (Fin 6 × Bool) → Fin 13
  | none => 0
  | some (i, b) => ⟨(2 * i.val + 1 + b.toNat) % 13, Nat.mod_lt _ (by norm_num)⟩

private lemma colLab_inj : Function.Injective colLab := by
  unfold Function.Injective; decide

private lemma colLab_sum_inj : ∀ i j : Fin 6,
    colLab none + colLab (some (i, false)) + colLab (some (i, true)) =
      colLab none + colLab (some (j, false)) + colLab (some (j, true)) → i = j := by
  decide

theorem color_of_pencil (L : Finset (Finset (Fin 13))) (c : Fin 13)
    (hmin : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h6 : (L.filter fun b => 3 ≤ b.card).card = 6)
    (hpen : ∀ A ∈ L.filter (fun b => 3 ≤ b.card), c ∈ A ∧ A.card = 3) :
    ∃ col : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B := by
  classical
  set T := L.filter (fun b => 3 ≤ b.card) with hT
  have two : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → ∀ p q : Fin 13, p ≠ q → p ∈ A → q ∈ A →
      p ∈ B → q ∈ B → False := by
    intro A hA B hB hAB p q hpq hpA hqA hpB hqB
    have h1 := hlin A hA B hB hAB
    have h2 : ({p, q} : Finset (Fin 13)) ⊆ A ∩ B := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [*]
    have h3 := card_le_card h2
    rw [card_pair hpq] at h3
    omega
  have hTL : ∀ A ∈ T, A ∈ L := fun A hA => (mem_filter.mp hA).1
  have hpair : ∀ A : T, ∃ p : Fin 13 × Fin 13, p.1 ≠ p.2 ∧ A.val.erase c = {p.1, p.2} := by
    intro A
    obtain ⟨hc, h3⟩ := hpen A.val A.property
    have : (A.val.erase c).card = 2 := by rw [card_erase_of_mem hc, h3]
    obtain ⟨x, y, hxy, hxy'⟩ := card_eq_two.mp this
    exact ⟨(x, y), hxy, hxy'⟩
  choose f hf1 hf2 using hpair
  let e : T ≃ Fin 6 := Finset.equivFinOfCardEq h6
  let g : Option (Fin 6 × Bool) → Fin 13 := fun k =>
    match k with
    | none => c
    | some (i, b) => if b then (f (e.symm i)).2 else (f (e.symm i)).1
  have gmem : ∀ i b, g (some (i, b)) ∈ (e.symm i).val.erase c := by
    intro i b
    rw [hf2]
    cases b <;> simp [g]
  have ginj : Function.Injective g := by
    intro k l hkl
    rcases k with _ | ⟨i, b⟩ <;> rcases l with _ | ⟨j, b'⟩
    · rfl
    · exfalso
      have := gmem j b'
      rw [← hkl] at this
      simp [g] at this
    · exfalso
      have := gmem i b
      rw [hkl] at this
      simp [g] at this
    · have hi := gmem i b
      have hj := gmem j b'
      rw [hkl] at hi
      by_cases hij : i = j
      · subst hij
        have h1 := hf1 (e.symm i)
        cases b <;> cases b'
        · rfl
        · exfalso; simp only [g] at hkl; simp at hkl; exact h1 hkl
        · exfalso; simp only [g] at hkl; simp at hkl; exact h1 hkl.symm
        · rfl
      · exfalso
        have hne : (e.symm i).val ≠ (e.symm j).val := by
          intro h
          exact hij (e.symm.injective (Subtype.ext h))
        exact two _ (hTL _ (e.symm i).property) _ (hTL _ (e.symm j).property) hne c
          (g (some (j, b'))) (Ne.symm (ne_of_mem_erase hj)) (hpen _ (e.symm i).property).1
          (mem_of_mem_erase hi) (hpen _ (e.symm j).property).1 (mem_of_mem_erase hj)
  have hb : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨ginj, by simp⟩
  let G := Equiv.ofBijective g hb
  let φ : Fin 13 → Fin 13 := fun v => colLab (G.symm v)
  have φinj : Function.Injective φ := colLab_inj.comp G.symm.injective
  have hφg : ∀ k, φ (g k) = colLab k := by
    intro k
    show colLab (G.symm (G k)) = colLab k
    rw [G.symm_apply_apply]
  have hφc : φ c = 0 := hφg none
  -- c lies on no 2-line
  have hc2 : ∀ A ∈ L, A.card < 3 → c ∉ A := by
    intro A hA h3 hcA
    have h2 := hmin A hA
    obtain ⟨y, hyA, hyc⟩ := exists_mem_ne (show 1 < A.card by omega) c
    obtain ⟨k, rfl⟩ := G.surjective y
    rcases k with _ | ⟨i, b⟩
    · exact hyc rfl
    · have hm := gmem i b
      have hBT := (e.symm i).property
      have hne : A ≠ (e.symm i).val := by
        intro h
        have := (hpen _ hBT).2
        rw [← h] at this
        omega
      exact two A hA _ (hTL _ hBT) hne c (g (some (i, b))) (Ne.symm hyc) hcA hyA
        (hpen _ hBT).1 (mem_of_mem_erase hm)
  have K : ∀ B ∈ L, ∀ x ∈ B, x ≠ c → ∃ z ∈ B, z ≠ x ∧ ∑ v ∈ B, φ v = φ x + φ z := by
    intro B hB x hxB hxc
    rw [← add_sum_erase B φ hxB]
    by_cases h3 : 3 ≤ B.card
    · have hBT : B ∈ T := mem_filter.mpr ⟨hB, h3⟩
      obtain ⟨hcB, hcard⟩ := hpen B hBT
      have : (B.erase x).card = 2 := by rw [card_erase_of_mem hxB, hcard]
      obtain ⟨p, q, hpq, hpq'⟩ := card_eq_two.mp this
      have hcE : c ∈ B.erase x := mem_erase.mpr ⟨Ne.symm hxc, hcB⟩
      have hpE : p ∈ B.erase x := by rw [hpq']; simp
      have hqE : q ∈ B.erase x := by rw [hpq']; simp
      rw [hpq', sum_pair hpq]
      rw [hpq'] at hcE
      simp only [mem_insert, mem_singleton] at hcE
      rcases hcE with rfl | rfl
      · exact ⟨q, mem_of_mem_erase hqE, ne_of_mem_erase hqE, by rw [hφc, zero_add]⟩
      · exact ⟨p, mem_of_mem_erase hpE, ne_of_mem_erase hpE, by rw [hφc, add_zero]⟩
    · have h2 := hmin B hB
      have : (B.erase x).card = 1 := by rw [card_erase_of_mem hxB]; omega
      obtain ⟨z, hz⟩ := card_eq_one.mp this
      have hzE : z ∈ B.erase x := by rw [hz]; simp
      exact ⟨z, mem_of_mem_erase hzE, ne_of_mem_erase hzE, by rw [hz, sum_singleton]⟩
  have h3sum : ∀ P (hP : P ∈ T), ∑ v ∈ P, φ v =
      colLab none + colLab (some (e ⟨P, hP⟩, false)) + colLab (some (e ⟨P, hP⟩, true)) := by
    intro P hP
    have hcP := (hpen P hP).1
    have hf := hf2 ⟨P, hP⟩
    simp only at hf
    rw [← add_sum_erase P φ hcP, hf, sum_pair (hf1 ⟨P, hP⟩), ← add_assoc]
    have e1 : (f ⟨P, hP⟩).1 = g (some (e ⟨P, hP⟩, false)) := by simp [g]
    have e2 : (f ⟨P, hP⟩).2 = g (some (e ⟨P, hP⟩, true)) := by simp [g]
    have a1 := hφg (some (e ⟨P, hP⟩, false))
    have a2 := hφg (some (e ⟨P, hP⟩, true))
    rw [e1, e2]
    rw [hφc, a1, a2]
    rfl
  refine ⟨fun A => ∑ v ∈ A.val, φ v, ?_⟩
  rintro A B hAB ⟨x, hx⟩ hcol
  simp only at hcol
  rw [mem_inter] at hx
  have hAB' : A.val ≠ B.val := fun h => hAB (Subtype.ext h)
  have twoline : ∀ P ∈ L, ∀ Q ∈ L, P ≠ Q → x ∈ P → x ∈ Q → P.card < 3 →
      ∑ v ∈ P, φ v = ∑ v ∈ Q, φ v → False := by
    intro P hP Q hQ hPQ hxP hxQ h3 hs
    have hxc : x ≠ c := fun h => hc2 P hP h3 (h ▸ hxP)
    obtain ⟨y, hyP, hyx, hy⟩ := K P hP x hxP hxc
    obtain ⟨z, hzQ, hzx, hz⟩ := K Q hQ x hxQ hxc
    rw [hy, hz] at hs
    have := φinj (add_left_cancel hs)
    subst this
    exact two P hP Q hQ hPQ x y (Ne.symm hyx) hxP hyP hxQ hzQ
  by_cases hA3 : A.val.card < 3
  · exact twoline _ A.2 _ B.2 hAB' hx.1 hx.2 hA3 hcol
  by_cases hB3 : B.val.card < 3
  · exact twoline _ B.2 _ A.2 hAB'.symm hx.2 hx.1 hB3 hcol.symm
  push Not at hA3 hB3
  have hAT : A.val ∈ T := mem_filter.mpr ⟨A.2, hA3⟩
  have hBT : B.val ∈ T := mem_filter.mpr ⟨B.2, hB3⟩
  rw [h3sum _ hAT, h3sum _ hBT] at hcol
  have := e.injective (colLab_sum_inj _ _ hcol)
  exact hAB' (congrArg (fun z : T => z.val) this)

theorem goal : ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    55 ≤ L.card →
    (L.filter fun b => 3 ≤ b.card).card = 6 →
    (∀ b ∈ L, b.card ≤ 5) →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 13 →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  intro L hmin hlin hcov h55 h6 hmax hno hU
  have hne := meet_of_not5 _ h6 hno
  have hmeet : ∀ A ∈ L.filter (fun b => 3 ≤ b.card), ∀ B ∈ L.filter (fun b => 3 ≤ b.card),
      A ≠ B → (A ∩ B).card = 1 := by
    intro A hA B hB hAB
    have h1 := hlin A (mem_filter.1 hA).1 B (mem_filter.1 hB).1 hAB
    have h2 := (hne A hA B hB hAB).card_pos
    omega
  have hsz : ∀ A ∈ L.filter (fun b => 3 ≤ b.card), 3 ≤ A.card := fun A hA => (mem_filter.1 hA).2
  have hcovT : (L.filter fun b => 3 ≤ b.card).biUnion id = univ :=
    eq_univ_of_card _ (by rw [hU]; simp)
  have hsum := sum_card_le L hmin hlin h55 h6 hmax
  obtain ⟨c, hc⟩ := pencil_of_counts _ h6 hsz hmeet hcovT hsum
  exact color_of_pencil L c hmin hlin hcov h6 hc

end E19SixPencil

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 :=
  E19SixPencil.goal
