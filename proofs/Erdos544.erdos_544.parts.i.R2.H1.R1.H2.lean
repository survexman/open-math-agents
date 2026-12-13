import OMAReductions.R_Erdos544_erdos_544_parts_i_R2_H1_R1

-- Step Erdos544.erdos_544.parts.i.R2.H1.R1.H2: hypothesis H2 of reduction Erdos544.erdos_544.parts.i.R2.H1.R1
-- Credit: @survexman
-- H2 := ∀ (X : Type) [Fintype X] [Nonempty X] [DecidableEq X] (t : ℕ)     (E : Fin t → Finset X) (D : Finset (Fin t))     (N : Fin t → Finset (Fin t)) (p : Fin t → ℚ),     let A := fun S : Finset (Fin t) => univ.filter (fun w => ∀ j ∈ S, w ∉ E j)     (∀ i, N i ⊆ D ∧ i ∉ N i) →     (∀ i, 0 ≤ p i ∧ (i ∈ D → p i < 1)) →     (∀ i, ((E i).card : ℚ) ≤ p i * (∏ j ∈ N i, (1 - p j)) * Fintype.card X) →     (∀ i S, S ⊆ D → i ∉ S → Disjoint S (N i) →       (E i ∩ A S).card * Fintype.card X ≤ (E i).card * (A S).card) →     (A D).Nonempty ∧ ∀ i ∈ Dᶜ, ((E i ∩ A D).card : ℚ) ≤ p i * (A D).card


open Finset

namespace LLLs139

variable {X : Type} [Fintype X] [DecidableEq X] {t : ℕ}

/-- outcomes avoiding all events in S -/
def AV (E : Fin t → Finset X) (S : Finset (Fin t)) : Finset X :=
  univ.filter (fun w => ∀ j ∈ S, w ∉ E j)

lemma AV_anti (E : Fin t → Finset X) {S T : Finset (Fin t)} (h : S ⊆ T) :
    AV E T ⊆ AV E S := by
  intro w hw
  simp only [AV, mem_filter, mem_univ, true_and] at hw ⊢
  exact fun j hj => hw j (h hj)

lemma AV_insert_card (E : Fin t → Finset X) (S : Finset (Fin t)) (j : Fin t) :
    ((AV E (insert j S)).card : ℚ) = (AV E S).card - (E j ∩ AV E S).card := by
  have h1 : AV E (insert j S) = AV E S \ (E j ∩ AV E S) := by
    ext w
    simp only [AV, mem_filter, mem_univ, true_and, mem_insert, mem_sdiff, mem_inter]
    constructor
    · intro h
      exact ⟨fun k hk => h k (Or.inr hk), fun h' => h j (Or.inl rfl) h'.1⟩
    · rintro ⟨h, h'⟩ k hk
      rcases hk with rfl | hk
      · exact fun hw => h' ⟨hw, h⟩
      · exact h k hk
  rw [h1, card_sdiff_of_subset inter_subset_right]
  rw [Nat.cast_sub (card_le_card inter_subset_right)]

/-- the "good" property of S -/
def Good (E : Fin t → Finset X) (p : Fin t → ℚ) (S : Finset (Fin t)) : Prop :=
  ∀ i, i ∉ S → ((E i ∩ AV E S).card : ℚ) ≤ p i * (AV E S).card

lemma chain (E : Fin t → Finset X) (D : Finset (Fin t)) (p : Fin t → ℚ)
    (hp : ∀ i ∈ D, 0 ≤ p i ∧ p i < 1) (T : Finset (Fin t)) :
    ∀ R : Finset (Fin t), R ⊆ D → Disjoint R T →
      (∀ U ⊆ T ∪ R, U.card < (T ∪ R).card → Good E p U) →
      (∏ j ∈ R, (1 - p j)) * (AV E T).card ≤ (AV E (T ∪ R)).card := by
  intro R
  induction R using Finset.induction_on with
  | empty => intro _ _ _; simp
  | @insert j R0 hj ih =>
    intro hRD hdisj hgood
    have hjD : j ∈ D := hRD (mem_insert_self j R0)
    have hR0D : R0 ⊆ D := fun x hx => hRD (mem_insert_of_mem hx)
    have hdisj0 : Disjoint R0 T := disjoint_of_subset_left (subset_insert j R0) hdisj
    have hjT : j ∉ T := fun h => (disjoint_left.mp hdisj) (mem_insert_self j R0) h
    have hjU : j ∉ T ∪ R0 := by
      rw [mem_union]; rintro (h | h)
      · exact hjT h
      · exact hj h
    have hU : T ∪ insert j R0 = insert j (T ∪ R0) := by
      ext x; simp only [mem_union, mem_insert]; tauto
    have hsub : T ∪ R0 ⊆ T ∪ insert j R0 := union_subset_union (subset_refl _) (subset_insert _ _)
    have hcard : (T ∪ R0).card < (T ∪ insert j R0).card := by
      rw [hU, card_insert_of_notMem hjU]; omega
    have ih' := ih hR0D hdisj0 (fun U hU' hc => hgood U (hU'.trans hsub) (lt_trans hc hcard))
    have hg := hgood (T ∪ R0) hsub hcard j hjU
    rw [prod_insert hj, hU, AV_insert_card]
    have h1 : 0 ≤ 1 - p j := by linarith [(hp j hjD).2]
    calc (1 - p j) * (∏ x ∈ R0, (1 - p x)) * ((AV E T).card : ℚ)
        = (1 - p j) * ((∏ x ∈ R0, (1 - p x)) * (AV E T).card) := by ring
      _ ≤ (1 - p j) * (AV E (T ∪ R0)).card := mul_le_mul_of_nonneg_left ih' h1
      _ ≤ _ := by linarith

lemma prod_le_prod_sub (D : Finset (Fin t)) (p : Fin t → ℚ)
    (hp : ∀ i ∈ D, 0 ≤ p i ∧ p i < 1) {S M : Finset (Fin t)} (hSM : S ⊆ M) (hM : M ⊆ D) :
    (∏ j ∈ M, (1 - p j)) ≤ ∏ j ∈ S, (1 - p j) := by
  rw [← prod_sdiff hSM]
  have h1 : (∏ j ∈ M \ S, (1 - p j)) ≤ 1 := by
    apply prod_le_one
    · intro i hi; have := hp i (hM (mem_sdiff.mp hi).1); linarith
    · intro i hi; have := hp i (hM (mem_sdiff.mp hi).1); linarith
  have h0 : 0 ≤ ∏ j ∈ S, (1 - p j) := by
    apply prod_nonneg; intro i hi; have := hp i (hM (hSM hi)); linarith
  nlinarith

lemma good_all (E : Fin t → Finset X) (D : Finset (Fin t)) (N : Fin t → Finset (Fin t))
    (p : Fin t → ℚ) (hN : ∀ i, N i ⊆ D) (hp0 : ∀ i, 0 ≤ p i) (hp : ∀ i ∈ D, 0 ≤ p i ∧ p i < 1)
    (hE : ∀ i, ((E i).card : ℚ) ≤ p i * (∏ j ∈ N i, (1 - p j)) * Fintype.card X)
    (hL : ∀ i S, S ⊆ D → i ∉ S → Disjoint S (N i) →
      (E i ∩ AV E S).card * Fintype.card X ≤ (E i).card * (AV E S).card)
    (hX : 0 < Fintype.card X) :
    ∀ n, ∀ S : Finset (Fin t), S ⊆ D → S.card = n → Good E p S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hSD hSn i hi
  set S2 := S.filter (fun j => j ∉ N i) with hS2
  have hS2S : S2 ⊆ S := filter_subset _ _
  have hS2D : S2 ⊆ D := hS2S.trans hSD
  have hiS2 : i ∉ S2 := fun h => hi (hS2S h)
  have hdisj : Disjoint S2 (N i) := by
    rw [disjoint_left]; intro x hx; exact (mem_filter.mp hx).2
  have hL' := hL i S2 hS2D hiS2 hdisj
  have hXq : (0 : ℚ) < Fintype.card X := by exact_mod_cast hX
  -- |E i ∩ A S| ≤ |E i ∩ A S2|
  have h1 : ((E i ∩ AV E S).card : ℚ) ≤ (E i ∩ AV E S2).card := by
    exact_mod_cast card_le_card (inter_subset_inter_left (AV_anti E hS2S))
  have h2 : ((E i ∩ AV E S2).card : ℚ) * Fintype.card X ≤ (E i).card * (AV E S2).card := by
    exact_mod_cast hL'
  -- chain from S2 to S
  have hU : S2 ∪ (S \ S2) = S := union_sdiff_of_subset hS2S
  have hch := chain E D p hp S2 (S \ S2) (sdiff_subset.trans hSD) sdiff_disjoint
    (by
      intro U hU' hc
      rw [hU] at hU' hc
      exact ih U.card (hSn ▸ hc) U (hU'.trans hSD) rfl)
  rw [hU] at hch
  have hsub : S \ S2 ⊆ N i := by
    intro x hx
    rw [mem_sdiff] at hx
    by_contra h
    exact hx.2 (mem_filter.mpr ⟨hx.1, h⟩)
  have hprod := prod_le_prod_sub D p hp hsub (hN i)
  have hA2 : (0 : ℚ) ≤ (AV E S2).card := by positivity
  have hpi := hp0 i
  have hprod0 : (0 : ℚ) ≤ ∏ j ∈ N i, (1 - p j) := by
    apply prod_nonneg; intro j hj; have := hp j (hN i hj); linarith
  -- combine
  have h3 : ((E i ∩ AV E S2).card : ℚ) * Fintype.card X ≤
      p i * (∏ j ∈ N i, (1 - p j)) * (AV E S2).card * Fintype.card X := by
    calc ((E i ∩ AV E S2).card : ℚ) * Fintype.card X ≤ (E i).card * (AV E S2).card := h2
      _ ≤ p i * (∏ j ∈ N i, (1 - p j)) * Fintype.card X * (AV E S2).card :=
          mul_le_mul_of_nonneg_right (hE i) hA2
      _ = _ := by ring
  have h4 : ((E i ∩ AV E S2).card : ℚ) ≤ p i * (∏ j ∈ N i, (1 - p j)) * (AV E S2).card :=
    le_of_mul_le_mul_right h3 hXq
  calc ((E i ∩ AV E S).card : ℚ) ≤ (E i ∩ AV E S2).card := h1
    _ ≤ p i * ((∏ j ∈ N i, (1 - p j)) * (AV E S2).card) := by linarith
    _ ≤ p i * ((∏ j ∈ S \ S2, (1 - p j)) * (AV E S2).card) := by
        apply mul_le_mul_of_nonneg_left _ hpi
        exact mul_le_mul_of_nonneg_right hprod hA2
    _ ≤ p i * (AV E S).card := mul_le_mul_of_nonneg_left hch hpi

lemma main_lll (X : Type) [Fintype X] [Nonempty X] [DecidableEq X] (t : ℕ)
    (E : Fin t → Finset X) (D : Finset (Fin t))
    (N : Fin t → Finset (Fin t)) (p : Fin t → ℚ)
    (hN : ∀ i, N i ⊆ D ∧ i ∉ N i)
    (hp : ∀ i, 0 ≤ p i ∧ (i ∈ D → p i < 1))
    (hE : ∀ i, ((E i).card : ℚ) ≤ p i * (∏ j ∈ N i, (1 - p j)) * Fintype.card X)
    (hL : ∀ i S, S ⊆ D → i ∉ S → Disjoint S (N i) →
      (E i ∩ AV E S).card * Fintype.card X ≤ (E i).card * (AV E S).card) :
    (AV E D).Nonempty ∧ ∀ i ∈ Dᶜ, ((E i ∩ AV E D).card : ℚ) ≤ p i * (AV E D).card := by
  have hX : 0 < Fintype.card X := Fintype.card_pos
  have hpD : ∀ i ∈ D, 0 ≤ p i ∧ p i < 1 := fun i hi => ⟨(hp i).1, (hp i).2 hi⟩
  have hgood := good_all E D N p (fun i => (hN i).1) (fun i => (hp i).1) hpD hE hL hX
  refine ⟨?_, ?_⟩
  · have hch := chain E D p hpD ∅ D (subset_refl _) (disjoint_empty_right _)
      (fun U hU hc => hgood U.card U (by simpa using hU) rfl)
    have hAe : AV E (∅ : Finset (Fin t)) = univ := by
      ext w; simp [AV]
    rw [hAe, card_univ, empty_union] at hch
    have hpos : (0 : ℚ) < ∏ j ∈ D, (1 - p j) := by
      apply prod_pos; intro j hj; linarith [(hpD j hj).2]
    have hXq : (0 : ℚ) < Fintype.card X := by exact_mod_cast hX
    have : (0 : ℚ) < (AV E D).card := lt_of_lt_of_le (mul_pos hpos hXq) hch
    exact card_pos.mp (by exact_mod_cast this)
  · intro i hi
    exact hgood D.card D (subset_refl _) rfl i (by simpa using hi)

end LLLs139


theorem OMA.solution : OMA.R_Erdos544_erdos_544_parts_i_R2_H1_R1.H2 := by
  intro X _ _ _ t E D N p A hN hp hE hL
  exact LLLs139.main_lll X t E D N p hN hp hE hL
