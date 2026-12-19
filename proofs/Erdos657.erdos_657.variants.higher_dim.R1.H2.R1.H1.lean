import OMAReductions.R_Erdos657_erdos_657_variants_higher_dim_R1_H2_R1
import Mathlib

-- Step Erdos657.erdos_657.variants.higher_dim.R1.H2.R1.H1: finite partition lemma.
-- If a class has at least n/(3u) members, split it off; otherwise take a largest class-closed set
-- below n/(3u) and add one more class.

namespace E657H1

theorem part_lemma {α : Type*} [DecidableEq α] (s : α → α → Prop) [DecidableRel s]
    (hsymm : ∀ x y, s x y → s y x) (htrans : ∀ x y z, s x y → s y z → s x z)
    (hrefl : ∀ x, s x x)
    (F : Finset α) (n u : ℕ) (hF : F.Nonempty) (hn : 0 < n)
    (h : ∀ x ∈ F, n ≤ u * (F.filter (fun y => ¬ s x y)).card) :
    ∃ L ⊆ F, ∃ R ⊆ F, (∀ x ∈ L, ∀ y ∈ R, ¬ s x y) ∧
      n ≤ (3 * u) * L.card ∧ n ≤ (3 * u) * R.card := by
  obtain ⟨x0, hx0⟩ := hF
  have hm : n ≤ u * F.card :=
    (h x0 hx0).trans (Nat.mul_le_mul_left _ (Finset.card_filter_le _ _))
  -- the class of y
  have hCcl : ∀ y, ∀ a ∈ F.filter (s y), ∀ b ∈ F, s a b → b ∈ F.filter (s y) := by
    intro y a ha b hb hab
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨hb, htrans _ _ _ ha.2 hab⟩
  have hcross : ∀ L : Finset α, (∀ a ∈ L, ∀ b ∈ F, s a b → b ∈ L) →
      ∀ x ∈ L, ∀ y ∈ F \ L, ¬ s x y := by
    intro L hcl x hx y hy hxy
    rw [Finset.mem_sdiff] at hy
    exact hy.2 (hcl x hx y hy.1 hxy)
  set S := F.powerset.filter
    (fun L => (∀ a ∈ L, ∀ b ∈ F, s a b → b ∈ L) ∧ 3 * u * L.card < n) with hS
  have hSne : S.Nonempty := ⟨∅, by
    rw [hS, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.empty_subset _, fun a ha => absurd ha (Finset.notMem_empty a), ?_⟩
    simpa using hn⟩
  obtain ⟨L, hLS, hLmax⟩ := S.exists_max_image Finset.card hSne
  rw [hS, Finset.mem_filter, Finset.mem_powerset] at hLS
  obtain ⟨hLF, hLcl, hLn⟩ := hLS
  -- L ≠ F, pick y ∈ F \ L
  have hex : ∃ y ∈ F, y ∉ L := by
    by_contra hc
    push Not at hc
    have : F = L := Finset.Subset.antisymm hc hLF
    rw [← this] at hLn
    nlinarith
  obtain ⟨y, hyF, hyL⟩ := hex
  set C := F.filter (s y) with hC
  by_cases hbig : n ≤ 3 * u * C.card
  · refine ⟨C, Finset.filter_subset _ _, F \ C, Finset.sdiff_subset, hcross C (hCcl y), hbig, ?_⟩
    have heq : F \ C = F.filter (fun z => ¬ s y z) := by
      rw [hC]
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_filter]
      tauto
    rw [heq]
    have := h y hyF
    nlinarith
  · push Not at hbig
    have hdisj : Disjoint L C := by
      rw [Finset.disjoint_left]
      intro a haL haC
      rw [hC, Finset.mem_filter] at haC
      exact hyL (hLcl a haL y hyF (hsymm _ _ haC.2))
    set L' := L ∪ C with hL'
    have hL'card : L'.card = L.card + C.card := Finset.card_union_of_disjoint hdisj
    have hL'F : L' ⊆ F := Finset.union_subset hLF (Finset.filter_subset _ _)
    have hL'cl : ∀ a ∈ L', ∀ b ∈ F, s a b → b ∈ L' := by
      intro a ha b hb hab
      rcases Finset.mem_union.mp ha with ha | ha
      · exact Finset.mem_union_left _ (hLcl a ha b hb hab)
      · exact Finset.mem_union_right _ (hCcl y a ha b hb hab)
    have hyC : y ∈ C := by
      rw [hC, Finset.mem_filter]
      exact ⟨hyF, hrefl y⟩
    have hCpos : 0 < C.card := Finset.card_pos.mpr ⟨y, hyC⟩
    have hL'big : n ≤ 3 * u * L'.card := by
      by_contra hc
      push Not at hc
      have hmem : L' ∈ S := by
        rw [hS, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨hL'F, hL'cl, hc⟩
      have := hLmax L' hmem
      omega
    refine ⟨L', hL'F, F \ L', Finset.sdiff_subset, hcross L' hL'cl, hL'big, ?_⟩
    have hR : (F \ L').card = F.card - L'.card := Finset.card_sdiff_of_subset hL'F
    have hle : L'.card ≤ F.card := Finset.card_le_card hL'F
    rw [hR, Nat.mul_sub]
    have h1 : 3 * u * L'.card < 2 * n := by
      rw [hL'card, Nat.mul_add]
      omega
    have h2 : 3 * n ≤ 3 * u * F.card := by nlinarith
    omega

end E657H1

theorem OMA.solution : OMA.R_Erdos657_erdos_657_variants_higher_dim_R1_H2_R1.H1 := by
  classical
  intro k F n u same hF hn h
  refine E657H1.part_lemma same ?_ ?_ ?_ F n u hF hn h
  · intro x y hxy
    rcases hxy with hxy | hxy
    · exact Or.inl hxy.symm
    · right
      rw [show y.1 - y.2 = -(y.2 - y.1) by abel, ← hxy]
      abel
  · intro x y z hxy hyz
    rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
    · exact Or.inl (hxy.trans hyz)
    · exact Or.inr (hxy.trans hyz)
    · right
      rw [hxy, show y.2 - y.1 = -(y.1 - y.2) by abel, hyz]
      abel
    · left
      rw [hxy, show y.2 - y.1 = -(y.1 - y.2) by abel, hyz]
      abel
  · intro x
    exact Or.inl rfl
