import OMAReductions.R_oeis_a397456_R1

-- Step oeis-a397456.R1.H1: hypothesis H1 of reduction oeis-a397456.R1
-- Credit: @survexman

namespace OMA.P_oeis_a397456_R1_H1

def isPr (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range 32).all (fun d => decide (d < 2) || decide (p < d * d) || decide (p % d ≠ 0))

lemma isPr_iff {p : ℕ} (hp : p < 1024) : p.Prime ↔ isPr p = true := by
  unfold isPr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  constructor
  · intro h
    refine ⟨h.two_le, ?_⟩
    intro d hd
    by_cases h2 : d < 2
    · exact Or.inl (Or.inl h2)
    by_cases h3 : p < d * d
    · exact Or.inl (Or.inr h3)
    right
    intro hm
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hm
    rcases (Nat.dvd_prime h).1 hdvd with h1 | h1
    · omega
    · have h2p := h.two_le
      subst h1
      nlinarith
  · rintro ⟨h2, hall⟩
    by_contra hnp
    have hp1 : p ≠ 1 := by omega
    have hmf := Nat.minFac_prime hp1
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hm2 := hmf.two_le
    have hlt : p.minFac < 32 := by
      by_contra hc
      push Not at hc
      have : 32 * 32 ≤ p.minFac * p.minFac := Nat.mul_le_mul hc hc
      rw [pow_two] at hsq
      omega
    have := hall p.minFac hlt
    rcases this with (h | h) | h
    · omega
    · rw [pow_two] at hsq; omega
    · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

def gc (n g : ℕ) : ℕ :=
  ((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter (fun p =>
    0 < g ∧ p + g < 10 ^ n ∧ isPr p = true ∧ isPr (p + g) = true ∧
      ∀ m ∈ Finset.Ioo p (p + g), isPr m = false)).card

lemma gap_eq {n g : ℕ} (hn : n ≤ 3) : OMA.S_oeis_a397456.gapCount n g = gc n g := by
  have h10 : 10 ^ n ≤ 1000 := by
    calc 10 ^ n ≤ 10 ^ 3 := Nat.pow_le_pow_right (by norm_num) hn
      _ = 1000 := by norm_num
  unfold OMA.S_oeis_a397456.gapCount gc
  congr 1
  apply Finset.filter_congr
  intro p hp
  rw [Finset.mem_Ico] at hp
  constructor
  · rintro ⟨hg, hlt, h1, h2, h3⟩
    refine ⟨hg, hlt, (isPr_iff (by omega)).1 h1, (isPr_iff (by omega)).1 h2, ?_⟩
    intro m hm
    have hm' := Finset.mem_Ioo.1 hm
    have := h3 m hm
    rw [isPr_iff (by omega)] at this
    simpa using this
  · rintro ⟨hg, hlt, h1, h2, h3⟩
    refine ⟨hg, hlt, (isPr_iff (by omega)).2 h1, (isPr_iff (by omega)).2 h2, ?_⟩
    intro m hm
    have hm' := Finset.mem_Ioo.1 hm
    have := h3 m hm
    rw [isPr_iff (by omega)]
    simp [this]

lemma gapBound : ∀ p < 980, ∃ m < 20, isPr (p + 1 + m) = true := by
  decide +kernel

lemma gc_big {n g : ℕ} (hn : n ≤ 3) (hg : 20 < g) : gc n g = 0 := by
  have h10 : 10 ^ n ≤ 1000 := by
    calc 10 ^ n ≤ 10 ^ 3 := Nat.pow_le_pow_right (by norm_num) hn
      _ = 1000 := by norm_num
  unfold gc
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro p - ⟨-, hlt, -, -, h3⟩
  obtain ⟨m, hm, hpr⟩ := gapBound p (by omega)
  have := h3 (p + 1 + m) (Finset.mem_Ioo.2 ⟨by omega, by omega⟩)
  rw [hpr] at this
  exact Bool.noConfusion this

lemma small : ∀ n ∈ Finset.Icc 2 3, ∀ k ∈ Finset.Icc 1 10, k ≠ 3 → gc n (2 * k) < gc n 6 := by
  decide +kernel

end OMA.P_oeis_a397456_R1_H1

open OMA.P_oeis_a397456_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a397456_R1.H1 := by
  unfold OMA.R_oeis_a397456_R1.H1
  intro n hn k hk h6
  have hn3 : n ≤ 3 := (Finset.mem_Icc.1 hn).2
  unfold OMA.S_oeis_a397456.a
  rw [gap_eq hn3, gap_eq hn3]
  have hk1 := (Finset.mem_Ico.1 hk).1
  by_cases hk10 : k ≤ 10
  · exact small n hn k (Finset.mem_Icc.2 ⟨hk1, hk10⟩) (by omega)
  · rw [gc_big hn3 (by omega)]
    have := small n hn 1 (by decide) (by decide)
    omega

