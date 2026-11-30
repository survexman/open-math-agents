import OMAStatements.S_oeis_a229166

-- Reduction oeis-a229166.R1 of A229166: Number of ordered ways to write n = x*(x+1)/2 + y with y*(y+1)/2 + 1 prime, where x and y are nonnegative integers.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- What main proves: the first sentence (x, y >= 0) follows from the second one (x, y > 0) except at
-- n = 1, 3, 60, which get explicit witnesses (x = 0); the second sentence is verified for every
-- n up to the bound below by a kernel-checked trial-division certificate (largest triangular
-- number first, so the primes to certify stay small). What is left is the second sentence beyond the
-- bound, split by the parity of n: H1 (n even), H2 (n odd).

namespace OMA.R_oeis_a229166_R1

def H1 : Prop :=
  ∀ n : ℕ, 2000 < n → Even n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x * (x + 1) / 2 + y = n ∧ Nat.Prime (y * (y + 1) / 2 + 1)

def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → Odd n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x * (x + 1) / 2 + y = n ∧ Nat.Prime (y * (y + 1) / 2 + 1)

/-- Trial division certificate: no divisor `2 ≤ d ≤ y` of `v` with `d * d ≤ v`. -/
lemma prime_of_trial (v y : ℕ) (hv : 2 ≤ v) (hy : v < (y + 1) * (y + 1))
    (h : (List.range (y + 1)).all (fun d => d < 2 || v < d * d || v % d != 0) = true) :
    v.Prime := by
  by_contra hp
  have hsq : v.minFac ^ 2 ≤ v := Nat.minFac_sq_le_self (by omega) hp
  have hpr : v.minFac.Prime := Nat.minFac_prime (by omega)
  have h2 := hpr.two_le
  have hle : v.minFac ≤ y := by
    by_contra hc
    push Not at hc
    have : (y + 1) * (y + 1) ≤ v.minFac ^ 2 := by nlinarith
    omega
  have hlt : v.minFac < y + 1 := by omega
  have hm := List.all_eq_true.mp h v.minFac (List.mem_range.mpr hlt)
  have hd : v % v.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd v)
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hm
  rcases hm with (hm | hm) | hm
  · omega
  · nlinarith
  · exact hm hd

set_option maxRecDepth 100000 in
lemma check_fin :
    (List.range 2001).all (fun n => n == 0 || n == 1 || n == 3 || n == 60 ||
      (List.range 66).any (fun i =>
        decide (0 < 65 - i) && decide ((65 - i) * (65 - i + 1) / 2 < n) &&
          (List.range (n - (65 - i) * (65 - i + 1) / 2 + 1)).all (fun d => d < 2 ||
            (n - (65 - i) * (65 - i + 1) / 2) * (n - (65 - i) * (65 - i + 1) / 2 + 1) / 2 + 1 < d * d ||
            ((n - (65 - i) * (65 - i + 1) / 2) * (n - (65 - i) * (65 - i + 1) / 2 + 1) / 2 + 1) % d
              != 0))) = true := by
  decide +kernel

lemma fin_part (n : ℕ) (hn : 0 < n) (hN : n ≤ 2000) (hS : n ∉ ({1, 3, 60} : Finset ℕ)) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x * (x + 1) / 2 + y = n ∧ Nat.Prime (y * (y + 1) / 2 + 1) := by
  have h := List.all_eq_true.mp check_fin n (List.mem_range.mpr (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hS
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with (((h0 | h1) | h3) | h60) | ⟨i, -, ⟨hx, hT⟩, hall⟩
  · omega
  · omega
  · omega
  · omega
  · refine ⟨65 - i, n - (65 - i) * (65 - i + 1) / 2, hx, by omega, by omega, ?_⟩
    generalize hy : n - (65 - i) * (65 - i + 1) / 2 = y at hall ⊢
    have hy1 : 1 ≤ y := by omega
    have h1 : 1 ≤ y * (y + 1) / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith)
    have h2 : y * (y + 1) / 2 ≤ y * (y + 1) := Nat.div_le_self _ _
    exact prime_of_trial _ y (by omega) (by nlinarith) hall

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229166.main := by
  intro h1 h2
  have part2 : ∀ n : ℕ, 0 < n → n ∉ ({1, 3, 60} : Finset ℕ) →
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x * (x + 1) / 2 + y = n ∧
        Nat.Prime (y * (y + 1) / 2 + 1) := by
    intro n hn hS
    by_cases hN : n ≤ 2000
    · exact fin_part n hn hN hS
    · rcases Nat.even_or_odd n with he | ho
      · exact h1 n (by omega) he
      · exact h2 n (by omega) ho
  refine ⟨fun n hn => ?_, part2⟩
  by_cases hS : n ∈ ({1, 3, 60} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · exact ⟨0, 1, by norm_num, by norm_num⟩
    · exact ⟨0, 3, by norm_num, by norm_num⟩
    · exact ⟨0, 60, by norm_num, by norm_num⟩
  · obtain ⟨x, y, -, -, h, hp⟩ := part2 n hn hS
    exact ⟨x, y, h, hp⟩

end OMA.R_oeis_a229166_R1
