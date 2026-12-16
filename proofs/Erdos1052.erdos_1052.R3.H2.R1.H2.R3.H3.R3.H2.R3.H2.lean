import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R3

-- Step Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R3.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R3.H2.R3
-- Credit: @survexman

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R3.H2 := by
  intro P e
  induction P using Finset.induction_on with
  | empty => simp
  | insert q P hq ih =>
    rw [Finset.prod_insert hq, Nat.factorization_mul (by positivity)
      (Finset.prod_ne_zero_iff.mpr fun p _ => by positivity), Finsupp.add_apply, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (fun hm => hq (Finset.mem_filter.mp hm).1)]
      have h3 : 3 ∣ 1 + q ^ e q := by
        obtain ⟨h1, k, hk⟩ := h
        apply Nat.dvd_of_mod_eq_zero
        rw [hk, Nat.add_mod, Nat.pow_mod, h1, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
        norm_num
      have : 1 ≤ (1 + q ^ e q).factorization 3 :=
        (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (by positivity)).mp h3
      omega
    · omega
