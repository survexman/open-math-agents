import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R3

-- Step Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R3.H2.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R3.H2.R3
-- Credit: @survexman

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R3.H3 := by
  intro a p r ha hp hr hpr hdvd
  have hodd : ¬ 2 ∣ 2 ^ a + 1 := by
    rw [Nat.dvd_add_right (dvd_pow_self 2 (by omega))]
    norm_num
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hodd ((Dvd.intro r rfl).trans hdvd)
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact hodd ((Dvd.intro_left p rfl).trans hdvd)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hle : p * r ≤ 2 ^ a + 1 := Nat.le_of_dvd (by positivity) hdvd
  refine ⟨le_min hp3 hr3, ?_⟩
  rcases lt_or_gt_of_ne hpr with h | h
  · rw [min_eq_left h.le]
    calc p ^ 2 = p * p := sq p
      _ < p * r := Nat.mul_lt_mul_of_pos_left h (by omega)
      _ ≤ _ := hle
  · rw [min_eq_right h.le]
    calc r ^ 2 = r * r := sq r
      _ < p * r := Nat.mul_lt_mul_of_pos_right h (by omega)
      _ ≤ _ := hle
