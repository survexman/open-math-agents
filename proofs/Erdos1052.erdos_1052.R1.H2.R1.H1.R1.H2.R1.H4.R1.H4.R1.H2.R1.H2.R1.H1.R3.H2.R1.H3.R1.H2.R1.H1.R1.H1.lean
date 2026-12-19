import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro n hn
  subst hn
  constructor
  · intro h
    exfalso
    have h1 := h.1
    simp [Erdos1052.properUnitaryDivisors] at h1
  · rintro ⟨-, h⟩
    simp at h
