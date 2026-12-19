import OMAReductions.R_OeisA212844_conjecture_R1_H2_R1_H2_R2_H2_R1

-- Step OeisA212844.conjecture.R1.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction OeisA212844.conjecture.R1.H2.R1.H2.R2.H2.R1
-- Credit: @survexman
-- For v = 3 the bounds give h = 2k+1 with 19 ≤ k ≤ 63; each case has an explicit witness n
-- with 2^(n+2) % n = 8h, checked by the kernel.

theorem OMA.solution : OMA.R_OeisA212844_conjecture_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro h v hv hodd _ _ h300 hlt _
  subst hv
  obtain ⟨k, rfl⟩ := hodd
  norm_num at h300 hlt
  have hk1 : 19 ≤ k := by omega
  have hk2 : k ≤ 63 := by omega
  interval_cases k
  · exact ⟨712, by norm_num, by decide +kernel⟩
  · exact ⟨414, by norm_num, by decide +kernel⟩
  · exact ⟨406, by norm_num, by decide +kernel⟩
  · exact ⟨664, by norm_num, by decide +kernel⟩
  · exact ⟨930, by norm_num, by decide +kernel⟩
  · exact ⟨495, by norm_num, by decide +kernel⟩
  · exact ⟨1484, by norm_num, by decide +kernel⟩
  · exact ⟨714, by norm_num, by decide +kernel⟩
  · exact ⟨584, by norm_num, by decide +kernel⟩
  · exact ⟨568, by norm_num, by decide +kernel⟩
  · exact ⟨612, by norm_num, by decide +kernel⟩
  · exact ⟨536, by norm_num, by decide +kernel⟩
  · exact ⟨1000, by norm_num, by decide +kernel⟩
  · exact ⟨602, by norm_num, by decide +kernel⟩
  · exact ⟨890, by norm_num, by decide +kernel⟩
  · exact ⟨14668, by norm_num, by decide +kernel⟩
  · exact ⟨805, by norm_num, by decide +kernel⟩
  · exact ⟨676, by norm_num, by decide +kernel⟩
  · exact ⟨3268, by norm_num, by decide +kernel⟩
  · exact ⟨738, by norm_num, by decide +kernel⟩
  · exact ⟨854, by norm_num, by decide +kernel⟩
  · exact ⟨6862, by norm_num, by decide +kernel⟩
  · exact ⟨1320, by norm_num, by decide +kernel⟩
  · exact ⟨26727, by norm_num, by decide +kernel⟩
  · exact ⟨850, by norm_num, by decide +kernel⟩
  · exact ⟨7592, by norm_num, by decide +kernel⟩
  · exact ⟨41425, by norm_num, by decide +kernel⟩
  · exact ⟨13124, by norm_num, by decide +kernel⟩
  · exact ⟨966, by norm_num, by decide +kernel⟩
  · exact ⟨830, by norm_num, by decide +kernel⟩
  · exact ⟨1708, by norm_num, by decide +kernel⟩
  · exact ⟨1452, by norm_num, by decide +kernel⟩
  · exact ⟨1640, by norm_num, by decide +kernel⟩
  · exact ⟨1702, by norm_num, by decide +kernel⟩
  · exact ⟨4110, by norm_num, by decide +kernel⟩
  · exact ⟨3255, by norm_num, by decide +kernel⟩
  · exact ⟨693482, by norm_num, by decide +kernel⟩
  · exact ⟨1720, by norm_num, by decide +kernel⟩
  · exact ⟨7748, by norm_num, by decide +kernel⟩
  · exact ⟨39833, by norm_num, by decide +kernel⟩
  · exact ⟨5917, by norm_num, by decide +kernel⟩
  · exact ⟨2085, by norm_num, by decide +kernel⟩
  · exact ⟨1580, by norm_num, by decide +kernel⟩
  · exact ⟨1032, by norm_num, by decide +kernel⟩
  · exact ⟨2530, by norm_num, by decide +kernel⟩
