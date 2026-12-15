import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R3

-- Step HardyLittlewood.second_hardy_littlewood_conjecture.R1.H2.R3.H1: hypothesis H1 of reduction HardyLittlewood.second_hardy_littlewood_conjecture.R1.H2.R3
-- Credit: @survexman
-- H1 := ∀ r < 210, ∀ y : ℕ, 27 ≤ y → y ≤ 134 → Nat.count (fun i => (r+i+1) % 2 ≠ 0 ∧ (r+i+1) % 3 ≠ 0 ∧ (r+i+1) % 5 ≠ 0 ∧ (r+i+1) % 7 ≠ 0) y ≤ π y

open scoped Nat.Prime in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R3.H1 := by
  have X : ∀ y : ℕ, y < 135 → 27 ≤ y → ∀ r < 210, Nat.count (fun i => (r+i+1) % 2 ≠ 0 ∧
      (r+i+1) % 3 ≠ 0 ∧ (r+i+1) % 5 ≠ 0 ∧ (r+i+1) % 7 ≠ 0) y ≤ π y := by
    decide +kernel
  intro r hr y h1 h2
  exact X y (by omega) h1 r hr
