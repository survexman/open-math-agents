import OMAReductions.R_oeis_a258037_R1

-- Step oeis-a258037.R1.H1: hypothesis H1 of reduction oeis-a258037.R1
-- Credit: @survexman
-- H1 := ∀ a b : ℕ, consecutiveTerms a b → b ≤ 60 → b - a = 1 ∨ b - a = 2 ∨ b - a = 3

theorem OMA.solution : OMA.R_oeis_a258037_R1.H1 := by
  exact OMA.R_oeis_a258037_R1.h1

