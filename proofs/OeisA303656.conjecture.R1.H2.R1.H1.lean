import OMAReductions.R_OeisA303656_conjecture_R1_H2_R1
import Mathlib.NumberTheory.SumTwoSquares

-- Step OeisA303656.conjecture.R1.H2.R1.H1: hypothesis H1 of reduction OeisA303656.conjecture.R1.H2.R1
-- Credit: @survexman
-- Fermat–Euler sum of two squares theorem, `Nat.eq_sq_add_sq_iff` in Mathlib.

theorem OMA.solution : OMA.R_OeisA303656_conjecture_R1_H2_R1.H1 := by
  intro m hm
  exact Nat.eq_sq_add_sq_iff.mpr hm
