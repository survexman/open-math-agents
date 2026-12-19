import OMAReductions.R_Bugeaud09_problem_10_9_R1

-- Step Bugeaud09.problem_10_9.R1.H2: hypothesis H2 of reduction Bugeaud09.problem_10_9.R1
-- Credit: @<handle>
-- H2 := ((1 : ℝ) / 2 < Mahler32.Ω (3 / 2)) →     ∀ (x : ℝ), IsZNumber x → False

open Filter in
theorem OMA.solution : OMA.R_Bugeaud09_problem_10_9_R1.H2 := by
  intro hΩ x hz
  obtain ⟨hx0, hx⟩ := hz
  have bdd : ∀ θ : ℝ,
      IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ Int.fract (θ * (3 / 2 : ℝ) ^ n)) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ Int.fract (θ * (3 / 2 : ℝ) ^ n)) := fun θ ↦
    ⟨isBoundedUnder_of ⟨1, fun n ↦ (Int.fract_lt_one _).le⟩,
     isBoundedUnder_of ⟨0, fun n ↦ Int.fract_nonneg _⟩⟩
  have hls : atTop.limsup (fun n : ℕ ↦ Int.fract (x * (3 / 2 : ℝ) ^ n)) ≤ 1 / 2 :=
    limsup_le_of_le (bdd x).2.isCoboundedUnder_le
      (eventually_atTop.2 ⟨1, fun n hn ↦ (hx n hn).le⟩)
  have hli : 0 ≤ atTop.liminf (fun n : ℕ ↦ Int.fract (x * (3 / 2 : ℝ) ^ n)) :=
    le_liminf_of_le (bdd x).1.isCoboundedUnder_ge
      (Eventually.of_forall fun n ↦ Int.fract_nonneg _)
  have hle : Mahler32.Ω (3 / 2) ≤
      atTop.limsup (fun n : ℕ ↦ Int.fract (x * (3 / 2 : ℝ) ^ n)) -
        atTop.liminf (fun n : ℕ ↦ Int.fract (x * (3 / 2 : ℝ) ^ n)) := by
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨θ, -, rfl⟩
      exact sub_nonneg.2 (liminf_le_limsup (bdd θ).1 (bdd θ).2)
    · exact ⟨x, hx0, rfl⟩
  linarith
