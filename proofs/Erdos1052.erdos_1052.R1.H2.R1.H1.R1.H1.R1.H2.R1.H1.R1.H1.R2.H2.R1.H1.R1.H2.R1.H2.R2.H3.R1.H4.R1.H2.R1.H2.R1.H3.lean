import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H4.R1.H2.R1.H2.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H4.R1.H2.R1.H2.R1
-- Credit: @survexman

namespace PublicH4H2H3Block8191

open scoped BigOperators

open private TernarySound.Refuted from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branchRoot :
    TernarySound.Refuted 12 8 88 (1666070008752804821335183196160, 1040292326344208513714515501135,
      [8191, 2251, 383, 191, 127, 73, 61, 43], 8191, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

theorem excluded :
    ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p →
      ∀ T : Finset ℕ,
      (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
      T.filter (· ≤ 8191) = ({5,11,19,31,37,43,47,61,73,127,191,383,563,2251,8191} : Finset ℕ) → False := by
  intro p prime high mod3 far T allowed balance window
  have normalized :
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [show 3*4 = 12 by decide, show (9 : ℕ)^4 = 3^8 by decide] using balance
  have profile := BalanceProfile.extract prime high mod3 (by omega : 12 ≤ p)
    far allowed normalized
  have steps := BalanceProfile.steps (bits := 88) (by decide : 2 ≤ 8) profile
  have gap := BalanceProfile.search_gap (bits := 88) profile
    (BalanceProfile.gap (by decide : 1 ≤ 8) profile)
  refine branchRoot T steps gap ?_
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · change (1666070008752804821335183196160 : ℚ) / 1040292326344208513714515501135 =
      ∏ r ∈ T.filter (· ≤ 8191), (1 + 1/(r : ℚ))
    rw [window]
    decide +kernel
  · intro q
    change q ∈ ([8191, 2251, 383, 191, 127, 73, 61, 43] : List ℕ) ↔
      q ∈ (T.filter (· ≤ 8191)).filter (fun t ↦ ∀ r ∈ T.filter (· ≤ 8191), ¬ t ∣ r+1)
    have tops :
        ([8191, 2251, 383, 191, 127, 73, 61, 43] : List ℕ).toFinset =
          (T.filter (· ≤ 8191)).filter (fun t ↦ ∀ r ∈ T.filter (· ≤ 8191), ¬ t ∣ r+1) := by
      rw [window]
      decide +kernel
    rw [← tops]
    exact List.mem_toFinset.symm
  · change 6 ≤ ∑ r ∈ T.filter (· ≤ 8191), (r+1).factorization 3
    have spent : (∑ r ∈ T.filter (· ≤ 8191), (r+1).factorization 3) = 6 := by
      rw [window]
      decide +kernel
    rw [spent]

end PublicH4H2H3Block8191

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro p prime high mod3 far T allowed balance W hW heq
  simp only [Finset.mem_singleton] at hW
  subst hW
  exact PublicH4H2H3Block8191.excluded p prime high mod3 far T allowed balance heq
