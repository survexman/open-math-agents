import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H4.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H4.R1.H2.R1.H3.R1
-- Credit: @survexman

namespace PublicH4H2H3R1H1Blocks

open scoped BigOperators

open private TernarySound.Refuted from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branchRoot0 :
    TernarySound.Refuted 12 8 88 (358210600516429255963689615360, 223630836812507086198341298435,
      [1951, 1523, 751, 383, 191, 73, 43], 1951, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

theorem excluded0 :
    ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p →
      ∀ T : Finset ℕ,
      (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
      T.filter (· ≤ 1951) = ({5,11,19,31,37,43,47,61,73,127,191,383,751,1523,1951} : Finset ℕ) → False := by
  intro p prime high mod3 far T allowed balance window
  have normalized :
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [show 3*4 = 12 by decide, show (9 : ℕ)^4 = 3^8 by decide] using balance
  have profile := BalanceProfile.extract prime high mod3 (by omega : 12 ≤ p)
    far allowed normalized
  have steps := BalanceProfile.steps (bits := 88) (by decide : 2 ≤ 8) profile
  have gap := BalanceProfile.search_gap (bits := 88) profile
    (BalanceProfile.gap (by decide : 1 ≤ 8) profile)
  refine branchRoot0 T steps gap ?_
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · change (358210600516429255963689615360 : ℚ) / 223630836812507086198341298435 =
      ∏ r ∈ T.filter (· ≤ 1951), (1 + 1/(r : ℚ))
    rw [window]
    decide +kernel
  · intro q
    change q ∈ ([1951, 1523, 751, 383, 191, 73, 43] : List ℕ) ↔
      q ∈ (T.filter (· ≤ 1951)).filter (fun t ↦ ∀ r ∈ T.filter (· ≤ 1951), ¬ t ∣ r+1)
    have tops :
        ([1951, 1523, 751, 383, 191, 73, 43] : List ℕ).toFinset =
          (T.filter (· ≤ 1951)).filter (fun t ↦ ∀ r ∈ T.filter (· ≤ 1951), ¬ t ∣ r+1) := by
      rw [window]
      decide +kernel
    rw [← tops]
    exact List.mem_toFinset.symm
  · change 6 ≤ ∑ r ∈ T.filter (· ≤ 1951), (r+1).factorization 3
    have spent : (∑ r ∈ T.filter (· ≤ 1951), (r+1).factorization 3) = 6 := by
      rw [window]
      decide +kernel
    rw [spent]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branchRoot1 :
    TernarySound.Refuted 12 8 88 (1239007784671461286473265955843287114872686993599358424489582919680, 773508854452907888452401280778834864197153130112555510314574146455,
      [131071, 32887, 16381, 12241, 6007, 1523, 73, 61], 131071, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

theorem excluded1 :
    ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p →
      ∀ T : Finset ℕ,
      (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
      T.filter (· ≤ 131071) = ({5,11,19,31,37,43,47,61,73,127,257,383,751,1523,1531,3061,4111,6007,6121,8191,12241,16381,32887,131071} : Finset ℕ) → False := by
  intro p prime high mod3 far T allowed balance window
  have normalized :
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [show 3*4 = 12 by decide, show (9 : ℕ)^4 = 3^8 by decide] using balance
  have profile := BalanceProfile.extract prime high mod3 (by omega : 12 ≤ p)
    far allowed normalized
  have steps := BalanceProfile.steps (bits := 88) (by decide : 2 ≤ 8) profile
  have gap := BalanceProfile.search_gap (bits := 88) profile
    (BalanceProfile.gap (by decide : 1 ≤ 8) profile)
  refine branchRoot1 T steps gap ?_
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · change (1239007784671461286473265955843287114872686993599358424489582919680 : ℚ) / 773508854452907888452401280778834864197153130112555510314574146455 =
      ∏ r ∈ T.filter (· ≤ 131071), (1 + 1/(r : ℚ))
    rw [window]
    decide +kernel
  · intro q
    change q ∈ ([131071, 32887, 16381, 12241, 6007, 1523, 73, 61] : List ℕ) ↔
      q ∈ (T.filter (· ≤ 131071)).filter (fun t ↦ ∀ r ∈ T.filter (· ≤ 131071), ¬ t ∣ r+1)
    have tops :
        ([131071, 32887, 16381, 12241, 6007, 1523, 73, 61] : List ℕ).toFinset =
          (T.filter (· ≤ 131071)).filter (fun t ↦ ∀ r ∈ T.filter (· ≤ 131071), ¬ t ∣ r+1) := by
      rw [window]
      decide +kernel
    rw [← tops]
    exact List.mem_toFinset.symm
  · change 6 ≤ ∑ r ∈ T.filter (· ≤ 131071), (r+1).factorization 3
    have spent : (∑ r ∈ T.filter (· ≤ 131071), (r+1).factorization 3) = 6 := by
      rw [window]
      decide +kernel
    rw [spent]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branchRoot2 :
    TernarySound.Refuted 12 8 88 (761503856964640947007358238720, 475536849011250636052016693515,
      [4127, 1531, 751, 191, 127, 73, 61], 4127, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

theorem excluded2 :
    ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p →
      ∀ T : Finset ℕ,
      (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
      T.filter (· ≤ 4127) = ({5,11,19,31,37,43,47,61,73,127,191,383,751,1531,4127} : Finset ℕ) → False := by
  intro p prime high mod3 far T allowed balance window
  have normalized :
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [show 3*4 = 12 by decide, show (9 : ℕ)^4 = 3^8 by decide] using balance
  have profile := BalanceProfile.extract prime high mod3 (by omega : 12 ≤ p)
    far allowed normalized
  have steps := BalanceProfile.steps (bits := 88) (by decide : 2 ≤ 8) profile
  have gap := BalanceProfile.search_gap (bits := 88) profile
    (BalanceProfile.gap (by decide : 1 ≤ 8) profile)
  refine branchRoot2 T steps gap ?_
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · change (761503856964640947007358238720 : ℚ) / 475536849011250636052016693515 =
      ∏ r ∈ T.filter (· ≤ 4127), (1 + 1/(r : ℚ))
    rw [window]
    decide +kernel
  · intro q
    change q ∈ ([4127, 1531, 751, 191, 127, 73, 61] : List ℕ) ↔
      q ∈ (T.filter (· ≤ 4127)).filter (fun t ↦ ∀ r ∈ T.filter (· ≤ 4127), ¬ t ∣ r+1)
    have tops :
        ([4127, 1531, 751, 191, 127, 73, 61] : List ℕ).toFinset =
          (T.filter (· ≤ 4127)).filter (fun t ↦ ∀ r ∈ T.filter (· ≤ 4127), ¬ t ∣ r+1) := by
      rw [window]
      decide +kernel
    rw [← tops]
    exact List.mem_toFinset.symm
  · change 6 ≤ ∑ r ∈ T.filter (· ≤ 4127), (r+1).factorization 3
    have spent : (∑ r ∈ T.filter (· ≤ 4127), (r+1).factorization 3) = 6 := by
      rw [window]
      decide +kernel
    rw [spent]

end PublicH4H2H3R1H1Blocks

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro p prime high mod3 far T allowed balance W hW heq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hW
  rcases hW with rfl | rfl | rfl
  · exact PublicH4H2H3R1H1Blocks.excluded0 p prime high mod3 far T allowed balance heq
  · exact PublicH4H2H3R1H1Blocks.excluded1 p prime high mod3 far T allowed balance heq
  · exact PublicH4H2H3R1H1Blocks.excluded2 p prime high mod3 far T allowed balance heq
