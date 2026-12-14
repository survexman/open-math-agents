import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H2.R1
-- Credit: @survexman

namespace PublicH4H4H2R1H1Blocks

open scoped BigOperators

open private TernarySound.Refuted from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem w0b0 :
    TernarySound.Refuted 12 8 88 (3474361347401174320721071964160, 2169112977910919771435012146135, [25111, 1531, 563, 191, 127, 61], 25111, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem w0b1 :
    TernarySound.Refuted 12 8 88 (138354625175261799964999680, 86380987531795618312094785, [1531, 563, 191, 127, 73, 61, 43], 1531, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(3474361347401174320721071964160, 2169112977910919771435012146135, [25111, 1531, 563, 191, 127, 61], 25111, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact w0b0
  · decide +kernel

theorem excluded0 :
    ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p →
      ∀ T : Finset ℕ,
      (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
      T.filter (· ≤ 1531) = ({5,11,19,31,37,43,47,61,73,127,191,383,563,1531} : Finset ℕ) → False := by
  intro p prime high mod3 far T allowed balance window
  have normalized :
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [show 3*4 = 12 by decide, show (9 : ℕ)^4 = 3^8 by decide] using balance
  have profile := BalanceProfile.extract prime high mod3 (by omega : 12 ≤ p)
    far allowed normalized
  have steps := BalanceProfile.steps (bits := 88) (by decide : 2 ≤ 8) profile
  have gap := BalanceProfile.search_gap (bits := 88) profile
    (BalanceProfile.gap (by decide : 1 ≤ 8) profile)
  refine w0b1 T steps gap ?_
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · change (138354625175261799964999680 : ℚ) / 86380987531795618312094785 =
      ∏ r ∈ T.filter (· ≤ 1531), (1 + 1/(r : ℚ))
    rw [window]
    decide +kernel
  · intro q
    change q ∈ ([1531, 563, 191, 127, 73, 61, 43] : List ℕ) ↔
      q ∈ (T.filter (· ≤ 1531)).filter (fun t ↦ ∀ r ∈ T.filter (· ≤ 1531), ¬ t ∣ r+1)
    have tops :
        ([1531, 563, 191, 127, 73, 61, 43] : List ℕ).toFinset =
          (T.filter (· ≤ 1531)).filter (fun t ↦ ∀ r ∈ T.filter (· ≤ 1531), ¬ t ∣ r+1) := by
      rw [window]
      decide +kernel
    rw [← tops]
    exact List.mem_toFinset.symm
  · change 6 ≤ ∑ r ∈ T.filter (· ≤ 1531), (r+1).factorization 3
    have spent : (∑ r ∈ T.filter (· ≤ 1531), (r+1).factorization 3) = 6 := by
      rw [window]
      decide +kernel
    rw [spent]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem w1b0 :
    TernarySound.Refuted 12 8 88 (13490625768238271073732712976746962893241417486827520, 8422340965836794636755505940676909898461075866505435, [15607, 9343, 8191, 6121, 1123, 761, 43], 15607, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem w1b1 :
    TernarySound.Refuted 12 8 88 (17674683289252238279605722630708082163855033483919360, 11034772103479418082898870621837317143001394592945845, [15607, 12241, 8191, 1123, 761, 73, 43], 15607, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem w1b2 :
    TernarySound.Refuted 12 8 88 (1132411794544607783162847426365202598914340945920, 707039924615840205221943398592767164926084102835, [12241, 8191, 1951, 1123, 761, 73, 43], 12241, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(17674683289252238279605722630708082163855033483919360, 11034772103479418082898870621837317143001394592945845, [15607, 12241, 8191, 1123, 761, 73, 43], 15607, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact w1b1
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem w1b3 :
    TernarySound.Refuted 12 8 88 (11291771086321358216028510351757966049280, 7051639698551947321241262642507183364285, [6121, 1951, 1123, 761, 73, 43], 6121, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(13490625768238271073732712976746962893241417486827520, 8422340965836794636755505940676909898461075866505435, [15607, 9343, 8191, 6121, 1123, 761, 43], 15607, 6),
        (1132411794544607783162847426365202598914340945920, 707039924615840205221943398592767164926084102835, [12241, 8191, 1951, 1123, 761, 73, 43], 12241, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact w1b0
    · exact w1b2
  · decide +kernel

theorem excluded1 :
    ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p →
      ∀ T : Finset ℕ,
      (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
      T.filter (· ≤ 6121) = ({5,11,19,31,37,43,47,61,73,127,281,383,761,1123,1531,1951,3061,6121} : Finset ℕ) → False := by
  intro p prime high mod3 far T allowed balance window
  have normalized :
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [show 3*4 = 12 by decide, show (9 : ℕ)^4 = 3^8 by decide] using balance
  have profile := BalanceProfile.extract prime high mod3 (by omega : 12 ≤ p)
    far allowed normalized
  have steps := BalanceProfile.steps (bits := 88) (by decide : 2 ≤ 8) profile
  have gap := BalanceProfile.search_gap (bits := 88) profile
    (BalanceProfile.gap (by decide : 1 ≤ 8) profile)
  refine w1b3 T steps gap ?_
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · change (11291771086321358216028510351757966049280 : ℚ) / 7051639698551947321241262642507183364285 =
      ∏ r ∈ T.filter (· ≤ 6121), (1 + 1/(r : ℚ))
    rw [window]
    decide +kernel
  · intro q
    change q ∈ ([6121, 1951, 1123, 761, 73, 43] : List ℕ) ↔
      q ∈ (T.filter (· ≤ 6121)).filter (fun t ↦ ∀ r ∈ T.filter (· ≤ 6121), ¬ t ∣ r+1)
    have tops :
        ([6121, 1951, 1123, 761, 73, 43] : List ℕ).toFinset =
          (T.filter (· ≤ 6121)).filter (fun t ↦ ∀ r ∈ T.filter (· ≤ 6121), ¬ t ∣ r+1) := by
      rw [window]
      decide +kernel
    rw [← tops]
    exact List.mem_toFinset.symm
  · change 6 ≤ ∑ r ∈ T.filter (· ≤ 6121), (r+1).factorization 3
    have spent : (∑ r ∈ T.filter (· ≤ 6121), (r+1).factorization 3) = 6 := by
      rw [window]
      decide +kernel
    rw [spent]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem w2b0 :
    TernarySound.Refuted 12 8 88 (5243296871609658283085457462732575092983649407294849644528857264441031393280, 3273386563108936736266143815157484480192134002764294225835535459395836368415, [144103, 131071, 15493, 12241, 9343, 8221, 8191], 144103, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem w2b1 :
    TernarySound.Refuted 12 8 88 (15410201842577598685563386156215586206240754126196747314135040, 9621252473497697295021959316804648955017711960349650005864035, [15493, 12241, 9343, 9007, 8221, 8191], 15493, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(5243296871609658283085457462732575092983649407294849644528857264441031393280, 3273386563108936736266143815157484480192134002764294225835535459395836368415, [144103, 131071, 15493, 12241, 9343, 8221, 8191], 144103, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact w2b0
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem w2b2 :
    TernarySound.Refuted 12 8 88 (3767373397077176668902309375156292425859656942863791469787269890373981306880, 2351969104925385016791590237269345414379771188110305868042327823810633987495, [131071, 97927, 18013, 16381, 9343, 8221, 127, 61], 131071, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem w2b3 :
    TernarySound.Refuted 12 8 88 (3095017863055132104365248305930679764006327221390101435506925174602345145723189137397714855796523498256088432640, 1932204587851542933517290875855791677422694195667692878150663544625682891233938919822240072099861487546650181365, [6267367, 2104567, 524287, 144103, 131071, 16381, 9343, 127, 61], 6267367, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem w2b4 :
    TernarySound.Refuted 12 8 88 (234646997491214390922002544349861974305493623487835285178976103311280198257627670456569701974671360, 146489071439781793405556605324306209702583637623152479113722431827197977072251563320316524145979285, [783421, 524287, 263071, 144103, 131071, 16381, 9343, 127, 61], 783421, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(3095017863055132104365248305930679764006327221390101435506925174602345145723189137397714855796523498256088432640, 1932204587851542933517290875855791677422694195667692878150663544625682891233938919822240072099861487546650181365, [6267367, 2104567, 524287, 144103, 131071, 16381, 9343, 127, 61], 6267367, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact w2b3
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem w2b5 :
    TernarySound.Refuted 12 8 88 (994591573678688439754962318072517503952546413204901724160, 621006420544613521914539425340776412251837085157790615495, [12241, 9343, 9007, 8221, 8191, 127, 61], 12241, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(15410201842577598685563386156215586206240754126196747314135040, 9621252473497697295021959316804648955017711960349650005864035, [15493, 12241, 9343, 9007, 8221, 8191], 15493, 6),
        (3767373397077176668902309375156292425859656942863791469787269890373981306880, 2351969104925385016791590237269345414379771188110305868042327823810633987495, [131071, 97927, 18013, 16381, 9343, 8221, 127, 61], 131071, 6),
        (234646997491214390922002544349861974305493623487835285178976103311280198257627670456569701974671360, 146489071439781793405556605324306209702583637623152479113722431827197977072251563320316524145979285, [783421, 524287, 263071, 144103, 131071, 16381, 9343, 127, 61], 783421, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact w2b1
    · exact w2b2
    · exact w2b4
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem w2b6 :
    TernarySound.Refuted 12 8 88 (81244206312586868138781434248694453843534260186644480, 50731673927343642015729060153645650866092401368988695, [9343, 9007, 8221, 8191, 6121, 127, 61], 9343, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(994591573678688439754962318072517503952546413204901724160, 621006420544613521914539425340776412251837085157790615495, [12241, 9343, 9007, 8221, 8191, 127, 61], 12241, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact w2b5
  · decide +kernel

theorem excluded2 :
    ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p →
      ∀ T : Finset ℕ,
      (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
      T.filter (· ≤ 9343) = ({5,11,19,31,37,43,47,61,73,127,257,383,563,1531,3061,4111,6121,8191,8221,9007,9343} : Finset ℕ) → False := by
  intro p prime high mod3 far T allowed balance window
  have normalized :
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [show 3*4 = 12 by decide, show (9 : ℕ)^4 = 3^8 by decide] using balance
  have profile := BalanceProfile.extract prime high mod3 (by omega : 12 ≤ p)
    far allowed normalized
  have steps := BalanceProfile.steps (bits := 88) (by decide : 2 ≤ 8) profile
  have gap := BalanceProfile.search_gap (bits := 88) profile
    (BalanceProfile.gap (by decide : 1 ≤ 8) profile)
  refine w2b6 T steps gap ?_
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · change (81244206312586868138781434248694453843534260186644480 : ℚ) / 50731673927343642015729060153645650866092401368988695 =
      ∏ r ∈ T.filter (· ≤ 9343), (1 + 1/(r : ℚ))
    rw [window]
    decide +kernel
  · intro q
    change q ∈ ([9343, 9007, 8221, 8191, 6121, 127, 61] : List ℕ) ↔
      q ∈ (T.filter (· ≤ 9343)).filter (fun t ↦ ∀ r ∈ T.filter (· ≤ 9343), ¬ t ∣ r+1)
    have tops :
        ([9343, 9007, 8221, 8191, 6121, 127, 61] : List ℕ).toFinset =
          (T.filter (· ≤ 9343)).filter (fun t ↦ ∀ r ∈ T.filter (· ≤ 9343), ¬ t ∣ r+1) := by
      rw [window]
      decide +kernel
    rw [← tops]
    exact List.mem_toFinset.symm
  · change 6 ≤ ∑ r ∈ T.filter (· ≤ 9343), (r+1).factorization 3
    have spent : (∑ r ∈ T.filter (· ≤ 9343), (r+1).factorization 3) = 6 := by
      rw [window]
      decide +kernel
    rw [spent]

end PublicH4H4H2R1H1Blocks

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro p prime high mod3 far T allowed balance W hW heq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hW
  rcases hW with rfl | rfl | rfl
  · exact PublicH4H4H2R1H1Blocks.excluded0 p prime high mod3 far T allowed balance heq
  · exact PublicH4H4H2R1H1Blocks.excluded1 p prime high mod3 far T allowed balance heq
  · exact PublicH4H4H2R1H1Blocks.excluded2 p prime high mod3 far T allowed balance heq
