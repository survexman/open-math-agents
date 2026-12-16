import OMAReductions.R_oeis_a235917_R1

-- The factorial test lets the kernel check primality without trial division up to each square root.
private def trialProduct : ℕ := 0x904d5c061b1d47d9283c3c8277b716f7b79960c245b165676e2b4241233dbde9a0e5bf81e03180ebcd6a28b531aa10767f613ba1a7c271d7efaf8d1f7c9aa7fa97691e47f494ea7b4b78580000000000000000000000000000000

private theorem trialProduct_eq : trialProduct = (129 : ℕ).factorial := by decide +kernel

private def fastPrime (n : ℕ) : Bool :=
  if n ≤ 129 then decide n.Prime else n.gcd trialProduct == 1

private theorem fastPrime_spec {n : ℕ} (hn : n < 130 ^ 2) :
    fastPrime n = true ↔ n.Prime := by
  by_cases hsmall : n ≤ 129
  · simp [fastPrime, hsmall]
  · rw [fastPrime, if_neg hsmall, beq_iff_eq, trialProduct_eq]
    change n.Coprime (129 : ℕ).factorial ↔ n.Prime
    constructor
    · intro hcop
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
      intro d hd hds hdiv
      have hroot : n.sqrt < 130 := Nat.sqrt_lt.mpr (by simpa [pow_two] using hn)
      have hg : d ∣ n.gcd (129 : ℕ).factorial :=
        Nat.dvd_gcd hdiv (Nat.dvd_factorial (by omega) (by omega))
      rw [show n.gcd (129 : ℕ).factorial = 1 from hcop] at hg
      have := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hg
      omega
    · intro hp
      exact hp.coprime_factorial_of_lt (by omega)

private theorem extendCount {lo hi base total : ℕ} (hle : lo ≤ hi)
    (hhi : hi < 130 ^ 2) (hbase : Nat.count Nat.Prime lo = base)
    (htotal : base + Nat.count (fun k => fastPrime (lo + k) = true) (hi - lo) = total) :
    Nat.count Nat.Prime hi = total := by
  have hcount : Nat.count (fun k => (lo + k).Prime) (hi - lo) =
      Nat.count (fun k => fastPrime (lo + k) = true) (hi - lo) := by
    apply le_antisymm
    · exact Nat.count_mono_left (fun k hk => (fastPrime_spec (by omega)).2)
    · exact Nat.count_mono_left (fun k hk => (fastPrime_spec (by omega)).1)
  calc
    Nat.count Nat.Prime hi = Nat.count Nat.Prime (lo + (hi - lo)) := by
      rw [Nat.add_sub_of_le hle]
    _ = total := by rw [Nat.count_add, hbase, hcount, htotal]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow2 : Nat.count Nat.Prime 2 = 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow3 : Nat.count Nat.Prime 3 = 1 :=
  extendCount (by decide) (by decide) countBelow2 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow5 : Nat.count Nat.Prime 5 = 2 :=
  extendCount (by decide) (by decide) countBelow3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow7 : Nat.count Nat.Prime 7 = 3 :=
  extendCount (by decide) (by decide) countBelow5 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow11 : Nat.count Nat.Prime 11 = 4 :=
  extendCount (by decide) (by decide) countBelow7 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow13 : Nat.count Nat.Prime 13 = 5 :=
  extendCount (by decide) (by decide) countBelow11 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow17 : Nat.count Nat.Prime 17 = 6 :=
  extendCount (by decide) (by decide) countBelow13 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow19 : Nat.count Nat.Prime 19 = 7 :=
  extendCount (by decide) (by decide) countBelow17 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow23 : Nat.count Nat.Prime 23 = 8 :=
  extendCount (by decide) (by decide) countBelow19 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow29 : Nat.count Nat.Prime 29 = 9 :=
  extendCount (by decide) (by decide) countBelow23 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow31 : Nat.count Nat.Prime 31 = 10 :=
  extendCount (by decide) (by decide) countBelow29 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow37 : Nat.count Nat.Prime 37 = 11 :=
  extendCount (by decide) (by decide) countBelow31 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow41 : Nat.count Nat.Prime 41 = 12 :=
  extendCount (by decide) (by decide) countBelow37 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow43 : Nat.count Nat.Prime 43 = 13 :=
  extendCount (by decide) (by decide) countBelow41 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow47 : Nat.count Nat.Prime 47 = 14 :=
  extendCount (by decide) (by decide) countBelow43 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow53 : Nat.count Nat.Prime 53 = 15 :=
  extendCount (by decide) (by decide) countBelow47 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow59 : Nat.count Nat.Prime 59 = 16 :=
  extendCount (by decide) (by decide) countBelow53 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow61 : Nat.count Nat.Prime 61 = 17 :=
  extendCount (by decide) (by decide) countBelow59 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow67 : Nat.count Nat.Prime 67 = 18 :=
  extendCount (by decide) (by decide) countBelow61 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow71 : Nat.count Nat.Prime 71 = 19 :=
  extendCount (by decide) (by decide) countBelow67 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow73 : Nat.count Nat.Prime 73 = 20 :=
  extendCount (by decide) (by decide) countBelow71 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow79 : Nat.count Nat.Prime 79 = 21 :=
  extendCount (by decide) (by decide) countBelow73 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow83 : Nat.count Nat.Prime 83 = 22 :=
  extendCount (by decide) (by decide) countBelow79 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow89 : Nat.count Nat.Prime 89 = 23 :=
  extendCount (by decide) (by decide) countBelow83 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow97 : Nat.count Nat.Prime 97 = 24 :=
  extendCount (by decide) (by decide) countBelow89 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow101 : Nat.count Nat.Prime 101 = 25 :=
  extendCount (by decide) (by decide) countBelow97 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow103 : Nat.count Nat.Prime 103 = 26 :=
  extendCount (by decide) (by decide) countBelow101 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow107 : Nat.count Nat.Prime 107 = 27 :=
  extendCount (by decide) (by decide) countBelow103 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow113 : Nat.count Nat.Prime 113 = 29 :=
  extendCount (by decide) (by decide) countBelow107 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow127 : Nat.count Nat.Prime 127 = 30 :=
  extendCount (by decide) (by decide) countBelow113 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow131 : Nat.count Nat.Prime 131 = 31 :=
  extendCount (by decide) (by decide) countBelow127 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow137 : Nat.count Nat.Prime 137 = 32 :=
  extendCount (by decide) (by decide) countBelow131 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow139 : Nat.count Nat.Prime 139 = 33 :=
  extendCount (by decide) (by decide) countBelow137 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow149 : Nat.count Nat.Prime 149 = 34 :=
  extendCount (by decide) (by decide) countBelow139 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow151 : Nat.count Nat.Prime 151 = 35 :=
  extendCount (by decide) (by decide) countBelow149 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow163 : Nat.count Nat.Prime 163 = 37 :=
  extendCount (by decide) (by decide) countBelow151 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow167 : Nat.count Nat.Prime 167 = 38 :=
  extendCount (by decide) (by decide) countBelow163 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow173 : Nat.count Nat.Prime 173 = 39 :=
  extendCount (by decide) (by decide) countBelow167 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow179 : Nat.count Nat.Prime 179 = 40 :=
  extendCount (by decide) (by decide) countBelow173 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow181 : Nat.count Nat.Prime 181 = 41 :=
  extendCount (by decide) (by decide) countBelow179 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow191 : Nat.count Nat.Prime 191 = 42 :=
  extendCount (by decide) (by decide) countBelow181 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow193 : Nat.count Nat.Prime 193 = 43 :=
  extendCount (by decide) (by decide) countBelow191 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow251 : Nat.count Nat.Prime 251 = 53 :=
  extendCount (by decide) (by decide) countBelow193 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow269 : Nat.count Nat.Prime 269 = 56 :=
  extendCount (by decide) (by decide) countBelow251 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow331 : Nat.count Nat.Prime 331 = 66 :=
  extendCount (by decide) (by decide) countBelow269 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow349 : Nat.count Nat.Prime 349 = 69 :=
  extendCount (by decide) (by decide) countBelow331 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow401 : Nat.count Nat.Prime 401 = 78 :=
  extendCount (by decide) (by decide) countBelow349 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow461 : Nat.count Nat.Prime 461 = 88 :=
  extendCount (by decide) (by decide) countBelow401 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow479 : Nat.count Nat.Prime 479 = 91 :=
  extendCount (by decide) (by decide) countBelow461 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow653 : Nat.count Nat.Prime 653 = 118 :=
  extendCount (by decide) (by decide) countBelow479 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow739 : Nat.count Nat.Prime 739 = 130 :=
  extendCount (by decide) (by decide) countBelow653 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow797 : Nat.count Nat.Prime 797 = 138 :=
  extendCount (by decide) (by decide) countBelow739 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow1063 : Nat.count Nat.Prime 1063 = 178 :=
  extendCount (by decide) (by decide) countBelow797 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow1297 : Nat.count Nat.Prime 1297 = 210 :=
  extendCount (by decide) (by decide) countBelow1063 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow1471 : Nat.count Nat.Prime 1471 = 232 :=
  extendCount (by decide) (by decide) countBelow1297 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow1499 : Nat.count Nat.Prime 1499 = 238 :=
  extendCount (by decide) (by decide) countBelow1471 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow1823 : Nat.count Nat.Prime 1823 = 280 :=
  extendCount (by decide) (by decide) countBelow1499 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow1847 : Nat.count Nat.Prime 1847 = 282 :=
  extendCount (by decide) (by decide) countBelow1823 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow2909 : Nat.count Nat.Prime 2909 = 420 :=
  extendCount (by decide) (by decide) countBelow1847 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow3517 : Nat.count Nat.Prime 3517 = 490 :=
  extendCount (by decide) (by decide) countBelow2909 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow4933 : Nat.count Nat.Prime 4933 = 658 :=
  extendCount (by decide) (by decide) countBelow3517 (by decide +kernel)

private theorem indexedPrime (j v : ℕ) (hv : fastPrime v = true ∧ v < 130 ^ 2)
    (hc : Nat.count Nat.Prime v = j) : Nat.nth Nat.Prime j = v := by
  rw [← hc]
  exact Nat.nth_count ((fastPrime_spec hv.2).mp hv.1)

private def kList : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 54, 57, 70, 92, 119]

private def tbl (k : ℕ) : ℕ :=
  match k with
  | 1 => 2
  | 2 => 3
  | 3 => 5
  | 4 => 7
  | 5 => 11
  | 6 => 13
  | 7 => 17
  | 8 => 19
  | 9 => 23
  | 10 => 29
  | 11 => 31
  | 12 => 37
  | 13 => 41
  | 14 => 43
  | 15 => 47
  | 16 => 53
  | 17 => 59
  | 18 => 61
  | 19 => 67
  | 20 => 71
  | 21 => 73
  | 22 => 79
  | 23 => 83
  | 24 => 89
  | 25 => 97
  | 26 => 101
  | 27 => 103
  | 28 => 107
  | 30 => 113
  | 31 => 127
  | 32 => 131
  | 33 => 137
  | 34 => 139
  | 35 => 149
  | 36 => 151
  | 38 => 163
  | 39 => 167
  | 40 => 173
  | 41 => 179
  | 42 => 181
  | 43 => 191
  | 44 => 193
  | 54 => 251
  | 57 => 269
  | 70 => 349
  | 92 => 479
  | 119 => 653
  | _ => 0

private theorem tbl_spec {k : ℕ} (h : k ∈ kList) : Nat.nth Nat.Prime (k - 1) = tbl k := by
  simp only [kList, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact indexedPrime 0 2 (by decide +kernel) countBelow2
  · exact indexedPrime 1 3 (by decide +kernel) countBelow3
  · exact indexedPrime 2 5 (by decide +kernel) countBelow5
  · exact indexedPrime 3 7 (by decide +kernel) countBelow7
  · exact indexedPrime 4 11 (by decide +kernel) countBelow11
  · exact indexedPrime 5 13 (by decide +kernel) countBelow13
  · exact indexedPrime 6 17 (by decide +kernel) countBelow17
  · exact indexedPrime 7 19 (by decide +kernel) countBelow19
  · exact indexedPrime 8 23 (by decide +kernel) countBelow23
  · exact indexedPrime 9 29 (by decide +kernel) countBelow29
  · exact indexedPrime 10 31 (by decide +kernel) countBelow31
  · exact indexedPrime 11 37 (by decide +kernel) countBelow37
  · exact indexedPrime 12 41 (by decide +kernel) countBelow41
  · exact indexedPrime 13 43 (by decide +kernel) countBelow43
  · exact indexedPrime 14 47 (by decide +kernel) countBelow47
  · exact indexedPrime 15 53 (by decide +kernel) countBelow53
  · exact indexedPrime 16 59 (by decide +kernel) countBelow59
  · exact indexedPrime 17 61 (by decide +kernel) countBelow61
  · exact indexedPrime 18 67 (by decide +kernel) countBelow67
  · exact indexedPrime 19 71 (by decide +kernel) countBelow71
  · exact indexedPrime 20 73 (by decide +kernel) countBelow73
  · exact indexedPrime 21 79 (by decide +kernel) countBelow79
  · exact indexedPrime 22 83 (by decide +kernel) countBelow83
  · exact indexedPrime 23 89 (by decide +kernel) countBelow89
  · exact indexedPrime 24 97 (by decide +kernel) countBelow97
  · exact indexedPrime 25 101 (by decide +kernel) countBelow101
  · exact indexedPrime 26 103 (by decide +kernel) countBelow103
  · exact indexedPrime 27 107 (by decide +kernel) countBelow107
  · exact indexedPrime 29 113 (by decide +kernel) countBelow113
  · exact indexedPrime 30 127 (by decide +kernel) countBelow127
  · exact indexedPrime 31 131 (by decide +kernel) countBelow131
  · exact indexedPrime 32 137 (by decide +kernel) countBelow137
  · exact indexedPrime 33 139 (by decide +kernel) countBelow139
  · exact indexedPrime 34 149 (by decide +kernel) countBelow149
  · exact indexedPrime 35 151 (by decide +kernel) countBelow151
  · exact indexedPrime 37 163 (by decide +kernel) countBelow163
  · exact indexedPrime 38 167 (by decide +kernel) countBelow167
  · exact indexedPrime 39 173 (by decide +kernel) countBelow173
  · exact indexedPrime 40 179 (by decide +kernel) countBelow179
  · exact indexedPrime 41 181 (by decide +kernel) countBelow181
  · exact indexedPrime 42 191 (by decide +kernel) countBelow191
  · exact indexedPrime 43 193 (by decide +kernel) countBelow193
  · exact indexedPrime 53 251 (by decide +kernel) countBelow251
  · exact indexedPrime 56 269 (by decide +kernel) countBelow269
  · exact indexedPrime 69 349 (by decide +kernel) countBelow349
  · exact indexedPrime 91 479 (by decide +kernel) countBelow479
  · exact indexedPrime 118 653 (by decide +kernel) countBelow653

private def goods : List ℕ := [7, 11, 13, 19, 43, 67, 79, 89, 131, 139, 179, 211, 233, 239, 281, 283, 421, 491, 659]

private abbrev Good (p : ℕ) : Prop :=
  p.Prime ∧ (p ^ 2 - 1 - Nat.nth Nat.Prime (p - 1)).Prime ∧
    ((p ^ 2 - 1) / 2 - Nat.nth Nat.Prime (p - 1)).Prime

private theorem good7 : Good 7 := by
  unfold Good
  rw [show (7 : ℕ) - 1 = 6 from rfl, indexedPrime 6 17 (by decide +kernel) countBelow17]
  norm_num

private theorem good11 : Good 11 := by
  unfold Good
  rw [show (11 : ℕ) - 1 = 10 from rfl, indexedPrime 10 31 (by decide +kernel) countBelow31]
  norm_num

private theorem good13 : Good 13 := by
  unfold Good
  rw [show (13 : ℕ) - 1 = 12 from rfl, indexedPrime 12 41 (by decide +kernel) countBelow41]
  norm_num

private theorem good19 : Good 19 := by
  unfold Good
  rw [show (19 : ℕ) - 1 = 18 from rfl, indexedPrime 18 67 (by decide +kernel) countBelow67]
  norm_num

private theorem good43 : Good 43 := by
  unfold Good
  rw [show (43 : ℕ) - 1 = 42 from rfl, indexedPrime 42 191 (by decide +kernel) countBelow191]
  norm_num

private theorem good67 : Good 67 := by
  unfold Good
  rw [show (67 : ℕ) - 1 = 66 from rfl, indexedPrime 66 331 (by decide +kernel) countBelow331]
  norm_num

private theorem good79 : Good 79 := by
  unfold Good
  rw [show (79 : ℕ) - 1 = 78 from rfl, indexedPrime 78 401 (by decide +kernel) countBelow401]
  norm_num

private theorem good89 : Good 89 := by
  unfold Good
  rw [show (89 : ℕ) - 1 = 88 from rfl, indexedPrime 88 461 (by decide +kernel) countBelow461]
  norm_num

private theorem good131 : Good 131 := by
  unfold Good
  rw [show (131 : ℕ) - 1 = 130 from rfl, indexedPrime 130 739 (by decide +kernel) countBelow739]
  norm_num

private theorem good139 : Good 139 := by
  unfold Good
  rw [show (139 : ℕ) - 1 = 138 from rfl, indexedPrime 138 797 (by decide +kernel) countBelow797]
  norm_num

private theorem good179 : Good 179 := by
  unfold Good
  rw [show (179 : ℕ) - 1 = 178 from rfl, indexedPrime 178 1063 (by decide +kernel) countBelow1063]
  norm_num

private theorem good211 : Good 211 := by
  unfold Good
  rw [show (211 : ℕ) - 1 = 210 from rfl, indexedPrime 210 1297 (by decide +kernel) countBelow1297]
  norm_num

private theorem good233 : Good 233 := by
  unfold Good
  rw [show (233 : ℕ) - 1 = 232 from rfl, indexedPrime 232 1471 (by decide +kernel) countBelow1471]
  norm_num

private theorem good239 : Good 239 := by
  unfold Good
  rw [show (239 : ℕ) - 1 = 238 from rfl, indexedPrime 238 1499 (by decide +kernel) countBelow1499]
  norm_num

private theorem good281 : Good 281 := by
  unfold Good
  rw [show (281 : ℕ) - 1 = 280 from rfl, indexedPrime 280 1823 (by decide +kernel) countBelow1823]
  norm_num

private theorem good283 : Good 283 := by
  unfold Good
  rw [show (283 : ℕ) - 1 = 282 from rfl, indexedPrime 282 1847 (by decide +kernel) countBelow1847]
  norm_num

private theorem good421 : Good 421 := by
  unfold Good
  rw [show (421 : ℕ) - 1 = 420 from rfl, indexedPrime 420 2909 (by decide +kernel) countBelow2909]
  norm_num

private theorem good491 : Good 491 := by
  unfold Good
  rw [show (491 : ℕ) - 1 = 490 from rfl, indexedPrime 490 3517 (by decide +kernel) countBelow3517]
  norm_num

private theorem good659 : Good 659 := by
  unfold Good
  rw [show (659 : ℕ) - 1 = 658 from rfl, indexedPrime 658 4933 (by decide +kernel) countBelow4933]
  norm_num

private theorem goodOfMem {p : ℕ} (h : p ∈ goods) : Good p := by
  simp only [goods, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact good7
  · exact good11
  · exact good13
  · exact good19
  · exact good43
  · exact good67
  · exact good79
  · exact good89
  · exact good131
  · exact good139
  · exact good179
  · exact good211
  · exact good233
  · exact good239
  · exact good281
  · exact good283
  · exact good421
  · exact good491
  · exact good659

private def fastTotient (n : ℕ) : ℕ :=
  (n / ∏ r ∈ n.primeFactors, r) * ∏ r ∈ n.primeFactors, (r - 1)

private theorem fastTotient_eq (n : ℕ) : fastTotient n = n.totient :=
  (Nat.totient_eq_div_primeFactors_mul n).symm

-- Entry i gives a witness k for n = 15 + i.
private def witnesses : Array ℕ := #[
  3, 3, 2, 2, 2, 1, 13, 2, 1, 1, 4, 2, 2, 1, 3, 4, 3, 2, 12, 2,
  2, 2, 3, 12, 1, 4, 33, 2, 3, 18, 3, 2, 1, 6, 4, 2, 3, 2, 2, 12,
  1, 4, 17, 17, 23, 4, 3, 2, 3, 9, 5, 2, 6, 2, 16, 2, 19, 17, 8, 4,
  18, 4, 4, 17, 14, 20, 11, 2, 6, 1, 21, 57, 14, 4, 11, 5, 9, 17, 28, 4,
  4, 20, 9, 2, 4, 15, 11, 11, 15, 2, 6, 11, 16, 7, 9, 13, 10, 8, 7, 27,
  4, 17, 17, 5, 9, 8, 4, 2, 21, 9, 2, 14, 8, 6, 32, 6, 14, 1, 5, 12,
  10, 12, 92, 8, 4, 28, 5, 5, 15, 14, 119, 11, 4, 8, 14, 4, 8, 3, 10, 9,
  14, 4, 11, 14, 4, 6, 8, 5, 8, 8, 5, 2, 1, 16, 41, 9, 12, 25, 16, 5,
  2, 8, 6, 2, 4, 26, 22, 14, 8, 12, 10, 4, 4, 8, 4, 31, 8, 6, 9, 4,
  6, 14, 5, 12, 34, 39, 11, 2, 8, 6, 11, 3, 6, 12, 5, 9, 15, 10, 6, 54,
  17, 8, 23, 3, 11, 4, 8, 2, 4, 6, 44, 4, 11, 21, 4, 13, 5, 4, 8, 22,
  4, 7, 5, 4, 8, 32, 9, 5, 27, 16, 5, 5, 11, 2, 8, 15, 13, 4, 4, 10,
  15, 4, 2, 2, 2, 10, 23, 5, 1, 3, 40, 2, 20, 8, 39, 11, 11, 3, 13, 2,
  19, 15, 4, 42, 5, 7, 11, 24, 23, 14, 9, 11, 40, 8, 4, 4, 2, 5, 13, 8,
  5, 4, 22, 21, 7, 4, 3, 2, 4, 3, 14, 12, 6, 4, 15, 5, 7, 4, 8, 4,
  19, 8, 11, 8, 4, 8, 5, 2, 11, 28, 13, 33, 28, 6, 23, 5, 9, 2, 8, 18,
  23, 4, 34, 11, 4, 22, 32, 2, 5, 8, 17, 36, 3, 2, 13, 15, 10, 3, 5, 4,
  2, 18, 9, 8, 14, 9, 12, 11, 28, 23, 11, 17, 30, 4, 17, 4, 7, 22, 10, 4,
  13, 4, 7, 27, 35, 8, 17, 5, 19, 3, 70, 2, 6, 15, 16, 3, 14, 20, 2, 22,
  3, 7, 16, 8, 19, 4, 11, 14, 6, 8, 43, 5, 13, 6, 3, 2, 9, 40, 2, 9,
  11, 3, 17, 11, 10, 1, 15, 10, 9, 12, 12, 22, 17, 8, 26, 9, 10, 27, 3, 5,
  21, 4, 8, 11, 7, 7, 20, 4, 6, 3, 7, 17, 2, 4, 17, 13, 7, 19, 26, 4,
  17, 5, 16, 8, 30, 3, 17, 5, 2, 1, 7, 4, 38, 32, 28, 5, 18, 4, 8, 14,
  6, 23, 16, 19, 5, 9, 9, 2, 10, 22, 15, 9, 4, 7, 34, 8, 16, 17, 3, 10,
  30, 7, 39, 13, 17, 5,
]

private def witness (n : ℕ) : ℕ := witnesses[n - 15]?.getD 0

private abbrev ValidWitness (n k : ℕ) : Prop :=
  0 < k ∧ k < n - 2 ∧ k ∈ kList ∧ tbl k + fastTotient (n - k) / 2 ∈ goods

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checkedBlock (b : ℕ) (hb : b < 8) :
    ∀ i : Fin 64, 64 * b + (i : ℕ) < 486 →
      ValidWitness (15 + (64 * b + (i : ℕ))) (witness (15 + (64 * b + (i : ℕ)))) := by
  interval_cases b <;> decide +kernel

private theorem witness_valid (n : ℕ) (hn : 15 ≤ n) (hN : n ≤ 500) :
    ValidWitness n (witness n) := by
  have hidx : 64 * ((n - 15) / 64) + (n - 15) % 64 = n - 15 := by omega
  have h := checkedBlock ((n - 15) / 64) (by omega)
    ⟨(n - 15) % 64, by omega⟩ (by change 64 * ((n - 15) / 64) + (n - 15) % 64 < 486; omega)
  simpa only [hidx, show 15 + (n - 15) = n by omega] using h

theorem OMA.solution : OMA.R_oeis_a235917_R1.H1 := by
  intro n hn hN
  obtain ⟨hk, hkn, hmem, hgood⟩ := witness_valid n (by omega) hN
  rw [fastTotient_eq] at hgood
  refine ⟨witness n, _, hk, hkn, rfl, ?_⟩
  rw [tbl_spec hmem]
  exact goodOfMem hgood
