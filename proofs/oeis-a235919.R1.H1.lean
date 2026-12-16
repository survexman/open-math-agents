import OMAReductions.R_oeis_a235919_R1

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
private theorem countBelow109 : Nat.count Nat.Prime 109 = 28 :=
  extendCount (by decide) (by decide) countBelow107 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow113 : Nat.count Nat.Prime 113 = 29 :=
  extendCount (by decide) (by decide) countBelow109 (by decide +kernel)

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
private theorem countBelow139 : Nat.count Nat.Prime 139 = 33 :=
  extendCount (by decide) (by decide) countBelow131 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow151 : Nat.count Nat.Prime 151 = 35 :=
  extendCount (by decide) (by decide) countBelow139 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow157 : Nat.count Nat.Prime 157 = 36 :=
  extendCount (by decide) (by decide) countBelow151 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow163 : Nat.count Nat.Prime 163 = 37 :=
  extendCount (by decide) (by decide) countBelow157 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow179 : Nat.count Nat.Prime 179 = 40 :=
  extendCount (by decide) (by decide) countBelow163 (by decide +kernel)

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
private theorem countBelow199 : Nat.count Nat.Prime 199 = 45 :=
  extendCount (by decide) (by decide) countBelow193 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow211 : Nat.count Nat.Prime 211 = 46 :=
  extendCount (by decide) (by decide) countBelow199 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow223 : Nat.count Nat.Prime 223 = 47 :=
  extendCount (by decide) (by decide) countBelow211 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow283 : Nat.count Nat.Prime 283 = 60 :=
  extendCount (by decide) (by decide) countBelow223 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow293 : Nat.count Nat.Prime 293 = 61 :=
  extendCount (by decide) (by decide) countBelow283 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow353 : Nat.count Nat.Prime 353 = 70 :=
  extendCount (by decide) (by decide) countBelow293 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow373 : Nat.count Nat.Prime 373 = 73 :=
  extendCount (by decide) (by decide) countBelow353 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow431 : Nat.count Nat.Prime 431 = 82 :=
  extendCount (by decide) (by decide) countBelow373 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow521 : Nat.count Nat.Prime 521 = 97 :=
  extendCount (by decide) (by decide) countBelow431 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow557 : Nat.count Nat.Prime 557 = 101 :=
  extendCount (by decide) (by decide) countBelow521 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow563 : Nat.count Nat.Prime 563 = 102 :=
  extendCount (by decide) (by decide) countBelow557 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow599 : Nat.count Nat.Prime 599 = 108 :=
  extendCount (by decide) (by decide) countBelow563 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow641 : Nat.count Nat.Prime 641 = 115 :=
  extendCount (by decide) (by decide) countBelow599 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow1031 : Nat.count Nat.Prime 1031 = 172 :=
  extendCount (by decide) (by decide) countBelow641 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow1087 : Nat.count Nat.Prime 1087 = 180 :=
  extendCount (by decide) (by decide) countBelow1031 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow1297 : Nat.count Nat.Prime 1297 = 210 :=
  extendCount (by decide) (by decide) countBelow1087 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow1741 : Nat.count Nat.Prime 1741 = 270 :=
  extendCount (by decide) (by decide) countBelow1297 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow2351 : Nat.count Nat.Prime 2351 = 348 :=
  extendCount (by decide) (by decide) countBelow1741 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow2381 : Nat.count Nat.Prime 2381 = 352 :=
  extendCount (by decide) (by decide) countBelow2351 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow3911 : Nat.count Nat.Prime 3911 = 540 :=
  extendCount (by decide) (by decide) countBelow2381 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow4943 : Nat.count Nat.Prime 4943 = 660 :=
  extendCount (by decide) (by decide) countBelow3911 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countBelow5021 : Nat.count Nat.Prime 5021 = 672 :=
  extendCount (by decide) (by decide) countBelow4943 (by decide +kernel)

private theorem indexedPrime (j v : ℕ) (hv : fastPrime v = true ∧ v < 130 ^ 2)
    (hc : Nat.count Nat.Prime v = j) : Nat.nth Nat.Prime j = v := by
  rw [← hc]
  exact Nat.nth_count ((fastPrime_spec hv.2).mp hv.1)

private def kList : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 36, 37, 38, 41, 42, 43, 44, 46, 47, 48, 62, 74, 98, 102, 116]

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
  | 29 => 109
  | 30 => 113
  | 31 => 127
  | 32 => 131
  | 34 => 139
  | 36 => 151
  | 37 => 157
  | 38 => 163
  | 41 => 179
  | 42 => 181
  | 43 => 191
  | 44 => 193
  | 46 => 199
  | 47 => 211
  | 48 => 223
  | 62 => 293
  | 74 => 373
  | 98 => 521
  | 102 => 557
  | 116 => 641
  | _ => 0

private theorem tbl_spec {k : ℕ} (h : k ∈ kList) : Nat.nth Nat.Prime (k - 1) = tbl k := by
  simp only [kList, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact indexedPrime 28 109 (by decide +kernel) countBelow109
  · exact indexedPrime 29 113 (by decide +kernel) countBelow113
  · exact indexedPrime 30 127 (by decide +kernel) countBelow127
  · exact indexedPrime 31 131 (by decide +kernel) countBelow131
  · exact indexedPrime 33 139 (by decide +kernel) countBelow139
  · exact indexedPrime 35 151 (by decide +kernel) countBelow151
  · exact indexedPrime 36 157 (by decide +kernel) countBelow157
  · exact indexedPrime 37 163 (by decide +kernel) countBelow163
  · exact indexedPrime 40 179 (by decide +kernel) countBelow179
  · exact indexedPrime 41 181 (by decide +kernel) countBelow181
  · exact indexedPrime 42 191 (by decide +kernel) countBelow191
  · exact indexedPrime 43 193 (by decide +kernel) countBelow193
  · exact indexedPrime 45 199 (by decide +kernel) countBelow199
  · exact indexedPrime 46 211 (by decide +kernel) countBelow211
  · exact indexedPrime 47 223 (by decide +kernel) countBelow223
  · exact indexedPrime 61 293 (by decide +kernel) countBelow293
  · exact indexedPrime 73 373 (by decide +kernel) countBelow373
  · exact indexedPrime 97 521 (by decide +kernel) countBelow521
  · exact indexedPrime 101 557 (by decide +kernel) countBelow557
  · exact indexedPrime 115 641 (by decide +kernel) countBelow641

private def goods : List ℕ := [17, 31, 41, 43, 61, 71, 83, 103, 109, 173, 181, 211, 271, 349, 353, 541, 661, 673]

private abbrev Good (p : ℕ) : Prop :=
  p.Prime ∧ (Nat.nth Nat.Prime (p - 1) - p + 1).Prime ∧
    ((p ^ 2 - 1) / 4 - Nat.nth Nat.Prime (p - 1)).Prime

private theorem good17 : Good 17 := by
  unfold Good
  rw [show (17 : ℕ) - 1 = 16 from rfl, indexedPrime 16 59 (by decide +kernel) countBelow59]
  norm_num

private theorem good31 : Good 31 := by
  unfold Good
  rw [show (31 : ℕ) - 1 = 30 from rfl, indexedPrime 30 127 (by decide +kernel) countBelow127]
  norm_num

private theorem good41 : Good 41 := by
  unfold Good
  rw [show (41 : ℕ) - 1 = 40 from rfl, indexedPrime 40 179 (by decide +kernel) countBelow179]
  norm_num

private theorem good43 : Good 43 := by
  unfold Good
  rw [show (43 : ℕ) - 1 = 42 from rfl, indexedPrime 42 191 (by decide +kernel) countBelow191]
  norm_num

private theorem good61 : Good 61 := by
  unfold Good
  rw [show (61 : ℕ) - 1 = 60 from rfl, indexedPrime 60 283 (by decide +kernel) countBelow283]
  norm_num

private theorem good71 : Good 71 := by
  unfold Good
  rw [show (71 : ℕ) - 1 = 70 from rfl, indexedPrime 70 353 (by decide +kernel) countBelow353]
  norm_num

private theorem good83 : Good 83 := by
  unfold Good
  rw [show (83 : ℕ) - 1 = 82 from rfl, indexedPrime 82 431 (by decide +kernel) countBelow431]
  norm_num

private theorem good103 : Good 103 := by
  unfold Good
  rw [show (103 : ℕ) - 1 = 102 from rfl, indexedPrime 102 563 (by decide +kernel) countBelow563]
  norm_num

private theorem good109 : Good 109 := by
  unfold Good
  rw [show (109 : ℕ) - 1 = 108 from rfl, indexedPrime 108 599 (by decide +kernel) countBelow599]
  norm_num

private theorem good173 : Good 173 := by
  unfold Good
  rw [show (173 : ℕ) - 1 = 172 from rfl, indexedPrime 172 1031 (by decide +kernel) countBelow1031]
  norm_num

private theorem good181 : Good 181 := by
  unfold Good
  rw [show (181 : ℕ) - 1 = 180 from rfl, indexedPrime 180 1087 (by decide +kernel) countBelow1087]
  norm_num

private theorem good211 : Good 211 := by
  unfold Good
  rw [show (211 : ℕ) - 1 = 210 from rfl, indexedPrime 210 1297 (by decide +kernel) countBelow1297]
  norm_num

private theorem good271 : Good 271 := by
  unfold Good
  rw [show (271 : ℕ) - 1 = 270 from rfl, indexedPrime 270 1741 (by decide +kernel) countBelow1741]
  norm_num

private theorem good349 : Good 349 := by
  unfold Good
  rw [show (349 : ℕ) - 1 = 348 from rfl, indexedPrime 348 2351 (by decide +kernel) countBelow2351]
  norm_num

private theorem good353 : Good 353 := by
  unfold Good
  rw [show (353 : ℕ) - 1 = 352 from rfl, indexedPrime 352 2381 (by decide +kernel) countBelow2381]
  norm_num

private theorem good541 : Good 541 := by
  unfold Good
  rw [show (541 : ℕ) - 1 = 540 from rfl, indexedPrime 540 3911 (by decide +kernel) countBelow3911]
  norm_num

private theorem good661 : Good 661 := by
  unfold Good
  rw [show (661 : ℕ) - 1 = 660 from rfl, indexedPrime 660 4943 (by decide +kernel) countBelow4943]
  norm_num

private theorem good673 : Good 673 := by
  unfold Good
  rw [show (673 : ℕ) - 1 = 672 from rfl, indexedPrime 672 5021 (by decide +kernel) countBelow5021]
  norm_num

private theorem goodOfMem {p : ℕ} (h : p ∈ goods) : Good p := by
  simp only [goods, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact good17
  · exact good31
  · exact good41
  · exact good43
  · exact good61
  · exact good71
  · exact good83
  · exact good103
  · exact good109
  · exact good173
  · exact good181
  · exact good211
  · exact good271
  · exact good349
  · exact good353
  · exact good541
  · exact good661
  · exact good673

private def fastTotient (n : ℕ) : ℕ :=
  (n / ∏ r ∈ n.primeFactors, r) * ∏ r ∈ n.primeFactors, (r - 1)

private theorem fastTotient_eq (n : ℕ) : fastTotient n = n.totient :=
  (Nat.totient_eq_div_primeFactors_mul n).symm

-- Entry i gives a witness k for n = 25 + i.
private def witnesses : Array ℕ := #[
  12, 5, 12, 12, 4, 6, 2, 1, 5, 19, 19, 6, 4, 3, 10, 12, 5, 3, 6, 11,
  10, 5, 5, 3, 9, 9, 14, 17, 8, 4, 3, 3, 9, 26, 3, 1, 11, 10, 1, 8,
  7, 5, 6, 10, 4, 4, 14, 7, 3, 13, 3, 3, 4, 8, 16, 1, 3, 5, 6, 1,
  9, 8, 3, 10, 2, 5, 9, 8, 3, 3, 4, 7, 9, 3, 4, 8, 11, 37, 6, 5,
  5, 5, 17, 4, 3, 11, 7, 7, 4, 3, 4, 3, 9, 2, 1, 3, 4, 6, 9, 12,
  2, 15, 5, 6, 5, 5, 43, 6, 5, 4, 9, 19, 4, 3, 2, 1, 5, 12, 10, 4,
  13, 8, 7, 3, 3, 4, 3, 4, 12, 19, 3, 4, 10, 36, 1, 3, 15, 9, 7, 1,
  5, 2, 1, 7, 14, 10, 15, 3, 12, 24, 4, 2, 28, 2, 2, 5, 10, 9, 6, 4,
  3, 4, 6, 5, 2, 5, 5, 6, 3, 4, 15, 7, 4, 98, 6, 3, 6, 2, 5, 3,
  15, 10, 2, 7, 5, 3, 8, 18, 12, 4, 6, 116, 7, 8, 3, 4, 14, 2, 6, 5,
  3, 4, 6, 10, 3, 5, 3, 4, 9, 9, 3, 5, 3, 2, 14, 3, 15, 6, 15, 1,
  5, 17, 9, 2, 5, 10, 42, 116, 5, 25, 3, 4, 9, 14, 4, 4, 30, 14, 8, 8,
  46, 2, 15, 3, 8, 4, 3, 47, 3, 4, 7, 2, 2, 5, 1, 8, 41, 14, 7, 11,
  6, 6, 8, 62, 9, 5, 5, 31, 3, 6, 4, 11, 5, 18, 26, 14, 5, 2, 6, 10,
  2, 16, 11, 10, 5, 62, 11, 6, 4, 14, 5, 12, 3, 6, 3, 5, 9, 14, 2, 4,
  3, 8, 1, 4, 7, 2, 7, 2, 10, 10, 12, 14, 9, 10, 20, 3, 3, 6, 6, 4,
  9, 4, 30, 8, 7, 9, 3, 8, 4, 2, 5, 2, 18, 44, 9, 1, 4, 1, 6, 14,
  27, 6, 102, 6, 5, 8, 5, 21, 31, 25, 5, 2, 2, 7, 37, 3, 5, 4, 6, 10,
  5, 14, 18, 4, 26, 4, 11, 4, 29, 3, 43, 6, 3, 34, 5, 8, 5, 2, 6, 27,
  3, 2, 14, 18, 7, 10, 38, 2, 4, 8, 37, 4, 3, 11, 9, 1, 7, 6, 12, 6,
  12, 6, 3, 14, 9, 2, 6, 6, 36, 22, 48, 26, 5, 8, 18, 6, 23, 2, 5, 12,
  16, 4, 18, 3, 5, 10, 74, 4, 18, 6, 5, 5, 21, 21, 9, 42, 5, 9, 27, 11,
  10, 26, 5, 12, 10, 18, 9, 32, 5, 13, 5, 14, 3, 7, 11, 4, 16, 6, 18, 4,
  11, 11, 1, 8, 48, 21, 18, 30, 8, 2, 37, 13, 8, 8, 46, 18,
]

private def witness (n : ℕ) : ℕ := witnesses[n - 25]?.getD 0

private abbrev ValidWitness (n k : ℕ) : Prop :=
  0 < k ∧ k < n - 2 ∧ k ∈ kList ∧ tbl k + fastTotient (n - k) / 2 ∈ goods

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checkedBlock (b : ℕ) (hb : b < 8) :
    ∀ i : Fin 64, 64 * b + (i : ℕ) < 476 →
      ValidWitness (25 + (64 * b + (i : ℕ))) (witness (25 + (64 * b + (i : ℕ)))) := by
  interval_cases b <;> decide +kernel

private theorem witness_valid (n : ℕ) (hn : 25 ≤ n) (hN : n ≤ 500) :
    ValidWitness n (witness n) := by
  have hidx : 64 * ((n - 25) / 64) + (n - 25) % 64 = n - 25 := by omega
  have h := checkedBlock ((n - 25) / 64) (by omega)
    ⟨(n - 25) % 64, by omega⟩ (by change 64 * ((n - 25) / 64) + (n - 25) % 64 < 476; omega)
  simpa only [hidx, show 25 + (n - 25) = n by omega] using h

theorem OMA.solution : OMA.R_oeis_a235919_R1.H1 := by
  intro n hn hN
  obtain ⟨hk, hkn, hmem, hgood⟩ := witness_valid n (by omega) hN
  rw [fastTotient_eq] at hgood
  refine ⟨witness n, _, hk, hkn, rfl, ?_⟩
  rw [tbl_spec hmem]
  exact goodOfMem hgood
