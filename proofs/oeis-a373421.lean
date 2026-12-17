import OMAStatements.S_oeis_a373421
import Mathlib
-- Assembled from the merged oeis-a373421 reduction tree and leaf R1.H2.R1.H2.R1.H2 by damred (PR #304418).
section
namespace OMA.R_oeis_a373421_R1
open OMA.S_oeis_a373421
def H1 : Prop := ¬ IsRepresentable 2671
def H2 : Prop := ∀ n : ℕ, 2671 < n → IsRepresentable n
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373421.main := by
  intro hwitness htail
  refine ⟨⟨by decide, hwitness⟩, ?_⟩
  intro n hn
  by_contra! h
  exact hn.2 (htail n h)
end OMA.R_oeis_a373421_R1
end
section
open OMA.S_oeis_a373421 Finset
theorem A373421asm.r1h1 : OMA.R_oeis_a373421_R1.H1 := by
  rintro ⟨p, k, hp, h⟩
  have hk : k < 43 := by
    by_contra! hlarge
    have := Nat.mul_le_mul hlarge (show 128 ≤ 3 * k - 1 by omega)
    unfold polygonal at h
    omega
  have tab : ∀ j < 43, ∃ m ∈ ({2, 5, 40, 82} : Finset ℕ),
      m ≤ 2671 - polygonal j ∧
      ∑ i ∈ (range (m+1)).filter (· ∣ 2671 - polygonal j), i < m := by decide +kernel
  obtain ⟨m, _, hm, hgap⟩ := tab k hk
  rw [show 2671 - polygonal k = p by omega] at hm hgap
  obtain ⟨t, ht, he⟩ := hp.2 m hm
  apply hgap.not_ge
  rw [← he] at *
  apply sum_le_sum_of_subset
  intro i hi
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (single_le_sum (f := id)
    (fun _ _ => Nat.zero_le _) hi)), Nat.dvd_of_mem_divisors (ht hi)⟩
end
section
namespace OMA.R_oeis_a373421_R1_H2_R1
open OMA.S_oeis_a373421
def H1 : Prop := ∀ n : ℕ, 2671 < n → n ≤ 98000 → IsRepresentable n
def H2 : Prop := ∀ n : ℕ, 98000 < n → IsRepresentable n
theorem main : H1 → H2 → OMA.R_oeis_a373421_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 98000 n with h | h
  · exact h2 n h
  · exact h1 n hn h
end OMA.R_oeis_a373421_R1_H2_R1
end
section
namespace OMA_A373421_Proof
open OMA.S_oeis_a373421
def Complete (S : Finset ℕ) : Prop := ∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y
lemma complete_subsetSum (S : Finset ℕ) (hS : Complete S) :
    ∀ N ≤ ∑ y ∈ S, y, ∃ T ⊆ S, ∑ y ∈ T, y = N := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro N hN
    exact ⟨∅, Finset.empty_subset _, by simp at hN ⊢; omega⟩
  | insert M S hlt ih =>
    have hMS : M ∉ S := fun h => lt_irrefl _ (hlt M h)
    have hS' : Complete S := by
      intro x hx
      have h1 := hS x (Finset.mem_insert_of_mem hx)
      have hxM := hlt x hx
      rwa [Finset.filter_insert, if_neg (by omega)] at h1
    have hM := hS M (Finset.mem_insert_self M S)
    rw [Finset.filter_insert, if_neg (lt_irrefl M), Finset.filter_true_of_mem hlt] at hM
    intro N hN
    rw [Finset.sum_insert hMS] at hN
    by_cases h : N ≤ ∑ y ∈ S, y
    · obtain ⟨T, hT, hsum⟩ := ih hS' N h
      exact ⟨T, hT.trans (Finset.subset_insert M S), hsum⟩
    · obtain ⟨T, hT, hsum⟩ := ih hS' (N - M) (by omega)
      refine ⟨insert M T, Finset.insert_subset_insert M hT, ?_⟩
      have hMT : M ∉ T := fun h => hMS (hT h)
      rw [Finset.sum_insert hMT, hsum]
      omega
lemma complete_divisors {m : ℕ} (hm : IsPractical m) : Complete m.divisors := by
  intro x hx
  have hxm : x ≤ m := Nat.divisor_le hx
  have hx0 : 0 < x := Nat.pos_of_mem_divisors hx
  obtain ⟨T, hT, hsum⟩ := hm.2 (x - 1) (by omega)
  have hsub : T ⊆ m.divisors.filter (· < x) := by
    intro d hd
    rw [Finset.mem_filter]
    refine ⟨hT hd, ?_⟩
    have hdle : d ≤ ∑ i ∈ T, i := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd
    omega
  have h2 : ∑ i ∈ T, i ≤ ∑ y ∈ m.divisors.filter (· < x), y :=
    Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  omega
lemma practical_subsetSum_sigma {m : ℕ} (hm : IsPractical m) {N : ℕ}
    (hN : N ≤ ∑ d ∈ m.divisors, d) : ∃ T ⊆ m.divisors, ∑ d ∈ T, d = N :=
  complete_subsetSum _ (complete_divisors hm) N hN
lemma practical_mul {m n : ℕ} (hm : IsPractical m) (hn0 : 0 < n)
    (hn : n ≤ ∑ d ∈ m.divisors, d + 1) : IsPractical (m * n) := by
  have hmn : 0 < m * n := Nat.mul_pos hm.1 hn0
  refine ⟨hmn, ?_⟩
  intro N hN
  have hr : N % n < n := Nat.mod_lt _ hn0
  have hq : N / n ≤ m := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hN)
  obtain ⟨R, hR, hRs⟩ := practical_subsetSum_sigma hm (N := N % n) (by omega)
  obtain ⟨Q, hQ, hQs⟩ := hm.2 (N / n) hq
  refine ⟨R ∪ Q.image (n * ·), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Nat.mem_divisors.mpr
        ⟨Dvd.dvd.mul_right (Nat.dvd_of_mem_divisors (hR hx)) n, hmn.ne'⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      refine Nat.mem_divisors.mpr ⟨?_, hmn.ne'⟩
      rw [Nat.mul_comm m n]
      exact Nat.mul_dvd_mul_left n (Nat.dvd_of_mem_divisors (hQ hd))
  · have hdisj : Disjoint R (Q.image (n * ·)) := by
      rw [Finset.disjoint_left]
      intro x hxR hxQ
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hxQ
      have hd0 : 0 < d := Nat.pos_of_mem_divisors (hQ hd)
      have h1 : n * d ≤ N % n := by
        rw [← hRs]; exact Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hxR
      have h2 : n ≤ n * d := Nat.le_mul_of_pos_right n hd0
      omega
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hn0 h),
      ← Finset.mul_sum, hRs, hQs]
    have := Nat.div_add_mod N n
    omega
lemma practical_mul' {m n N : ℕ} (hm : IsPractical m) (hN : m * n = N) (hn0 : 0 < n)
    (hn : n ≤ ∑ d ∈ m.divisors, d + 1) : IsPractical N := hN ▸ practical_mul hm hn0 hn
lemma practical_one : IsPractical 1 := by
  refine ⟨Nat.one_pos, ?_⟩
  intro m hm
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩
lemma one_le_sigma {m : ℕ} (hm : 0 < m) : 1 ≤ ∑ d ∈ m.divisors, d :=
  Finset.single_le_sum (f := fun d => d) (fun i _ => Nat.zero_le i)
    (Nat.one_mem_divisors.mpr hm.ne')
lemma practical_two_pow (a : ℕ) : IsPractical (2 ^ a) := by
  induction a with
  | zero => simpa using practical_one
  | succ a ih =>
    rw [pow_succ]
    exact practical_mul ih (by norm_num) (by have := one_le_sigma ih.1; omega)
def vp (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, m => cond (Nat.beq (m % p) 0) (vp p f (m / p) + 1) 0
def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a + 1 => geom p a + p ^ (a + 1)
lemma geom_eq (p a : ℕ) : geom p a = ∑ x ∈ Finset.range (a + 1), p ^ x := by
  induction a with
  | zero => simp [geom]
  | succ a ih => rw [geom, ih, Finset.sum_range_succ (n := a + 1)]
lemma sigma_two_pow_mul_three_pow (a b : ℕ) :
    ∑ d ∈ (2 ^ a * 3 ^ b).divisors, d = geom 2 a * geom 3 b := by
  have hc : Nat.Coprime (2 ^ a) (3 ^ b) := Nat.Coprime.pow a b (by norm_num)
  rw [Nat.Coprime.sum_divisors_mul hc, Nat.sum_divisors_prime_pow Nat.prime_two,
    Nat.sum_divisors_prime_pow Nat.prime_three, geom_eq, geom_eq]
lemma one_le_geom (p a : ℕ) : 1 ≤ geom p a := by
  induction a with
  | zero => simp [geom]
  | succ a ih => rw [geom]; omega
lemma three_le_geom_two {a : ℕ} (ha : 1 ≤ a) : 3 ≤ geom 2 a := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  rw [geom]
  have h1 := one_le_geom 2 c
  have h2 : 2 ≤ 2 ^ (c + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
lemma practical_two_pow_mul_three_pow {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    IsPractical (2 ^ a * 3 ^ b) := by
  induction b with
  | zero => simpa using practical_two_pow a
  | succ b ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    refine practical_mul ih (by norm_num) ?_
    rw [sigma_two_pow_mul_three_pow]
    have h1 := three_le_geom_two ha
    have h2 := one_le_geom 3 b
    have : 3 ≤ geom 2 a * geom 3 b := le_trans h1 (Nat.le_mul_of_pos_right _ h2)
    omega
def f23core (m a b : ℕ) : Bool :=
  Nat.blt 0 m && Nat.ble 1 a && Nat.beq (m % (2 ^ a * 3 ^ b)) 0 &&
    Nat.ble (m / (2 ^ a * 3 ^ b)) (geom 2 a * geom 3 b + 1)
def f23 (m : ℕ) : Bool := f23core m (vp 2 64 m) (vp 3 64 m)
lemma practical_of_f23core {m a b : ℕ} (h : f23core m a b = true) : IsPractical m := by
  simp only [f23core, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨hm, ha⟩, hmod⟩, hle⟩ := h
  have hdvd : 2 ^ a * 3 ^ b ∣ m := Nat.dvd_of_mod_eq_zero hmod
  have hDpos : 0 < 2 ^ a * 3 ^ b := Nat.mul_pos (by positivity) (by positivity)
  have ht : 0 < m / (2 ^ a * 3 ^ b) := Nat.div_pos (Nat.le_of_dvd hm hdvd) hDpos
  rw [← Nat.mul_div_cancel' hdvd]
  exact practical_mul (practical_two_pow_mul_three_pow ha b) ht
    (by rw [sigma_two_pow_mul_three_pow]; exact hle)
lemma practical_of_f23 {m : ℕ} (h : f23 m = true) : IsPractical m := practical_of_f23core h
def okAt (n k : ℕ) : Bool := Nat.blt (polygonal k) n && f23 (n - polygonal k)
lemma isRepresentable_of_okAt {n k : ℕ} (h : okAt n k = true) : IsRepresentable n := by
  simp only [okAt, Bool.and_eq_true, Nat.blt_eq] at h
  exact ⟨n - polygonal k, k, practical_of_f23 h.2, by omega⟩
def allCert (exc : List ℕ) (lo : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, C => (okAt (lo + c) (C % 256) || exc.contains (lo + c)) && allCert exc lo c (C / 256)
lemma isRepresentable_of_allCert (exc : List ℕ) (lo : ℕ) :
    ∀ c C, allCert exc lo c C = true → ∀ m, lo ≤ m → m < lo + c → m ∉ exc → IsRepresentable m
  | 0, _, _, m, h1, h2, _ => by omega
  | c + 1, C, h, m, h1, h2, hm => by
    simp only [allCert, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h3, h4⟩ := h
    rcases Nat.lt_or_ge m (lo + c) with hlt | hge
    · exact isRepresentable_of_allCert exc lo c _ h4 m h1 hlt hm
    · obtain rfl : m = lo + c := by omega
      rcases h3 with h3 | h3
      · exact isRepresentable_of_okAt h3
      · exact absurd (List.contains_iff_mem.mp h3) hm
set_option maxRecDepth 100000 in
theorem rep_2810 : IsRepresentable 2810 := by
  have h0 : IsPractical 2 := by simpa using practical_two_pow 1
  have h1 : IsPractical 6 := practical_mul' (n := 3) h0 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h2 : IsPractical 18 := practical_mul' (n := 3) h1 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h3 : IsPractical 90 := practical_mul' (n := 5) h2 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h4 : IsPractical 990 := practical_mul' (n := 11) h3 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  exact ⟨990, 35, h4, by norm_num [polygonal]⟩
set_option maxRecDepth 100000 in
theorem rep_2882 : IsRepresentable 2882 := by
  have h0 : IsPractical 4 := by simpa using practical_two_pow 2
  have h1 : IsPractical 20 := practical_mul' (n := 5) h0 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h2 : IsPractical 620 := practical_mul' (n := 31) h1 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  exact ⟨620, 39, h2, by norm_num [polygonal]⟩
set_option maxRecDepth 100000 in
theorem rep_3289 : IsRepresentable 3289 := by
  have h0 : IsPractical 2 := by simpa using practical_two_pow 1
  have h1 : IsPractical 6 := practical_mul' (n := 3) h0 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h2 : IsPractical 66 := practical_mul' (n := 11) h1 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h3 : IsPractical 1254 := practical_mul' (n := 19) h2 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  exact ⟨1254, 37, h3, by norm_num [polygonal]⟩
set_option maxRecDepth 100000 in
theorem rep_3899 : IsRepresentable 3899 := by
  have h0 : IsPractical 4 := by simpa using practical_two_pow 2
  have h1 : IsPractical 12 := practical_mul' (n := 3) h0 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h2 : IsPractical 156 := practical_mul' (n := 13) h1 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h3 : IsPractical 2652 := practical_mul' (n := 17) h2 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  exact ⟨2652, 29, h3, by norm_num [polygonal]⟩
set_option maxRecDepth 100000 in
theorem rep_4233 : IsRepresentable 4233 := by
  have h0 : IsPractical 2 := by simpa using practical_two_pow 1
  have h1 : IsPractical 6 := practical_mul' (n := 3) h0 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h2 : IsPractical 42 := practical_mul' (n := 7) h1 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h3 : IsPractical 1218 := practical_mul' (n := 29) h2 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  exact ⟨1218, 45, h3, by norm_num [polygonal]⟩
set_option maxRecDepth 100000 in
theorem rep_4721 : IsRepresentable 4721 := by
  have h0 : IsPractical 8 := by simpa using practical_two_pow 3
  have h1 : IsPractical 88 := practical_mul' (n := 11) h0 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h2 : IsPractical 1144 := practical_mul' (n := 13) h1 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  exact ⟨1144, 49, h2, by norm_num [polygonal]⟩
set_option maxRecDepth 100000 in
theorem rep_5153 : IsRepresentable 5153 := by
  have h0 : IsPractical 4 := by simpa using practical_two_pow 2
  have h1 : IsPractical 28 := practical_mul' (n := 7) h0 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h2 : IsPractical 308 := practical_mul' (n := 11) h1 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  exact ⟨308, 57, h2, by norm_num [polygonal]⟩
set_option maxRecDepth 100000 in
theorem rep_6374 : IsRepresentable 6374 := by
  have h0 : IsPractical 2 := by simpa using practical_two_pow 1
  have h1 : IsPractical 6 := practical_mul' (n := 3) h0 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h2 : IsPractical 18 := practical_mul' (n := 3) h1 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h3 : IsPractical 198 := practical_mul' (n := 11) h2 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h4 : IsPractical 4554 := practical_mul' (n := 23) h3 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  exact ⟨4554, 35, h4, by norm_num [polygonal]⟩
set_option maxRecDepth 100000 in
theorem rep_7740 : IsRepresentable 7740 := by
  have h0 : IsPractical 16 := by simpa using practical_two_pow 4
  have h1 : IsPractical 80 := practical_mul' (n := 5) h0 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h2 : IsPractical 1040 := practical_mul' (n := 13) h1 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  exact ⟨1040, 67, h2, by norm_num [polygonal]⟩
set_option maxRecDepth 100000 in
theorem rep_18233 : IsRepresentable 18233 := by
  have h0 : IsPractical 2 := by simpa using practical_two_pow 1
  have h1 : IsPractical 6 := practical_mul' (n := 3) h0 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h2 : IsPractical 42 := practical_mul' (n := 7) h1 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h3 : IsPractical 2982 := practical_mul' (n := 71) h2 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  exact ⟨2982, 101, h3, by norm_num [polygonal]⟩
set_option maxRecDepth 100000 in
theorem rep_20098 : IsRepresentable 20098 := by
  have h0 : IsPractical 8 := by simpa using practical_two_pow 3
  have h1 : IsPractical 88 := practical_mul' (n := 11) h0 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h2 : IsPractical 1672 := practical_mul' (n := 19) h1 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  exact ⟨1672, 111, h2, by norm_num [polygonal]⟩
set_option maxRecDepth 100000 in
theorem rep_28730 : IsRepresentable 28730 := by
  have h0 : IsPractical 4 := by simpa using practical_two_pow 2
  have h1 : IsPractical 20 := practical_mul' (n := 5) h0 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h2 : IsPractical 140 := practical_mul' (n := 7) h1 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h3 : IsPractical 2660 := practical_mul' (n := 19) h2 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  exact ⟨2660, 132, h3, by norm_num [polygonal]⟩
set_option maxRecDepth 100000 in
theorem rep_29114 : IsRepresentable 29114 := by
  have h0 : IsPractical 2 := by simpa using practical_two_pow 1
  have h1 : IsPractical 6 := practical_mul' (n := 3) h0 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h2 : IsPractical 78 := practical_mul' (n := 13) h1 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h3 : IsPractical 4602 := practical_mul' (n := 59) h2 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  exact ⟨4602, 128, h3, by norm_num [polygonal]⟩
set_option maxRecDepth 100000 in
theorem rep_33066 : IsRepresentable 33066 := by
  have h0 : IsPractical 2 := by simpa using practical_two_pow 1
  have h1 : IsPractical 6 := practical_mul' (n := 3) h0 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h2 : IsPractical 66 := practical_mul' (n := 11) h1 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h3 : IsPractical 726 := practical_mul' (n := 11) h2 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  exact ⟨726, 147, h3, by norm_num [polygonal]⟩
set_option maxRecDepth 100000 in
theorem rep_36204 : IsRepresentable 36204 := by
  have h0 : IsPractical 8 := by simpa using practical_two_pow 3
  have h1 : IsPractical 56 := practical_mul' (n := 7) h0 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h2 : IsPractical 1624 := practical_mul' (n := 29) h1 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  exact ⟨1624, 152, h2, by norm_num [polygonal]⟩
set_option maxRecDepth 100000 in
theorem rep_36806 : IsRepresentable 36806 := by
  have h0 : IsPractical 4 := by simpa using practical_two_pow 2
  have h1 : IsPractical 20 := practical_mul' (n := 5) h0 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h2 : IsPractical 380 := practical_mul' (n := 19) h1 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  exact ⟨380, 156, h2, by norm_num [polygonal]⟩
set_option maxRecDepth 100000 in
theorem rep_42462 : IsRepresentable 42462 := by
  have h0 : IsPractical 2 := by simpa using practical_two_pow 1
  have h1 : IsPractical 6 := practical_mul' (n := 3) h0 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h2 : IsPractical 30 := practical_mul' (n := 5) h1 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h3 : IsPractical 210 := practical_mul' (n := 7) h2 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  exact ⟨210, 168, h3, by norm_num [polygonal]⟩
set_option maxRecDepth 100000 in
theorem rep_42596 : IsRepresentable 42596 := by
  have h0 : IsPractical 4 := by simpa using practical_two_pow 2
  have h1 : IsPractical 12 := practical_mul' (n := 3) h0 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h2 : IsPractical 84 := practical_mul' (n := 7) h1 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h3 : IsPractical 6636 := practical_mul' (n := 79) h2 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  exact ⟨6636, 155, h3, by norm_num [polygonal]⟩
set_option maxRecDepth 100000 in
theorem rep_42681 : IsRepresentable 42681 := by
  have h0 : IsPractical 4 := by simpa using practical_two_pow 2
  have h1 : IsPractical 12 := practical_mul' (n := 3) h0 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h2 : IsPractical 84 := practical_mul' (n := 7) h1 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h3 : IsPractical 588 := practical_mul' (n := 7) h2 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h4 : IsPractical 7644 := practical_mul' (n := 13) h3 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  exact ⟨7644, 153, h4, by norm_num [polygonal]⟩
set_option maxRecDepth 100000 in
theorem rep_44644 : IsRepresentable 44644 := by
  have h0 : IsPractical 4 := by simpa using practical_two_pow 2
  have h1 : IsPractical 28 := practical_mul' (n := 7) h0 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h2 : IsPractical 868 := practical_mul' (n := 31) h1 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  exact ⟨868, 171, h2, by norm_num [polygonal]⟩
set_option maxRecDepth 100000 in
theorem rep_44807 : IsRepresentable 44807 := by
  have h0 : IsPractical 2 := by simpa using practical_two_pow 1
  have h1 : IsPractical 6 := practical_mul' (n := 3) h0 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h2 : IsPractical 42 := practical_mul' (n := 7) h1 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h3 : IsPractical 462 := practical_mul' (n := 11) h2 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h4 : IsPractical 6006 := practical_mul' (n := 13) h3 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  exact ⟨6006, 161, h4, by norm_num [polygonal]⟩
set_option maxRecDepth 100000 in
theorem rep_45054 : IsRepresentable 45054 := by
  have h0 : IsPractical 8 := by simpa using practical_two_pow 3
  have h1 : IsPractical 56 := practical_mul' (n := 7) h0 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h2 : IsPractical 3304 := practical_mul' (n := 59) h1 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  exact ⟨3304, 167, h2, by norm_num [polygonal]⟩
set_option maxRecDepth 100000 in
theorem rep_45273 : IsRepresentable 45273 := by
  have h0 : IsPractical 16 := by simpa using practical_two_pow 4
  have h1 : IsPractical 208 := practical_mul' (n := 13) h0 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h2 : IsPractical 9776 := practical_mul' (n := 47) h1 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  exact ⟨9776, 154, h2, by norm_num [polygonal]⟩
set_option maxRecDepth 100000 in
theorem rep_46076 : IsRepresentable 46076 := by
  have h0 : IsPractical 4 := by simpa using practical_two_pow 2
  have h1 : IsPractical 20 := practical_mul' (n := 5) h0 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h2 : IsPractical 100 := practical_mul' (n := 5) h1 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h3 : IsPractical 2300 := practical_mul' (n := 23) h2 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  exact ⟨2300, 171, h3, by norm_num [polygonal]⟩
set_option maxRecDepth 100000 in
theorem rep_56444 : IsRepresentable 56444 := by
  have h0 : IsPractical 2 := by simpa using practical_two_pow 1
  have h1 : IsPractical 6 := practical_mul' (n := 3) h0 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h2 : IsPractical 18 := practical_mul' (n := 3) h1 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h3 : IsPractical 522 := practical_mul' (n := 29) h2 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  have h4 : IsPractical 16182 := practical_mul' (n := 31) h3 (by norm_num) (by norm_num)
    (by simp only [Nat.divisors_ofNat]; decide)
  exact ⟨16182, 164, h4, by norm_num [polygonal]⟩
set_option maxRecDepth 100000 in
theorem rep_exc : ∀ n ∈ ([2810, 2882, 3289, 3899, 4233, 4721, 5153, 6374, 7740, 18233, 20098, 28730, 29114, 33066, 36204, 36806, 42462, 42596, 42681, 44644, 44807, 45054, 45273, 46076, 56444] : List ℕ), IsRepresentable n := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rep_2810
  · exact rep_2882
  · exact rep_3289
  · exact rep_3899
  · exact rep_4233
  · exact rep_4721
  · exact rep_5153
  · exact rep_6374
  · exact rep_7740
  · exact rep_18233
  · exact rep_20098
  · exact rep_28730
  · exact rep_29114
  · exact rep_33066
  · exact rep_36204
  · exact rep_36806
  · exact rep_42462
  · exact rep_42596
  · exact rep_42681
  · exact rep_44644
  · exact rep_44807
  · exact rep_45054
  · exact rep_45273
  · exact rep_46076
  · exact rep_56444
def win (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | k, w + 1 => okAt n k || win n (k - 1) w
lemma rep_of_win (n : ℕ) : ∀ k w, win n k w = true → IsRepresentable n
  | _, 0, h => by simp [win] at h
  | k, w + 1, h => by
    simp only [win, Bool.or_eq_true] at h
    rcases h with h | h
    · exact isRepresentable_of_okAt h
    · exact rep_of_win n _ _ h
def inner (exc : List ℕ) (k b : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, C => (Nat.blt (b + c) 2672 || Nat.blt 98000 (b + c) || exc.contains (b + c) ||
      win (b + c) (k - 4 * (C % 64)) 4) && inner exc k b c (C / 64)
lemma rep_of_inner (exc : List ℕ) (k b : ℕ) : ∀ c C, inner exc k b c C = true →
    ∀ n, b ≤ n → n < b + c → 2672 ≤ n → n ≤ 98000 → n ∉ exc → IsRepresentable n
  | 0, _, _, n, h1, h2, _, _, _ => by omega
  | c + 1, C, h, n, h1, h2, h3, h4, h5 => by
    simp only [inner, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
    obtain ⟨h6, h7⟩ := h
    rcases Nat.lt_or_ge n (b + c) with hlt | hge
    · exact rep_of_inner exc k b c _ h7 n h1 hlt h3 h4 h5
    · obtain rfl : n = b + c := by omega
      rcases h6 with ((h6 | h6) | h6) | h6
      · omega
      · omega
      · exact absurd (List.contains_iff_mem.mp h6) h5
      · exact rep_of_win _ _ _ h6
def outer (exc : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | m + 1, k, C => inner exc k (polygonal k + 1) (polygonal (k + 1) - polygonal k) C &&
      outer exc m (k + 1) (C / 64 ^ (polygonal (k + 1) - polygonal k))
lemma rep_of_outer (exc : List ℕ) : ∀ m k C, outer exc m k C = true →
    ∀ n, polygonal k < n → n ≤ polygonal (k + m) → 2672 ≤ n → n ≤ 98000 → n ∉ exc → IsRepresentable n
  | 0, k, _, _, n, h1, h2, _, _, _ => by simp at h2; omega
  | m + 1, k, C, h, n, h1, h2, h3, h4, h5 => by
    simp only [outer, Bool.and_eq_true] at h
    obtain ⟨h6, h7⟩ := h
    by_cases hn : n ≤ polygonal (k + 1)
    · exact rep_of_inner exc k _ _ _ h6 n (by omega) (by omega) h3 h4 h5
    · exact rep_of_outer exc m (k + 1) _ h7 n (by omega) (by rw [show k + 1 + m = k + (m + 1) by omega]; exact h2) h3 h4 h5
set_option maxRecDepth 1000000 in
theorem ow_0 : outer ([2810, 2882, 3289, 3899, 4233, 4721, 5153, 6374, 7740, 18233, 20098, 28730, 29114, 33066, 36204, 36806, 42462, 42596, 42681, 44644, 44807, 45054, 45273, 46076, 56444] : List ℕ) 21 42 0x40060000470000000010000010410040440010000001000030430040000010410000000850010001420011040000000000410030410820050000400000000040000010410000400850400001410020430040400010410000000810030001400060440041800000410030400840c10000440000000000000010410080442851400000400030410020c00000400800c00000000410400000000450000040001401001070000010400000010820000011c20000000080000410401c01011450000000010c00401020000410400000010410000040820861000000000010400c00c10420000010020000001080000410450000011420000010420400440020000410400000012450000000011890401080000010420400000400000410800c00000400000441800000000800000050800c01000400030c00000c00011400000410400000000401410041001400010400000440000c00000401800400000000011080000011002c00000430011020800c00011400000450800001020411040000002000010430030440800c00000401800410400000012c00000050000c00010000030021430000450000010000400040410000000000860000410000011021430000c10800010040c00000430000001002430010410800030000c10000450000010041400000410800c00072c50000410000011000430000c10000010000800000431400c01040860000410800061022030000450000011001400040410800c00002c00030000000040400060400040000000c60030000040060000410001010030000000c10020400040000010400030040020000000420000400840020060410080400020000001c20020040000c30000400000c20050c00000c100304008400000104100000300a1400000420000410050c50060400080400020000000830030000840c20000400c00001060000000400000c00c50000010800000c00020001810001000010800000070820c00000430000010400000c11420000040420800000020000410000c00871c80000010820000001020000800400000071040000010820801000020000010020030c10800000040420c00010830000410400000c40450000010820c00800400000400800000000400000420001c01000400000040400c000004008300a1000000020400000400800c00000c00000040000400420400000441c00000000401830430802c00810420000000800c00001030840410000000020400000440802000010400000040400c00c20420040400800000000400810450000400010000010020460000410000000040830000410000010020c00000410000011000810020410800000022c10000440000030440400000410800010021430000450000000801430030410800410020400000410000011021460040410800000020830000450800462801400000410800011020810000450000000440430000020000000c20011000030000010410000430040000001400020020000000010410030400850050000410000410040000000410000030810000000400021400050000010410000400820c20000c70010010040400010410030400850010000400000420800c00000410030000450c00000820030400040000000000000800030000010400c00000420000040800800001000000010400000c10400000000010800400020000410400c00010820000010420001000c00000010400000c11810000010020820000030000410400000011020000040c22000400420000410430000010460000000010001010040000010400000000c00000410001c00000400000401c00c00000400000020800000400400001c30000400010800000440000c00000400810000800000011400000450800c00000400010420000c00010400000010800000000420c00c00401400011000000420800c00840411830030000000011400000450001800010000000000800000430000010000400000410000010020c10000410000000421400000410000040001450000430000010000830001010800000020c00000450000010820430000410000c10001410000410000000400400000410800030021410000470800c10421430040c10800001002c200300200000204000000000a0000000c20020400000000000410030430020000000420000000810000010400001820050000000c10020400000030060410000000030000001420060440440c00000400000430020c00000420000000050020010410040c42021800000810030410810c60000400800400420000010000000001800000030800800000020000000400400c20810000010820000001020000010000000c114000000104208000000200018004000000104800000408208004004200000100000004710000000108200000000b0000410410421010c10000040421400400400000440800c00001400000410000000800400000000801400000400010c20000c00020400000410800000000800020050000c00810400000400800c00000400800430000001020420000040800c00000400011040000400020400000400800000010c80840021001800010000010021410000450000010000c00000410000000020c50000410000010801430000410800010021400000440000001000410000410800010020430000430000010400800040410800400020810000410000060400c30000410800010010c00000410000c00801400000050000001410020400000000010410030040010000000400000c10040000010410000400440000001440010040000000000410000430820000000400020400040000010410000000850c10000420001c30000400010410080400810000000800020010010000000400400000000000010400c01000820000000000000401020000010400000010820000011420801000000000010400000410420000000020800001080000010400000011410000010820030c00000000410401000010820000000010800801050000010420400001c00000410800000000400000440801400000c00000040000c00c00400040c00000000010400000420800c00000400000020400c00010800000410000000000400010400000400011430000010800c00000420010c41c00000010400000450000c00010000010020850000450000000000430001c10000030001400000410000010021430000410800000080030000430000010400400000410000010000c10000430000000010830001010800460040c00000410000011000430040410000000000000000000000000000000000000000000000000000000000000000000000000000000020020400000000010400000440040000001420020000440000020410000c00050000000410000440000c0000040004001001040000082002040084006 = true := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem ow_1 : outer ([2810, 2882, 3289, 3899, 4233, 4721, 5153, 6374, 7740, 18233, 20098, 28730, 29114, 33066, 36204, 36806, 42462, 42596, 42681, 44644, 44807, 45054, 45273, 46076, 56444] : List ℕ) 21 63 0xc00400001800070400010c000004000100000104000000008b0400010400000440850c00030420000400050000011000000002051800010420000c008b0c00011400000420810000810400090000020400010400030410010c00071420800400430000011c20030040850c00410420011040050c00010c00000401850000010421030001031400010420000440810c00030401800420020000010800030040013c00010420010c00880400011c20000440450001010480011c400b0000c01001401010000010c00800000021400800000401800010400030400800000070402010410400000410000c00801c00000010800011400002801810400410001000000040800c01021031800010800070c04030000050400810000800000410400c01870490000010800010420430c01810002010c018000000b1c00801000080c00010400030c20c10000070401810021000040411400000c02850000010800010001431401010401011c40800000020800c00420431800010060000010800010400000030060000000420000000000800040410010000820400000420830040010800000400000010470800000810820000041c00010010030040c21000000420800010010800030400050001c40000000c608200000014600004104008304a04000010120600004208000104000000318114000004208000000508200600114800004b2000001c21c30010410860000400000c30450000001c10820000002c000104104100f2c304000004208300600b00000110200000000100300114000100600100000100600300000400218928500000008100000104200100000500000708000300114100000100e0000000010020410c00070060451c00001020030000050060c42840000000810000010020051800431000030840030030840c00410420000000010060811c00090020410800090010030400410421810400000000810000411020030800050000002c400100a1c10800040060000000410020c11420060000400000400820400011400000000090c00850400000401c50000010400000440051401810450000000850c000110000014a0010000010420000400811400011400000010420c00410420010400850000010400000460020c01810420000002830c00010400830420050000010420030440850c00011400000040010400870420030401410000010420830420853c010114e00000004204000108018118100500000104200004008214000104000000a0050c00000400000020800860000000000410400011000401400030001800401000000410800010021400800010400011001000000010401000ca2400000010000c12401000000410400010c21030400051c00800400010000410400c10060401400010400010400880060011c00000021410000050800441400c00000410400011020851400010001800801030030410800c10c21400400010400013800010020010402000410430000020800c30001000000010000050000c000004100700100108000000000300000408000104100000004208000010708200300000000104100300018114000004008000100414000004100000004504000010214118000720000104100000404414000000004d0010010800010411430000450810000411400060400000000410080031410800002000830c00042000010410800000450450001050810031030800010410030001021450000000400020041c00000460800000070000010440060000010000011100030000010000000400000010050050030000010000430000010840030000010000871020000000470000011420030000020001010000010000411800010420000020010c20031080050000430000011000030041010460400020000400450c00011410070000010000810840030000410000011420000040850830030000010400420001010440030040011460471020000400470000011400030000400000000870000011c00000400010c00010400000400020400010400000000850000010420001c00451400011000000410010c01070400000000020000010c00000421050c00010420010401430c00010400030040810000c10420000c00080400011c20030401020c000304608000108b0000010c00000440010c00010400030400070400010440030020820000010420001841071400010800030440810c010404210300000b0800c00401800c10000000001c00000070800c10001000000010400410c00800000010800000000000c00410001831001400000040400c10041001801811000000c00400000070800811000430000010000c10800810000011400000421001400410800440c60c500000b0400810c00030c41810400000002800000050800c100110b0000010400010472c30000010800001000401840410001431c01c10000020400c104410318000100300000408000204100000000a0800000c20020040000800000400030020820400000432000000041800010010000030451400001010820010000800060400000000410000001c20830000042000000410000031040800000420800000010800010401440c20820400000810830001020860060010000000431000001020820040000800000400830011ca0000000470c00000412c20010410000831cb1400000410860010010000010020030000050020012800000060010000001050010000010000cb0820030000810000010020000000040020800800010030410000011020030000050060010440000060810800010020030000010c00c41000030001450000011010000000410030c71c40050060410800c10020031800050020010800000020840c00001020080000410000450c20030000810000010020000400022021072800060400400000400850c00011400000400450001010400000000830c00010400001c10050c00010420000402810000010400000041010c00810420000400850c000114000004100300008104200100018b1800010400030c40850c00010420000400450000010c800300700524018104200304108104000104008004a1010001010420030000820c00010420000420050400050420000410890000010801430021000000001400800050400410001000000410400000c02401800010000050404000000410400c10020800000041400c01000400000010400010c20400400010000810000000000410400c00021430800010800010400c10000410400010c110000000700008014420b0000010400010421431400030401812400800040410800c00ca0410400010800060c20030000410400c10021400000020c00400401010000000020000000800010410030000050800000420000010040000010410000000423800001002420020002000000410000000420800001010890000042000010410000030410400000000400c30000800010410030000440800001040810010030000000410800010450800001001420001022000010410030000410850000420801830040800010410c800028104000000004200410010000004100300000200000104000000000100e0010020010000050000000820030030010000470400000000410000011420070000010000000080030000440000010820000000010030c110000500004300000004000300000108610300200000004100000114200300404104000708000100004b0000c10470000000010020810020080400470c00010820030011c10c61061050000000410000c104000600004000004000b1400010c00000000010c00040400000c00880000010400000440810c01010400000000020400011000000480050000010420000400821800011c00000020450c00870420031000070000010400000400011c000104200000008b0400011c20030410810000010400010420050400011c00000042020c00070420810c01430000010420030420820c008104800000400b2000401000001010000c70001c00000010400010000000800010401800c00400000040800c10020401800410000010800800000071c00800001400001810400430000c00000010400010421031800010002000401830000030800810000000800410400011021010000070801800c20430000c10000060801400000010400011000860c00010400400c10830000020800c10421001800010000010040800000400000030010800000820020000002c00010010000040420400001020860030010800020400000001c00000000410800000001c00000410010011c20800001c21430000040800010400000030441400000c70820000000800060011430c00850400000410800040410800000400000020470000000420820000052c600104104000404224000010208000300100000110200100000200000108000100200100000000200000000500200114000700004100000104200300000100604028000000a0810000010010050000010001010870030040811800000420000000050050041400010000410000010050030000412020c02800000010810c00010420030000050000811000030041410800010020001000410420060810061000400000000850000011400001c00050400010400000403810c000104000000a0020001810420000400450c00011000000440010c010104200000008b00000104000010200514000104200104008204000104000000600b0000410420000401811400012420030440050c01010480000000820000011400001440011800010420030401c50c0001040083001085 = true := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem ow_2 : outer ([2810, 2882, 3289, 3899, 4233, 4721, 5153, 6374, 7740, 18233, 20098, 28730, 29114, 33066, 36204, 36806, 42462, 42596, 42681, 44644, 44807, 45054, 45273, 46076, 56444] : List ℕ) 22 84 0x100300000408000104400000300a1400000420000010010800060400060001c20400000832c300000120600000200000304308000010108200000008000104000d00a28a0000000420800000040820040410000030440800002820820040010860000400800c10420400001c11430001020c00010050010030c11400000420800040000830060401480001ca0000000471430001041460000420000c30451400000c108200400108000104008500210a04000004208000104408a0060010010031c21000001020820040000860000410800c304a0000001010c30001042c00010540000031ca14000004208500a00100000100200000000100200128000900600300000308a0030000010020cf0440000000810000010020030c00050000010800010011c40000031020000000010030c114200b0060410800000010030400021421842800090000810000011020010800410000070840030020810801010020020000010020811c000100204b0c000310a0030403440060cd0c40000000810000c100200310000320000010000500a1c20c000310a00b0000810020412c201100604108000104200304000d0c210104000200008100000110200f1800450400032c400b0010810801010020000000010020c11400090000400000400973c000114000000010b0c00c104000004008300000104000004a00524010154200000028204000104018034a1010000010420000400820c00011400000040050400830820010c03850000010402800420852c01810420000400850c00010c20832410050000010420090440810400010400001ca1014c00410420030400850000010420830420020401811c200000404b0c00010801830ca10f0000010420000400830c00011450001c10050c00c42c20030c128500000104014304a0810c00810420000400820c000110e08118a0050000010420010440822400011400000020490c00001400000050800410001000000410400010c01001400050000800800400000410400c12021401800010400011000800060030802000c10400000010800842400000000410400010022830800050c00400400c100310b0800010021401800010000811821080040010400c00c20430000040802492401000000410400810c20410400011c00800c10030020410400c10021401400010400013c010100200508000004a28300000d00008f0041c00000410400c11021031400031c02402400490011830800c10c50401800010400811020150060010400c00012830000020801410400c000000000000a00038000004100300000108000010200100000300000104100000304214000010008200300f0800010410030000420850000410800090042000000420080012810400000001423400000800010410000000440850001070810010010000020422000031052460000400800020421400000410030000450800000420850c90042000010412c00030410410000000420011000800010410030000450820000410800010030000000420800030810800001001420891052000010410000040420830001070890030041400060420c300328104100000138000a0400c000004100000000300000404000f00000100000100200100000100000014200000100100000710000100004b0000015080030040010060430020000400450000011410030000010001811070030000810000090400000000010850030080110400420000010820030040c10400400c000104008700000114a00700000d0003c100a0050000410c00010820020040810c800d1010060400430000c10400030000010862830020000400470c00011420030000410000410800010000810000c024200b00100508300340800804004b0000011420030021412060471020020400850c000604000708004000000000b0000011c00000400011c000104000004040b0400010400000040810001010400001c00070400011000000441c50c000704208000008b0000011c00000420850c00010420030400021400010400030000010000010420c00c00850400011c20030440850c01040400001c40020000011400000440451800011020010402830c000104200304108500008104214010400e1400010800030400010c000704218300008b0000011c20000440810c000104000104200704000104000004a0820003011420800c00513400011020030420850c01070451891c10870c00401001801011c00000c00400000030800810000000000010401410c01000000010800000020403800410000040c03800000020400810400801801810400001c00800000070801c11021030000010402010c02c50000011c00000000000c00410402031812810000040400c10c20431840810000000001c000000708008110014700000204004104508500000108008004210014104108020f0c01450000030400810000030801010400001820400000050803c11010430000010000010c01010000011400800021402c00450400431080890000020400c104208318000100300100408000604000000000a1400001c20020000001800000010030011020400000421400000010800010400000021c50000002810820000040860040410000000410800001021860010040800000400050031c40800000450800000002c20010011480c408a04000004108300104108600604000000304a0000001c20820000052000000410810032820800000423c000104108300104000618305014000010108200000008600600114000004a0400001c21460040410800000400000011020000000460800090051c50010410410cf1c538000018108f00100100000108200100000500600118400000200100000500e0050000010000c128000300008d0000010410000000050050c04000060030410000070020031800010020010880000060841c00011020010000010000440820010001c10000010060000400422023c71400070060410c01010420030800050060010400090040810800000050050000410400c91020150000850000011020020400040030c71840010010410800040020031800450020012800000060822001010420030000010000c52c00030001c10000010410070400410421800850052800400000400850400011400000400020001010400000001411400010400000440051c00011c20000400850000011000000060012400410420000400850c000104008004a2050001810880010000850400010400031c600b04000704200004004100000134508500a0021800c10420030400850c000114018004a0010001810420031c038b1400010400001010851400011420000440850000010801831c400b0402810420053400850c00011420800410020001011c50030000820c00010400011840012400040420000401890000010400831d23050000c01401400050400811401000000410400c01000401400010800010401000000410400c10021000000021c00401000000000010400010c21400c00010001810000800040411400000c20411800010800060c02010001010401011060400000041c00c01801070010010800010021430400050400411800000060410400c01062451400010000892801030000450400010010800000051400801400410020010400810c20431400050401412401000060443800c00021431800010800040400050001810401c110a10000000100018004810500000100200000400000104100300400114000004000000900408000104100300004208000010414100600014000004100000304508000000004600000408000104d0000000450460000420800c100500000104100800028114000004008500400438000004208000004508100010114100004020000104100300410114500000004018100408000104120000004504000010708200610800000004100000104108500010008e0090041c00010451c30000450810000420803c604008000504100800004214000000008500100114000004208100000400000404400000000100000110200500000700000114100300300200418300800000004100000114200600000100000710400500004b0000011400000000010062810000010400471000000440030080010c02440450000000410000011420030040450400030010050400420c01052440000000010030411020050400430000011000030011c50861030000010000410000c104200f0040011400000880030401440000010420020000810040c10020090400471800092810030000010c60471040000000810000011400030000400000400851400011400000000810c00431400000c00050000010400000440822c000104800000020b0c00010c00000410050000010420000400030400011c00000000450c00070420060c03080000010400000440810c01011400000000021400012c200304a1050000010422010440821400011c00000010110c010410218d0c000f0000010420030400850c00010450001c40471400010800030440810000010400c00400051800010c80001441020c00070421811843850000010400030440020c01011420000000030800400000001010003030002800000010400011001000c00011400000c00c00000020800811001401800410400011001000000050c00c00040400001810800c60c01400000010400011000031400010001400401c30000030800c10041001800410400010c22c50000030800801002030031810401032800800000010400010021063800011002000c804300000b0800811000000c00410000810800890000071800c00441030000810800040040c00000010400811001030c40050402000c02810000020800c100410008000100000000414000000c0000030010800000c200200000508000104000000a0420000001c708300000408000404200300010b08000004108000400008000004000800204a0800000421830000041860010010000030431400001020820030010800060401430c00850000000412c00000420c20000470060011860800001020820000000860010401400060472000000850830000440800060020003c340e1000000410800040040860000400840031c10000001c20c30001042c60010410000030421400001c20800030010000010010030000040000012c000500600100000010200000000100e0051840050000410000010020030000010020c704200000208700000310a0010000070000c10840030020810800010020001000050c200108000700004300000110e0030000410020c02820000010810800010020030400020000811050010041810c00030420000800450050030c40110000410001010020030000011820412800090030850c00031010070400410000c11840050060810801000020020c00050c20071c80011000400000000810000010400001801072c00010400000400830c000104000000a0050000c11420000400450400011000000421010c01810420000000850000011400000470051800010820010400810c00010401830010820001810420000400850c00011420010410030400870420000040870000011400c01100410c00010420030400820c00010440830020050000410c20000442811800010400030441050c01010420030400820000010c20801840050400011420030411850400010401800c20810c00000800800011000001800c00000410801c10c01400000020000810c000000004104000000204014000508020104010000000104000104e0401800011400002401c00000410400c10010830000030400412400810061010800000c22400400050000830840060000010400c10c21431400011c00000000400060410800010c20470000010400810441030060410400000021400800050800441800c10000010400c10c70810400010000802420000010410400c11021430000020400c10401030000000020010000800010410000000050800001020060010042000000410000030810800000000400000080800010410030000450800000410810030030000010420000000410400001001421840000c00000410030000440850000430800000041c000104208000304124000000004200a1020800010410000000420850000c20811860040000000410830031090410000401400000402000010410030000450800001010830010040800010420c00030411830000000420c50471000000410050000010000010420030000010060010080000000040000010820030020010000471000010000450000012400000040020020800070010000410000010820030000010000011010000000430000010450070000010800c30020030400470000010420000040810451070c00010000410000491000030000050060010020000400420c00001420030030410c004608200504004700000104100000000108a1830050090000410c00010820030001c10060010400010400440000c5140006 = true := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem ow_3 : outer ([2810, 2882, 3289, 3899, 4233, 4721, 5153, 6374, 7740, 18233, 20098, 28730, 29114, 33066, 36204, 36806, 42462, 42596, 42681, 44644, 44807, 45054, 45273, 46076, 56444] : List ℕ) 21 106 0x100500000010400210000800000104100204400100300014500500900a0000c108200304008500100004100004400000010004100800318100000004000318200400000104100004308204500014700200100b0400840410031001820060000410020460043c01801ce00300004a0c00000820011460000000010410000440843c50000400080012011400412c200004308500600004100204f0020400800410040012810c00001080050c00100000010410020400860c100014700200a0002400c60410033593850050000400000420841401001460000030810c00001c70021c500500000104100b04408214500014700e0010170c018110200304008500200004100104d0002001800410083430490c00000400852414040000000400001001000000010401000c004200000d0000c02401470000410400000010820400041c20400400020001010400c00041421400000010000801040000051400000011410000010850861402c00000410400001010451400040022000c004500004a0880c000114208000104500018100800000104018004a28200000000238300010200004104b0000c11410c00041c20802812800001810400c010d0451800010420001001170000041420c000104200000434508c24400800004104000010108e14000000168004010200004408400000114118000104b0001411000000010402000c10820000010823012401c80000410420000011020800041020400c40050001410400c01cd14b1400000020800400910050151c20400001400001010400c000004000004418014000004000000a0800800401403800c02002410010800000441800c00000401811c11000010020c00000450000c00003400050400000400010480001410802c00c004e0001040401410011000000540800c01040411060002000850010c30003456802c00000400010441400c000d0400000410000001821421400c50000410011c00040411000c01000450010d30801410021430000450400c000114000604020014000104700300a08008000004e2003c41001810010800000440000c01070421830c10000060011c30001411003c000004000904240014000704300004a0800c00c21410c00c00402010010c00040493800c00000461810045000810021c00000450060c00010000030020800000470000010020430000450000010001450000410000052821400000413830040010c80000430000011000830041010860000000c000004700000500414f0000410800c10162c30003410000c10420400040450040030001c90000430800c104e1430000c11860071022c00000450000011001430000440803010000810000411000c00021400010411000031081450000420000c11020430041c10060c300408000004708000510a14b0000410800410440c50001410000011004400030450830030000c10000440800c10040830041c13802401142c00000470000011020430000420000c10082c30000412000c904208000004108800610844500004b0000c10401430041c10860030002c200500000600404000900200a0000001c20030440040000000410000430030000000420020000010050011410040c40020000001c100304010400200604d00000300a0000001420020440000c00001000050430021400000470020090840170010440001c32051400000810020430040c61060410020000010000001c20033401050c00000410080414041400000420000050800030c11400080c200a2400001010030491020c60040500000030830000000c20020440050c000008100304300204000004700200008100200104200834320b1400001c10020410800c310304000000f00a0000000c20031040442c000004100004338214000004200200400a0060411410080c70050400000810030401040c60000400c00001021801801400000c00c80000030800801001420000010001000cd0800000011ce0000001420800410802000c71450000010420800c00020c00c10000000010480000020860c000010b0000000400000501040000010820001004420c00440021832815c00000040420c00040821801011000000c11820000070820801000020000010020c008428200000118800000104b14004008000c0c30d10000030420800401021801810450002810800000040820c000114e0000010402000c70850000010820001000020c00440041433c71480000010420c00c41021800801400000010440000070820801001420000050423800421000000010c30000011430c00411002020c11c50000040420c00400400000400800c60001400800410001c01801000000c43801c00000400013c410014000204000004008008100008008f0072000400810400000c20800c200014018004a0400001820420000400800c000004300304b0000c00030c00000410802c10020400831461002c02810420010400800c600014008004a2000801020830000041c00400010400030c21000c000204000004a0400010001440861c20002400410430000c40800c60071401800411001401820420040400800c00000450011c41000400071400000442800810020800c300e1004400c10420040420800c400014008004a0000001820c30000c40803c000104300310b0800c00020400000400800c10001080821ca2004430010000030020430000410060010011400060410000010020c30000410000041800c10001c508000100a14000004400600740405d00a04108000100214300004500200128008000404208004000208f0000410000c50421c500004108000100138000004d2020471004c10010410800c31021410001c50060010480400020410800c100214300004110000f08014900010508000110a0400000410030c02840850030410800c10020c30000430820012810c00020450800c310a2cf0000410000c42820430000410800010021400000442020c14001460060410800031021430000c10020011840800040410800c00020830000412c004604420500014b08000110150000004700e0c30940400000020020000c100e04600200000108200300300100100004000218100000000104100304904500000014700900400400004004200004308500500004100204000400018104100300008a0c600004d0001c30100400041410080431820000000800020021000c00800410030410850c30001410080410040001812c200000314120600004200210a0850c00010410030400820000000c40030090030400800420000c30850410001400020491000001010410030040810c50000440020410041400020c10000430510000000470020041172c00400410020400850c500014100104000400018110200300318a0460000400000c20800c00010410030470820000000830090010011c00000000800000080000410400c00001421400010800000c01080000810400000c204200000000108014004b0000010400000011420c00040420402401000000410800c00c41811800010020020800020000410400c00011020000040c20c00401080000010820000c10421400000050802440820000410400c00010420800010820060400c00001850451c00c13410000070060801030080000010400000c11421400040421800001080000420850000c204e1800000810050c140b0000410400c00010820000011420402400400000010820000411410c00040050800810030000410400c010114214000108200104010200018704300000a0460000001cb0802842840000010401400002c00000413800000000400c00400804410001c00000440800c00c00401891c40002400020400000450003c01001400000c00400410010800000410800800000400010441001410010c00000011800c00003421840c01000000010400000420800c00810410001c300004100210000324a0002c00000403830403404410011c30000420400c00450460013412000800020400010410802000000420000042001410012c300004a0800000020400c90440001850010c80001440000c00c01020820c00800400010400000450800c01010490001c20400c100208000318118008000004030104e1001410011430000020800c00840411841030000000020400030450003c00010000010000810000430000000000430001cd0020030020c00000410000011021430040412000070002c500004300000d00514000004108e0010021450000470000010410430010c100614700014000004100000110004f0000450800000082c50000470800c11021400000410800411002c500004700000100a1430001c108414300a0c00000410800c11021430040410000070400810000420000c50400400000410820010020810000450800001021430040c11400441063c00000410000c10021460000410800030042c50000440800c10820400000410060c10801410000470000090400430011020860030101400000410800011020830040411800001082c600100100000204200018000500000004100004000200b00004100800300a0000002c20030410810060010400050420060000001c600200300000000610100e0c90070000000410020440840c30000450000010010c00000820020400050020010410000460823c00001420080040910c01060400031030100000000410020440003c50001410010030830400001020030440840060010410000430041400000c70020000410c00040410050c01050000000410000410810d708004000500200a0400002c200210900000300104100904408a0400001c200f0030840c00c60420003c300e0000000410020400841c20000410040010410c00000820030400850060000400000400420000010001400400400000010800800000020c00410400003410810000040822001001020001810000000c74050000010420000001060800000401000c70850000040860c01000421800410000000c11000000031c20800000020001010410430020c10000010450001010821800010000000c628500000208208000014b1800400420001012c40000070823800410420000c100014608418000000104200010000e0c00040420400410410000010850c00011021800410400000c10850000041c20800001420001800440c31870880000010420001010421400010002000c728000000308208014000b1800410410003c10c10000070820000c01c00000440800c00003400000441000401800400000000800040000c00802420403c00011000000410800c00000401831ca0002400820400003402801410000400040430001401820460000440800820001403801071002c00010400000403800c00010480810010800000421430000410400410001000020420000c010604200034008014600114108034a0001400010800040440800c00000401831ca1000400c20420001051801810010c00060424000c018204e0010010800040001451803c50002400010400000401c00c00010410830430002401823430000440800c100008000304b1001400850420001450800860011490800cb1003460010000000022c00000450000040000c900004100000100e0830000410020000402c00010450800010011430000440000010400410021c108000500208000004500200328414f0000420800410021410000410060471804c000304108000400a0c50000410003c110008300604138000004214000004500c0071000410000410800c10060430000411020c708208000a0450800010021430000420000c12800c50021010800c90022c00000410020010803c600004b0800c11020830001c100600004204000104108000500114f0000440803c104414d0040412000410020800000450030061804430000410800c10050c30000410020c728034300300400100004500000900000000104100804400100000034100e04300200018104d00000008a0020001420013440050000000410030413820060000400020090010001813420030430850c000008100204a0000401840410020040810050000c200510100400000014100004008204600004700000000300004104100404404514000004000504100438010104500300308100100014200214f0000400000410030431440c50000470020090840000c11c20000400850400001410010430020c018504100000008200300004000d0440041400001010030410850c60000470020090000002810410081841812000000810030411441400000400401401030001010400000000820000000002002401040000010400c00010820400011c50000000000000410401801010450000030021400401140000411c000000104114000408204c3c00c80000010400c00c410218000000200008010200004108b0c00011420000040420800c400000018104000000104e0c000400254210010c00000104200000134108000110500014104300004104020010a0850000000010c02401040000411480000c114214000408e0835840000000010400c00c50421400010c20000001080000440840000011410000040420400440c80001810400001010451400000023810801080000010420400000400001010800c00000401800440400000000c00000450000c01000400030c00800410010c000004a1000000000400020044001400010400000450800c00001401000400000410010880002411002c00400430010c40801410051c00000450000801021410c50c00802400010430033420800c00000400000441000010021000000050800c00c10420010c00000c10011400000411002c00800452011c43801800010400000440000c00051401800430400410010c40042451003c000004e0023c20801410051c00000450800001021021040000000400010430011810800c00000400800412002410020800000450000c00010000040020c500004700000100104000404d0000000002c100004100000d0021430001c10820010080800000440000001000430030410000030000c10000450000010441400000413002470042c50000410000c110204300010508600100014000004b2000c500414b00004110004f0422c500004300000110008000404400e0c000008100004108000d3421430001c10800010480c00000420000c11020430010410802430001410000470800010011400040412020431052cd0000410000c10400430000c50060010020800000442000c00840830000411400061024c30001c50000010420400040420853430002c00030010030031400040520020000001c70030010040060000420003c10100000001c100204400000000110100300400100000004200004008400500204100004000b0000000820020040010c60000400090c20050400000c10030490440000010470010031431400000420020410000c60061410080490020000001050030001012c20000420000c30870c000014100204000100010108000400f0020400000420020410840c30040410080430440000002c20020040800c31000410020c100a0400001c10030401020000010440000034013c00000420000440050c500614000804000b0000000830030041043c6 = true := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem ow_4 : outer ([2810, 2882, 3289, 3899, 4233, 4721, 5153, 6374, 7740, 18233, 20098, 28730, 29114, 33066, 36204, 36806, 42462, 42596, 42681, 44644, 44807, 45054, 45273, 46076, 56444] : List ℕ) 22 127 0x200000700000d04800600000100000100a00300000100000004200000100100600714001104004400000108000300400100208700d00b04004700000114200300000100010110800500008100000104200200000508400338401104004d0000011020030041010460400400001800830c000914000f0000090003410020010000410c000114200b0040c10c000d1080050400420000c10450030000010860c32840020400470c000108200300004100024110000300408120004004000000100508200b00100d0400470000010820030041c120000710800508a0830000c105a00f0000020001011040050000410c00012820020030813861870c00010400430000c11000030040010860400020000400450c000114115100004100004108600500208a0000c944200b0000010832831c80080400420000010821430021c10460c72800021440870c00c414004f1000401801c00170000010c00002400013c00013400000400820400010400000010850000410450003c00051400012c00000402050c00070421800c02820000011c00000420850c00010400030400051400010400031480010000c11420800c02031800011c20030440820c010704600000108b0000010c00000400451c000110200604010314000104200304a0810003010400c01c20070400010800030560010c01070421830c008b0000011c20000440850c00010420010442020c00010400000000850000010421400c00452400012c20030410850c00870401891d30022400011c00002440013c00010820010401431400010420030440850800c10480003c420f1400010c00030403820c00070421000000830000011420000440410c00010400050410170400010400032460022c019f1420c00c008b0400010820030440850c01030480011c41140c01001001801811400000c03800000030800810001400000010401010c00800000010800000020400c00410001470801400000030400810400001801810402403c00400000070803c11021030000010400010c01050000011c00800021400800410402031882d100000d0400c104208318218100000000018000000508008510000f00000504004104e0c50000010800801020401840410800060c04050000020400810061031801010400802440800000070802011020430000010002010800810000411800000000000c00450402031011410000040400c10421031840811c00070c004000004708008d0131470000010400c10ca1050000010800810424401420410002043401cd00000b0400810c00030c01810420000020c00000050801c11011030000010400010403450000411c00810020402c00450431031c40850000020800c13020431800010030010040860040400000030130000001c20020000001400001410010032c20400000422000000040830010400000030451400000810820000040860060010000070411000001c208e0040010800000400030027c400000004508000500008500110130808d0870400001c108300304208600204800000004a1400001020820000053800000010890011cb14000004214000104108e0010400081831c60000000410820080000830060410400090430400001823880040440800000410000031c20800000470800000051c30010011040c40421000002810830010410860030400080020410000000c20821840003800000414430030840400000423820040440850010480000c31ce1400002810820000020820c600114000004a2000001021ce0010450800000400050013540000000470820100002c31811010410cf1c320000004108600100100000110200308000500600168100100600100000900600f0000010000c90820050000870000010420000400050060c014000300304100000d0020031800010020010400070060821c00011020030000010000c710400b0001c10000011410020400431021c308400d00c0410c00c10420030c000500600128000000208108000000e00500004104004128000300008500000104200304000200c0c540400100104108000710200318004500200128100200608d2000410420010000012000cd0800030001c100000100e0000440410421000c000f0030410c00411020031800050060c10440090020810800051460060000410c00c308400e0000850002410410020400052030871c000900204108000d00218318004500200128000000408b1801001020030000010000475840010001c100000104608b0400422023c72c801d0400400000400850c00041401800400050000810400002403891400010400000410111400011c20000400820000011003800040010400c10420001800810c000114008004120500018108e0010400940400010400031040030c00070420000400430000010400861c200b1c01810420030410850c000514018004a1010000810420030003823400010440000c21050c00011420000400940000010801411d00092400410420053400850c000114008004a0050001813480030440850c00010400031410810400070420000405810000012480830044022000c10420000400850400071401800410030c01810420033401c31400010400037c20055400013420000440450800013400c31c71012c00810420031400850c60010c408004210200010110e0030000820c00010400001860110c000504200004028914000108008d04a0140c00c01400c00050400814800000000410400c01002801400010c008304010000004504000100208000000510004010004000200104000d0c21401400010003410001000060421400c00c21430400010800840c000100010104020110104000000d1c030018811100c0010800010021411400050400812400800040410400c010e0451800010000060805c30000450400c10021400000021c00803400010010010403c40c21430c000304018104110000604d1c000000228308000110004f04020500018104010124e0800000010000c01000450030010800010c21430401850400810000000060410400c710e04f1400010800890c41150000570400010011000000451c00871400c300a00104008d04208314000100238108008000404b3800c00c20431800011000074c00030001810402010062800000020c238304412100000100200500308000104100300400214600000000000100c1400011c10030000420800001053820040000000000410000030450850000c009500000420000104d00000005d0420000420800c300520000504100400f04408000000004d00900a10000004244000104508100010114200910000000104100300414120500004408024a00408000110120000004d04000004714200f1c30c000004100000304208300000008800200408000134608300304508600004d0801810400000060410060046423400000c30830010013000000420800000450420001011410001c420000104100300434a1460000000420430051000013412030030440800003470820161000000000410021c10410850001010850090022000c12851c000004104600004708030504308000604100700028214000000008e00200c50000004250500000200000d04e00b00000100800110400d04000500000108000300300500610300200200004100000108200300000100000710800504038b0000011420000000010030c10000011000472000000410030020011420431100090000810000011400030040450400070880010400470c010d0440020000010002413820050400470c00011420030011c40843c30000000000410000c104200b0040011400001010050401c20000012800030001c100e0410c200918004320000d0840030000010c008b04600200008100000114200300404508000300000104004b0c010604c00000000100204110c00604404300000010000300410204619b20800100004100004114200f00000118024708400304338b0c000104204200050100430100000918004720000904a00300100114628d1050000000810000011400c30000400000401071400011400000400810c00c73401000c00080000010400000400852000010440001c020214000d1c000004c0050000010400c00400021800010c00000020540c000704b0013c04030000010400000440810c01011420000c000b0400012c20031403850000010420810440853c00010c00000560010c00431401850c01450000010440030440821c000104800000404014000508000304408100000104210004000b4400011480001403850c00c40421811c138b0000010400030440050c01011400000c00821400010c20033421050000010420010441821400011c00000040410c030708218c0c000b0400010420000400852c00810460000c120b0c000d0c00030410010800010403120400850440011c400024d1020c000704e0091991050000010400030440810c010114200000000b0800400400000c50000c30003800000010400811001001400013402000c00400000040800811000001800410400811000800000071c00c00011000001811000040c02c00000010400011001032c00050001000400830000030800cd0041401800410400410c20c500000708008010200300118b0403832801400000010400810020860800011c00000c12c50000020800812400401800410000013c01c10000050c00c00442830001810800cf0040000000010400811020031440050402000c004100000b0800c50051001800410400010cd0a10000070800800c02030041820001030800800000010400010421035400013400470460c300010d0800810020000c00410402412801010000071c00c900a0430000811420030cc1400000410400811000430c40050002000c02810000020800c42441401800010000000042c20000450000030011400000c20020090010860010400000040420400001c308300001c0800060040080030c61400000410800040000860001000080011ca00000028214300000408600104100000304430000018208200c0010800061001440c20820400000410800010420c300000700100304310000004208200400008300104114000a04a0000001070830003440800020420000801c70800000410800040010850001002c50031c10400001022c30081051860010010000030421400001c20820030000800060411050c928a0000000412c00000442c70000440000011ca08000034208200000508600104014400204204000008708300110108000600d0012831031000000410820040000830c010108800304a0000000420c30c03042c200104100000304b4400000c208000300100000100200304000200000108000900600100000010200108000100200b2c80030000410000010020030000010020472800020060850000031410090400040000c110400300608108000100200018000338200414000900004200000108a0030001010060c02c400900108108000104200304000b0000810800010021810c000328200210008504e00d0c100b0000410001010020030000012020c70400000030830c000310a0010400410000c109c0030020810800c00420030c00051420071c000f00004b00000110600300030104604328200200c0810800010010030400030001811000030061c10c00090420001801050050db1480050000410001010420030040011020800800010010870c00031421880400490000c10c400500408108004100200210c0050c200928000908004000000008b0000011400c01401052c00010400000400830c00010400801ca0020002810c20000c00410400010400000441c10c008104200004008b0000011400801040031c00010820010401420c000704018300610b0000410420000400850c00010c200904a0051401040420000c408200000114038034a0411400010420030400850c00010440810410050000812c20000c40853c00010800030411022c018104200300008300000115408024a0052400010c20030442810400050400801ca0810000810420000400450c00012c400c0440030c01830420010c10910000011403000c41092c00010420030400820c000104808300a00b2400411c20000c42853c00011c000304a4011401010420000400820830011420800420050400012c20010440850c000d0401831411140c00002801400010c00000400400000450800030c01400000040000810801000060410400c00020801400052c02441002c00000020400c104a0400400011c00802400000010410400c100214300000d0401813000c10040810800000c20400c00050000831414060000010400c10c21031800011400800002c00030450802030ca1470000010400810450050060410400800022801400050c004104010100000b0400010c224318000100000008204000a0410400c11010830000040402410c01030061810802000020400400012000841080030000010400c10020830800011000801800c00010470800030c614f00000d0000812841050040410400012420400c00030802492402c90000050400c10ca1031800c11c60870040000030410400c100214300000204004104008100000000200300008000104100000000a08500010300100100400000004100000108208600004014000200a20000104100300004208000010108900900414000404200000304104100000004228a0000c00000410030000440820000440800000030000012822c00032852400000400820011022c000104100000f0450850000cb08824900520000014108300328d0460000071400090400800010410030000450800001010810010040000050422000000493850001001420c20c72c000004100300104208600004708000900a20000108208800328104000000104200a4000c000104100000004108200010209a0460030000001012c00031440860000401420000482000010410030040450800000410830010022001860420c20030460450000080823ca1c010000004100900000100000404000300000500600100400004000200000114200300c00100004710000110008700000104100700400900408000a0110000410000010820030000010060012c80020400830000090400070000010800430020010400450000012820000040810403c70c00050000410000c550200300000500200104100904004d0c00001420030020412400c710200518008300000104000200000b0831030040050000410c00010820030000c10000011000000400820000c114e00f00c0010800831040030400470000010410030040811851802c50060000410c00c60400030000010060010020010400440c00011420030010410400440800050800850000c128a00000400208214314700f0000410c00011421830001c10062410410090440832000c004000f0800400003c00110c00010c00000400010000010401400001021400010400000440850c000304000004000e0000011000000443941c00010420000c02831400011400000420850001010482091c000b2400010400032400010c00070421800400420000011c20030040810c00c10400011c20071400011c000004a2050001012c20830c02832400010420000410850c000704218004a2050000010800032400012000010420090c010b0c00011c20000410420001010400010040020400010400030440850c00071421000402030000012c20030420890c00410420001012051400010c00000400010000010423890c008b04000104200304a0810c00030400000410021400012c00030041421800c10420030c00831400011c20000440850800810480c31c72140800c01401801010402010c05000000031c00800000000800010400030401400000050401812421000000410000000c02800000010800813001400c018504004100008000000d0800c00420431800011000860c03850000030400810000000000410400c01822810000010800010420431400c10000010801000000021c008010728f1800010401030c20830000070402010010800020412002000c00490000010800890000030801810402011842800000040800c010210318100100000404014100000504008120a10000004204004010a0c80000010800810421430c01810402010000800000031c008000000f0c00010400830c22810000070403c12420400040410000070805c10000010800040421431401850421011c80800000020800c110228318000100e00400408000104000800300a2000000420000000000820060010080000420400001c22c30040010860000400000030570000001c108200000408000110100100d2834400000420800010050850060400080031c42000000470820000001830000010800c304a0400001c138800004108000104000000210100000004208000300508b0041010440121c20800001020830040510860000420000c10451400000810820000005000010013890040ca0400000420800090440830020400000000420000002870820040013860000410800830431400001c11870010440800010480030031c62000000420800000000830060011480090840400000421c30040410860000400001820500000001c10820000022c00c134104400728144000004208300600b00000104200100000100c0011c40030020010000050010030400020023c32800000000810000010420030800050000071000050011c100000d0060070000010020c10c20050060452000000820030400070060c40480010000810000010020051000452000012800150030820c010104200000000100304114000900404108000710a0030400410421090880090000810001011420011800052000000880030021410800040050020000410020c12800080060471800010410030400020060cf2800000000810000011420061800430400070c80050010850c004124200300000100e0c118200100204108000000a00304004b2423c10400020000810000c10420030c000500008758000900318108000d20e1800000410020410840150000400000400850400011400001c000204004704000014038100000104008004a0021c018134600000008b0c001910018010100100000104200004008b1c00010400001c20451400c10820010400850000010400c00440050400810420002401820c000124808304a0050000010420030400820c00011400000010010c02850420031003850000010400830421053c01811ce0000440450400070801831ca2080000010420000400811400011480000c400214004134200304008500000104018305000124018104200000028b0c00010c008f1011450000010420010440850c00011400001c604b04008704200334038300000104208004400518010114e0000400820c000514018114a0012400010420150400823c6001040000001205 = true := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem ow_5 : outer ([2810, 2882, 3289, 3899, 4233, 4721, 5153, 6374, 7740, 18233, 20098, 28730, 29114, 33066, 36204, 36806, 42462, 42596, 42681, 44644, 44807, 45054, 45273, 46076, 56444] : List ℕ) 21 149 0x400c00001021800811000000002d40000030800801001420000010000c00470810000010c500024028b14004034004038a0c500000b0420801000021801010400002410400000040830cc00010b0000010400000c71020000010820000000422c004400b1431020880000010420c00440821801803000006c328500000708208010000200000d0453000ca2800000011d10000010420c00410800060c12cc0000030420800c010218018100550000728100000208b38c10414e00000004004005308400000108208010000214004404220328714000000a0420c000d1020801811c00000c10420000040820801000420000040111000c20820000013880800017033c00403402031034c50000010420800400020c31810450802842800000070820c400a1080000010400000ce2c50000010820002400422c304400e18c0814010000020c20c00c41021831803400400130c50000070820801000020000010420c00440800000012c308000110b0800412c00020ca14d00000d0822c00400400000400800c60000c008004a0000001800800002442803c00000400033cb1000c00020400000410400c110034008d0020001800c10400000c40800c60001401800531000801820420000400802c00400430012420001400071400000442800010040803831c53800c008104200c0440800c60001400800410000400822c30000051402400012410033430802c00020400000400800811000c00841ca0002400410430003420800c601404008304a2800001820420040410800c01002c50030420000c00072c00000410402c10023463160101002c02810420030400800c600014008004a0000801822c30003442800400010400011021000c000204000004a0800011000880821c50000400810430000c40860c60071401890410402c01020420040000801800c00cd0032440002400050c000004428208100d0400830074004400410420010410860c30001400920420000001820880000c50803c00013c80030cb1000c00020400040400432c110016108600a0002460010000030021430001c500600100108000404100000000209d0000410000091002c90001c708000100a4400000c400300728c0430010410800010021430000450020012801400020420800c30072c80000410000cf08444300004108000100108000004314224028008900a0410800c61020430004c100200129c1400060410800c10022c30000410800010400c50001c508000128214000028200e0c31042cb00c0410800c10020c300004550200104008900404b0800c010a0810000410000cd1020430000410800010022c200004b4420471c01410010410800030421430003450060010841400060410800c100214f0000413800c92802c30001c308000104104b0000410020c028509500a0410800c10021430800451020010800c200604408004310244f0000410000030441450000410800010020c00000422022471002c800a04108024d1021410800c50060010410430020410800c000208300004d1400461001410000c708000164a38200034b00e0c708450200000500500014a0010490040000012c200000400900600004000010100500000104100304808400000008700900400a0002800420083430810050060480020400000001010410030000810c20000430020410034400041c100004c0960000012c000200610f2c00400410000410820c500014100904900400018108200300328a0410000480023ca1000c000104100804004200000035300100f0010400800420000c30850c500c1400020421040001810410030440850c60000420002410051400060c10080432810000010470021c41c020030004100c0400850c20001430080400020001012c20000040813c60000400020c308e2c000104100304f0820000001570031c900b24004004200010108504100314118204928000008104100304008a0c500004d0011cc0040400022c10000400420000012401420021011800c00410020430850c50000d30890490040001810c20033432813c60000420002c110014000104101804008400000008308e0410033c000000008024000b0000410400c00002820800010c00000400c000018a04000000108b00000d00b0803c004b0000010400000c10821400040421802401020000440800c00ca44104000008200d0400030000410402c00011020000011c20401001000000010820030c11420c000400508000108b0000410400c01010421800011020060c02c80001820482000ca0420000001c108028c0110000010400000011420800040428400400c000004108b00010228e1800010020822843c20000410400c00010820000041c22402400450000010830830c114104000004508028b0020000410400c000128214000108200604010000008404500024a10e00000100e08008328b0000010400c00c11420c000304220000008800304208b0c00c404e18000020108c0c10130000410401800012820000040c20c00400c000000108b00304114214000400508024410b0060410400c01010821800013420892402c200019604320000108100000014b08029c0030020010400c00000c00002410000800000401400400800410001c000004a0400c028004000d1c40000000022c00000450801801001400000c42801410013400000450802c000004020904b0802460811c80000010000c000004218a7c01400800011c00000450800c01010510001c300014128208000404e3800000000400810451004410011430000420800c004704918434a2002400020400030450003c00001420000000800410011c300004108008000b0400030440000421811c000b2490400c00c00821820c82800000012800000450802c00810490091c42001410422c30031810001c000004028a0400804410011c30000020800c028304e0011c10000800022c00030450802001001420150c40401410010830000420860000020400c10451001861010c80032440000c00003421842c00800400010400000450830c01010410000020000412821000043411460800000403020472803c10011c30000450400c00870431863cb2000000024400010410053c00010030010001490000450000090000430001c100600b00e14000004100000110204300404100000000068300004b00000104e1400001c108200100a2cd0000470000010812c30031c108624f0085c000004100000100004f0000450800070020810000470800c128214000034100048110008100004700000004a50300c10b08604300a0c00000410800c11021480020412000071012c50000420000c90001400000410830010041460000450800011020430010c10000470801450000410000c110208700404508000000a2c30000440800c10421420004c10880c11c81c90000430000090000430001c208618f00220000004108000110214300404100000710008100004b0000cd20814b0001c108e0410020890000470800000422430021c11462440483c20000410000c10001470000410800070012c50000420800c128204000004100000108014518004500000110e0830011cd0820c300714b0000410800c108208b00404120000004850e00100c0000040480083c000600000004100204000000200004100900300a0000000820030490840060010400000430040000001470020032010000062410010c70020000000420020440820c500004700800100f0c000110200224000000600104100204650a3c00001c20060090410c00c20400001c20070000010460000440843ca00014100800328114000034200304108500600104100804a0022400000c70020000000c00062c100910008a0000000410020440840d71000400001c300a0400010820023503850060010410000441024400001420080430810c00460480031890050000010470020400003c500004100900128a0c00001c20030400810060010400000420071400001c700204c04a0c000608108c0d228e0000000420000410840c61000480081c30011400010c20022400000020010413090460820400001c200f0010840c03060400001c00100000010410020440843c30001410010c30421400000820030440850060000400001001021800010002000c004500000a08008000000b1800400400003c10810000070821800400420000810000000161c00000010420001001070c00040404400c12850000010970c00401421800410400001041080000021c20800000020001800450c318214100000104e0001010821400010000000464c000000a08208c0001421800410450001ca0880000070821c01012420001810802072873880000010420000000053800000422000c70450000070880c02410421800410000000810800000071820800403420001840413830044020000010460800411020c00012002000c12850000010820890000140800400420001021010000040822000c10420001810000060cd14000000104208010008e14300405104004708200000a0850c00011421800410400802875080000071420800000020031800452433d02910000010420001010421c300100000008704000000a0820812401471800410412403c10910000060822c02801400000450400c100010000004d1c014008004000000008008600014008004a0001800010800000410800c00000401831c10000002820400003452803c100034000f04240038018204e0000510800460001480c01100400400010400000403800c000128908300a0000800421c30000410804410000800020440000c01070420003410800063010430802452803c00013400010420800c00001c61811c60802400820420003400401410012c000604a00014018204f0090040800860001401831570002400010400000443800c01010410831c11000003021c30040450800410001c000a0422000401870420002400801440011490804ca0003c00011000040410800c000014018200a0000800420420003453861810010400040441400c01020480010410800060001433091c52004400010400000403820c000144908104a0002c00c214300004404620100014000304e00014018704200000a0800860411410a72424c08440010000010020800000450060070002410000410000010061430000410020072806800030450800010011430000450000014c004500610108000000224000004100200948c1550000420800410021430001c10060c704408000204108000500a04500004d2003c104015500604138000100250000014500301f3800490000410800c10070830000410020c008414000104f0800011021410000420000c11051410041c10800cf00208000004508200d1001c70000470800c10021430001c100600718044900304108000400114800004100018128e08500604138004028214200004500e0071881610000410800c100e0430000412020c10400800060470800010021510000450000c10400490061c10800070022c718004500200908114500004b0800c11020810001010060c028424100104108000d0061450000422000c11001430040411800c10020800803450050061004490000410800c100e14300004100200728214000300200600004700200500a00000104100f3440010000000810030430040001010470020000810050001420021440000000000410030413840050000400000010040000c11420000440450400001c100204e00204018604100400408a00500014400e3c60058400000810030400960c10160440010000000002810410083442853c000004000d0413045401810450000100850030011470021cf0073c00000410030433810c600004700200900a0000413420080400850c00000930020430000c01060410023400810050001400081812044400003410000410840460060470001d200b0000c104100f34404514000010100c04900214018104e00800008600100114b0013c600018000004100304314a0c50000400821c01010001811c20000440850c00001c700204100438008604100024408100500014808504900e2000002c10030400820c60180471820090000000410410071c43851c00000800030412040c00000400800401000001810400001002850c00040001802401c70000060400c000108204000110500018000200004104030010614d0000000020c00c01020000411c00000010411400040850861002c00000010400c004d0421800011c20002404cb0000440820c00011420000040420803040050001810400001c128214000000118904010400000104b0000c11411800011c500000404000004104010c10514500000804238004010e0000411450000017420400041020433c10080000010400c00cd0821400000020802401020000450840001011420000010420800c710000018104008000104514000408220110031100000d0420c000110218000114500034100800004104018c10114e0000000013800400850060413480002411411400041ce0865471400000010400c00cd4421800011c208000004700604608520000114200000404204004400800618104000048128b0c00000026893c010e0000040440400000400001010800c00000400000415801410002c00000450801801000400010c020014600114000004a2800800000400c10041003400010400000420000c000014018004a0000010011c40004811000c00400430033c40800c10071c00000410801c01021413040c02002400010430011440800c00000401800442800811020800000050000c01810420051c20000440011c00000410400001000450090c530014004144300004d0800c00071401000402002410011070042451801c00000460011c41001410061400000450000801070820ce0080004400011c30031420800c000004000904a0400013023430000450803c00410410030c00800c50010c00000416802c00000482041c44001801010400000440060c000714018004b00004100108f0040011003c02800450090c210014100e1c000004a0450001041423860c02002400013c300334a0850c00000401800414c02c11822c00000450000c000100000d0042c500014700000100104000404500e0030002c800004100000d2021430001c10860010081400000430000011002430060410800070000c100004500000100408000404138024000e0850000410000c10420430001c50040010012c000004b2000cd10514b0000410800441020c30001c700000104014000404b0860c70002c600004108000d0021430001c10800011860800000420000c01020430030410001430041c500004330000128114000010100818710e8c50000410000c11001430001c50860010000c10000472000c900414f00a04110000310c2c50001050000013020820043420033c00080890000410800cd0421430000c10860011010c000004d0000c11004430010410800c70001431800470800010041430040412000c74102c50000410000011020430000c50060010080820000422000c010e08b0000412c02460442050003430000011001400041cd0863070000c00030000030061400150420020000000860030040010060000440001c10030000001c100204400400000114100500400a0000000420021400850020060410080400040000002c20020040800c60000400000c300a1400000c100b0482820000010450000033814400000420020410050c30061410080490020000001c70030001052060000420020c30850c00061c100204008000010110000300200a2400000420003430840c50020410000431020000010820020040010c60c004100b0c10071400001c300304004400000104d0081c41461400000420020450800ce0031400050400040000000c700314430418600004d0003c335014000c0c200204400200010108100400a0010400000420023400850c300604100804904b0000013420020440800c30400400020c20050c00001c10060401840000010452001c31035400000420000430050c500414118d0470020000000830030001010c20000400c000010b0000401c00000c02840000010800000c01421401840001002870800000011c20c000004e1800011000000411c50000070420802400020000440003000842880000010820002401022800800400000030cb00000a0820801002821800010450030c13c00000040480c00040820000413402003470450000010820000400020c00c40052002412880000021cb0c010d10b18000008000a0c114200000304208000010200004a0450c028f08000000108200c0011421401010402002c70820000010820801000020c00010043030442850000070450c024110b0000405c00000c30c80000010820801001421801840451800021000000040c50c000414308000134000f0c61850000040420801400020030410021403c70480000010820850411020c01800400000c12c40000030820801004421800010420830c10800000070430c000410b0030411000c03cb2850000010823403000400000400800000000400800450001801803400000c40800c10002c01831461001400020400000400800c30001400001c20400400450800002c128004000004030104e1000c00810420000040800c10001440847c20000000020400000450802460010460001c41001400c20420040400800c000004008204a1003c01011430001420400c10050801830c140008000204000104508014610014800000f0002401832c30000c50800000020400c30450802c01810420000400800c11002c308f1ca1400400020400000440800460011400031c20400c00420420040410800800001400810420002001810c30000042800c100404508354b1000000020400150400800c61000c80001c42001402872c30003442862c000d1c03830431003401010420040420400c104008e0860410000800020400000450823c600114800600610014018204200404008600000004008304508004000100000100208f00004100000000468b00a0410000010020c000004100200110016100604b08001900a2c30001c70060030850400000410800010021430000450000010400830010c208004300204000004100c0011840850060410800000022c300004d1020c71880c00000410802411021c10000450000071040430020410800c10021400000411020c10801470040430800030410830000c10020cb04414000004108000100208300004320000028834f00a1450800c51061400000410030c10820610060410800010021430000440821c12801490000410800c11020470000450000070410830010410800c10021420000412c20011c408100204508000010a4410002c70060c43843c00000410800c10021431800451000070801450031c308004310514b0000c10020c128414b0040410800010010830000423020460481420000410800011020880800450000000880430000010000000840051c000300000104100004300200500014000200a0000000810410030470850050000410020410040001800c200000328a0000000420023c90100000010410020400820c30000c70010010010400460820030c02850010000400000421003401800410030030850c000014b0030490040000010410000440813c50000470020031081400c10410030400850020000410020460030400801c20080010410400180800021801000000010410000440820c50001430080010041c01860c20000c438500600104100204408418018004100b0400820c00000c20011c90070000010410020430843c10001400020c10400c004104100304008500500004800004d0022401801420000030810c000c3471827ca11000000104101204008d0c200014400e1c30030400861020030c328500600104028204d1000c00800410030410410c00000830893400040000000000000800110000010400c00000420000013001800001020000410400000c10461400000020802804c40000410400c00011420800010420001000c000000a0801c00ca28100000700508f2400030000410400001011020c00040c224004004200010108500000d14218000004100028108b0000010400c00010820000032c20432404000000410420000c13410400040020800870050000410400c02011421400010420003c01080000070830000410420000001c50850041420000410400000010820800041022001800c000018a0840c30ca1411800010020801010030000010400c00c114200000408224f04010700004104b0001011090c00001c10800410420000410400c000108218000104200024008000600408b2000c524200000700508208d00b0000410400c01011421400041c21800c010500308a08300310204618000004e08028410b003001040 = true := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem ow_6 : outer ([2810, 2882, 3289, 3899, 4233, 4721, 5153, 6374, 7740, 18233, 20098, 28730, 29114, 33066, 36204, 36806, 42462, 42596, 42681, 44644, 44807, 45054, 45273, 46076, 56444] : List ℕ) 21 170 0x30050050071470090550020000010410030040010060000480020c100e0000015c10080400460000031470020040000000400410023430850050000c001a0400040001811470000040850c60000470001c300b04000404100f04418200000008800e0060015c00c00420080400850c200f14a00104600000018104100334438a2050000400021010840c00011c10000400840000011c70031cf0080c00800410001430810c50001480050490020001010850030000812c100004400234100014000604100704904a0000000c000e2424043c00400420000430850c500614100604000400008104100324438214600004800004300c54000114100804008200000408400100d00024028004100b1c10850c500004008804104400018134e0030440850510000420021d50050c000604100f0405810000002c70830c900a3471800420000400850c10041531820560020001010410030041c11c50000400021811041440011410000490450000071c73851c400b0400400410021030820c50001410950400040001812c700304008a44200004d0003c300024000604100f0472820000000400860013014460000400800001000000410400c01000451800012000000c04070000440402000010820000011c208018000800000104000004114214000000120008010f00004d1800001011421800010820033801400001810403c000e08500000a1c20c02402970000010870000011420800041050403440020000410400c010d04e1400000020890401050000500450002411410000071c60801072c000000104008c0c104214000404218000010b0000441cb0c000118504000134200f0c400800018104030070a0820000000013800800440000010840000411421400041c50801411000000410400c010408518000108208124014200004704c20000110b0000041c504018400800000104000c0c11421400000021800400820030413820001010411800011c20860441c300018104010010104500000d2021401004c70000010820800011420401840450800040080060410400c010628d14000100100908010f0000440480002010820000411c208038704000200104048c0410820c00042022002401170060463870c000158e08000108204530100200014104018001610b0000000020c00481050050010940400001c00003411000000000400000450801411805c00000440800c010010018f0c02002400014c00000450801c00000400002420400c104d0800000410000800000401810cb0000460011480000021000c020004e0043c73800000020400000450801801011410000c02001410010c300434a1402c00000402010c45003411011c00000420000c004508218d1c10000400011c00010410800c010004500900418014130534300004d0800000020405150400802460011c70001442800c00000431823c43802c00023c00000450000c010114200e1c20000410010830041811000800000400010c71001411811480000140800c01041411040c01c00000010400030450802c000004d0001c42801412871000000450060c00070401830cb0000460011cf0042410400c004004e0890c13000800022800000450812001011420090002001410012c344434a1850000000402020440801811010c00000440800c00c72c21851ca0000400011c03030420853c01000510092420400c104508300004108208000f0403010c01002460010c800700a6800c00000462011043800000020400030450050c00010000010040850000450000000020430041c50060030082c000004100000110214600004114002b00a0c50001430000011001400001c10860010000c100004700000900108300110138024d01614000004700000110204f0040450000000082c50000430800c420e1400000410880411022c50000500000011002c30061c50863c70003810000473800c10021430040413800030410830003420000c104204200028100500100408900004520000028614300040114604f1040c00000410000c11001430040450800070000c10000440800c500414b0001c10800c11941450000470000010410430011c20061430081420000434400011020880000411800001148c500034d0000c11001400000410863010003811800471000190041430031c10802432852c50000530000c11020470040450800030010830000420800c504c1420004c108800110408f00e0430000001002430061cd0860c40000c00000410800c108214f00404150001310a2c50061c70000c128204b0000c10040c10081490c00433800090410830000c13060460541420000510000011000830040450800001002c200100000000408000c0c000500000004a00004400200700004700000300300000c0c20020440050060010410040440020000001ce0030001050000060420083c600b0000010420020440804430001400050010010c00000820031803840060020410000431023400001420080040110c01863410031c70100000000410020400840c50000440080c318a14000410200204908000600c0400020420042400001c60111410410c001204d0003403830000010420000440020c61001410080030020400001c200334010500200104100804408b1400001c20020430800c00c314000c0c900a0000000530020440842d700004c0001c10410c000408200304000500600604100004a0020400001470030001050c000704b0030d63060000010410020440802c51001400150c200a1400002c200334918400600c0412010431034400000c200a0410010c00460811841800020050000530000400823c20000470080034cb14000d2c20020520810060010400c50440072450000ce0064832840c00020421802c35070000010420020440040c61001410111c100104000008200334010500600004000010010b0c00005400000400420000010800800001421800410400001840800000041c20c00001420001811000c02c72c50000010420001000020c00040003000c72850000020860cc20010b1800400400000d31040000070820800400420001810455060021400000010c30000010834800011c02000cb18500000d08208014000a1800410022c00812850000071421800c510200018008000f0c30cb0000010820801001021800040451000410400000010850c40041420800410400001840850000040820805400020000c40050c34871c800000104208010110b1400001400000ca28500000a0820801001421800410450801c21000000070c20c000104200018110014200614200000108200010000778300400b20008728500000a08b0c524710b1800400400000c10d40000030820800c020200618404534625f0810000014cb08000110e0830015002000410420003410820800000020c00410040003c40880000021c220021510200c0813000070cd4c40000410420801001021430040421800c22800000070880cc0041431800410400803cb1050000070820800800400000450801410001400000420000c01800400000010800060001403003c50402c00010400000400800c01000c00831c71000400822c00003442803c100008000304b14014018204200004a08008628014e0800520001800010c00000440800c00040480810010800000420420000400400c10002c00020c22005401060480002c408004600b1400c30c35000c00010400040440800c010004d1831c20000801821c30000c528024100134000b3041000c01820420010000800030400c50801c50400400011000000422800c00071c01834931002c03020420040450801410000800040540001401830430000c50800860020480892c61002c00010400040400800c01004d10810010800000421430001440460410011c00030c21c00c008204200404908014630014318a3420002400010800000441420c000504618324a1000802820420090400830c100034000f1c420004008e0462000010800020051402803c50404400010400040420860c010014818304a0002401820c30c00c508620100104000404b1001403c204200304008008610014e0821ca20084600100000300204000004500e0040042050000410000010020830000410020000420c000104508000d00114f0000470000010440550040410800010020800000450020014001480000420800c10021430000c10020c918424000a04108000100214300004d0800411080830062c10800000421c00003450050030811430000410800c10021430000451020c708008900605308000310a0470000420000c12841450060410800c10020c20000431020071880c100004b0800c110a0830001470060000420400010410800010011450000455001c10401490040c108030310208b0000c10020052841cb0000410800c10021430000411420472844c200a04708000410a1410000470000c10900830020410800000021400c00452c200f08014700004b08004104e0430001d10060d52840850060410800010020c30000423000c12880c10023412800c91024420800450060133440610000410800c100208300404550200004014000104308000310114f00004100018104414b00404108014100208318404508200628844f0000420800c11061410006410060c30844430000020020000440020060030000011c20083430050000001c00020430000001810410000000850050001440060440040000000c100004109100600304700200a00100030104100b0400850c00000910010490041401850420020030890050011400020c22800c00000410030430820c50000430000000040000411420000c40412400002c700204110414010104100b0400810020000c20211c90030400000810030431440c10040400022491000002810410030440851400001410090430020c018204200000008a0030030470062c40452c000004100304008d0c60000470011c90010002812c20081431850400000800020425000c00810410020480850050001430084410042400002c10000433810c600c04718000008a0000410410140400420c00000c400504100304008604200848308100100314028218f3003c00000410030430840c50000530820490040000c10c20080c40853c000004100e0431020c318104100000008a0050001540811c40056000002c10030411c90460060401820c210100408104100304408514000008a0030410041400000000802800050000410400002401421400043402001801080000020400000c20821800001c100000020b00004104010000114200000a0420400401000001810800000c10411400040020820800030000010400c00c11021400010c200004010200004708300310a0450000000420800c40820000410400000010820800031021861000c000000a0420c004a34204000100508064300b0000410400c01011420000014c20c04401050000810970001014421400001c10852841cb0000010400c000108218000150200000028000004408420b0c114100000400208004d0030000410400c01c10451400040822460401070000010430000cd0421800001c50802444c20000410402000010820000030423800c008000118108800000129104000400608f1010110000010400c00411421400011c208024004800604208200310214e0000001c10801441050060410400800012821400043420432401c500000a04b0c00c50811803c10050000010030000410400c01011450000040c224004010800318108300010104614004408208c2844080000010401400404c00000440800c00000401000470400810003400000450800c03000400031c20001450020c00000490000001002c00820000800400010400000450800c00000400000411801413020800002411c018000004200a0c41001410011c000004204008008b0481891c30000401012830032420000c00001401800402800010011030000050800c00c10450013442000c20021400040412801c00000421450c82804400013c30000440800c00140401890d30000811820c80031450003c01800420023c00800410011c00000450800001030490010042001402810400011810800c000014018a0c12802410010940000420800c00410430061030000440022c00030510000801002420e10c01404400011c30000420850c00130400000442000010822c00040053801c00000420010c42800c10011400000410850c01020411891d00001800410c30032440060c00001400820c00400410011c30000450806c01010490013c20801460020c00800412050000001023840051001400010430000420820c00070401890c10000411020871432453803c100100000700014500004300000100014000434d0020090020c10000410000010421430000c108000100808000004300000000608f00004108000300a2030000450000010420400020410051470001c10000410000c91000430001c50860010011400000470800c11021430040411800cf0424450000470000010130800001c10840c000a0880000410800014c21430001c10060010405c90000420000c910044f0010410800440020c10000470800011011420040c12000471052c50000430000cd0021430001c508600100408000004b0800c00820430020410000070801c100004500000104004b00404208c3c30072c60000470800c11021430004c108000110114200004b0000c100e1470000410800c30020c50000471000012820800041010060c010008f0000410000051801430001c50820010020c10000420800c110215b00104108004f1041451800430000010011420001cd09418300a2c90000510800c10420430000c108600108008000404b0000c010004800604108000300d2c30000450800010421430040411803c71085020030040060020410000430040000010c70020000050060000410020c100b0000001c200e04108100000104000300200100000004200019300000300614101104000a0000000820030040840c60000420001030051400014c10020400440000010410040061424400000420020410850ce0060400080490020000010c50020040003c60000410003430830400001420070400840001010480001c300f1400000420023400850cb0061410080560440000003420030410810c60800400021c10060400011c70020490000000031010030044013c00000420000440840c500604100004000d0000010870020403851c20000410090c31021400001c100804904400010c0400051cd00a4400000420022410000d50061410810490820000001c20030040812061000480001830170c00010ca0030402040000010813090cf10a1400000420020410810c30030401880420040000012c60022440003c30000410020c108a1400001c200f04408200010a0450030030011410000420000400850c20060411840402820000000820030440910c60000402000400420000410001400801800000010800000400020c018404084024a09100000708e0c01000421800011400000c73820000040420800001060000400402401870850000010820000c01423801810002004811000000031c208010000e18000104100f0410c10000070451801010820000412000000c604500000108200c0001421401800452400032c40000010850c004104218000100020608414000000704208040000200004504214035f2910000010820800411021801810400000c708500000a1c20800000470800000420030ca0820000040863c00011020000410002003cd4c00000010820830c00020c01040410403c10c10000060820c010110218000120000f0413c500000238208000009400304004e0c01030490000010820000410421400c10001400071800000011c20801000050c00010512420c41450000070482001011020030411400000c728500000108208100014208018004418018a0940000040870c01010421830010000060d31c20000431c208000000b0030410410403c20c10000010821401800800000440800c000028038004e1000401800400005421800c10000c00842413800800020400000450802060001400001cd0002400470400003403800000000400830430001801811c70000040400c10000801831ca1002400020400000450803c60011490000c22000c02823430010410800400000401420460000c01010420002402800c10412ce08f34a0000000020400030440800c40001400030040400402870420001051802c00010c00810421003c018114f0090420800c10001431843c10000800020400000400801461010410000430005400422c30040440800000004c03830c51002c00810420000040400c100108908f0ca1002c00020400010410800430001460021c20000c00c60420003403830800010400834c700014010140f0000440800c10001001831ce1000000020400000450821860010c400700204014030208300404a0862c00001401810500002400810420003403800c12810411840410000800020400040440850c20001400001cf1002c00470422001453860000014400830c51008400010000010023510000450000070000c30021c100000d00714000004100200108014f00404d1800010020830001cb0060054c414000004108000100208f00004500000010114500c04208004100214000034100600118014300604108000d00e0c300004d0020cf0402000000410800c11021430000450000073840410011c10800c60050400000411020c10840a10060452000000015030001c20066cf2800c90000410800010020050000410000010402c300304d0800c104214200010100c0c11c214800204108000500a0830000442023c32881400000410800410020810000450000001004c300a1c10800cd00e0c500005100200128014700604538000104214300014d0060c70440410000410803c100204d18004320000908a08e0010470800c10021400000450030c11000890020410800000012c30000410021810803cb0000410800011021430800450000050442c30021010800c700e1420000412020c128214d0040573800010020810003450060461801400000410800c10020851840452000001005030010050000043420021c000000000104100b04400400500014801500a0010000412c200004008500200104400104400200018004100f00304200000008000e44900c0000010410000430850c50001450020010000400c60410033401810050000430020410842001001cd0000000810c000c10700235500300000104100204408214500004000e00200f14018108200304308500100104100004f0002c00800410081c158a0c00003420030c01040000010410000400840420001470011c60010c00450410033523820060000400020440021401801c70030030450c00060940021090000000010410000440813c50000c30061c14c40c028114200004008500600a04700204d0032400800410042432810c000004008e0420050000010410020430820c100014700200300014008604100314438500500004108004a10444018014500004008a04000c1421813c001000000104101404408214500014001a1c90011c004110200304308500600104f0c204400004018004100f0030410c00000830852414040060000400001801030000010403c00c00420000000003402401440000410400000c10820c00041c20800c00000001810400c010604b14000104200004011100000434000000128200000408508e0000c200004104000010110514000000218008004e00004a0970c00c11420400010420001040000000010403c00c128200000120214224010b00004104e0000013410800041020400472820001010400cc00d08218000000108024010700000d3910c00c104200000a34508600400000004104008010104d1400030c21400401050000410840000011421800010450003c40c80000010401c004d2820000000020c10003c200004104b0c00c11020400041c20803040000001810400c710d14e1400012020801000850060071c200000174100000110504d19040300004104000010108514000000120004028200304d0850c00011421800014c50803410000030010401800c60420000030c21890401000000410420000010820c00041c20800c10c50021810400c324d1451800000020000801110050041940000001c00001413002c000004000004238014018004000000d0002c00401400c03c32000410010c000004d1000c00000400012ca0800813021400000450400c00002c000d0400000400012cc00024108000028004e0800c43003410010800000420000c01040411830130802450011c30003421000c00000400090441001401053c30000450800803021421800c00004410012c00040411c00c00800461812415000010c20c00000450003c000108000404214004000104400300a0802c000004c0023d02801410013400000450800c01070421810c00000460011430001850402c000004000a0443800c050d4400000410000001041413052c50802410010800040421000c000004000300c1001410421c30000450860c000134000f0c00001400012c80011410800800800432003440401810010c00000440050c01070421931c12000060010c300f1051063c00000400020c25001401850430000050800c004b1421090c00000410012c000404a3850c01000480810c40800813021400000450020000010000000040c000004700000100204300004d0000010002c100004100001500208000c0410820030012e100004b0000011000430040c10060070020c000004700000d0841430000410800c10050850001c10000c01022c000110508300300014f00004b3800c100c1430020c110600710208000004300000110015b0000440005410081410000411000c90423400002c138000b1140c50000420000c10420430041c10840c00002c100004708000d00a14b00004108024110c2c500034100000128004200404500c00d0010c60000472c00c10841430001c13002470445c000004f0000011021430000420800c10000850000413800c000214b0010c118800f10a1480000430000c158014300410100600700208118004308000d10114f0000410800411070c300014a0000c10420400033450860030002c10000420800c10050830041c14420c01042cb00004700000110004b0000450001410020c500004720000d0820820000410800063014450000440000c11021430041c10865430002c201300100600304000000900100000014201a18100500000004100804300400000d04200200008000300114100c0c400700000008100304038200600204500000300a0000010c20020440050c000014000e0420170400000430000090810030010420013460431400002c20020430800c610604100d00000a0000001c20031003842c000004100004180214000604200200d0010050411400042cf0022000001d30030411040c60040470001c90810000011420020440400c00002c10050430040c000004e00214008400e0010440003c338b4400000810020410020c610604000200200a0000000c20083441053c00000410010434031400040420000440800063011410210ca00a04000010b0030403840c20060450800c030b0000011c200204400144000008000304100214000004e00200108a00500f0440083cf1051400003420020440800c31060411800c90010000001420031400441800000410000433840c000c04200204001100b1061401541020170400000810030411020c6 = true := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem ow_7 : outer ([2810, 2882, 3289, 3899, 4233, 4721, 5153, 6374, 7740, 18233, 20098, 28730, 29114, 33066, 36204, 36806, 42462, 42596, 42681, 44644, 44807, 45054, 45273, 46076, 56444] : List ℕ) 22 191 0x500200200000d28e00b00000100a0011c400904000500000108200300200100610704000900008100000114000f00400500000900a0050400470000011440000000010000c310800508c04300000004100300000208414321000b00005100000114200300404138024708000104a0830c00c904000200000100c2830020010400470c00011440030010c124604d10500000008b0000c11420060000010802801010050400420c00010820030003410060413000113440452000c908e00300600508208f00c00900004100000114200300428118000710800504108400210104e0000000010030c314400504004720000010100300c1013061870c000100009300c04114000f0040050802430020010400470c00010441490002c100c04310200518205700000938a00300000108a2831ca00000004f00000108214300204104024010000504a0820c40c524e04b0000010020410040110400450c00010840030043010c010f0480020000810020c104214800000568000310a01504004b0c00012820800000810060c30c000128a0431c00c010000300600908884400200100004700004114214b0040c124004708600304208b00210d0481870001c100528340201104004750000108200300150104624630000000008b0030c114204f0000401800400070400010c000024000b0c00c42401800c008b0000010400000440852c01010480001c01821400012c000034020500000104250004028b4400011c000000204d0c00870401861c00072400012c00000440013c010114200048028b0c00011c200304108508000404200c0440851400010c00000402820c00072c24490c01030000014cb0030440810c010104800000201704000108000310a0052c000d04248004008b0400011420000410850c01030420013c12080800010400030440853c00010420000c02821400011020030420850000010400c30c40173402811c00000040010c01870820812c04832c00011c20000440854401010450001c120b0c00c10c00030401850800070421050c00833c00011c40000520810c005604e1891c20050000010c00030440053c010114200000004b0400010820030440852c000304200004411414c0811400002412050c00070421830c028b0800010540030420850c00810400001c40021400412c00032500010000010420810c03021800011c20000040450c01070460111042111400012800000400851c00011420000c11030c00013420030410810c00030421450c20050461014080002560020c004710248d0c00850000011c20030440858c01010480000040541c004010000010108000f0003c00000413800810001001400050401800c004000000b0800c12420401800410000810800800000031c00800c000000018204014324028000000104000110211318000120000704028300004b0800cd00e1400800c10402411821080000072803810420430012810002076401400000411c00811000065c00050400400c10c50000020800c11021001802c10400010c03450000031c00c100614300018d0400c300a0800000010c00811020431440010002070800410000430800861401402800410400811020810000070803c00c110300408120000f0c05c018004b04000100210708000104020304a28300000d0800c10021401802810002012c010f14000b1c00894c000300018504204dd0c1400000070800811020830c40011402000c0b850000420800c100e14018018104e0013c408500000568020104204300a0c10060c70003804400411c00811001081400050403030c20410000070800c11021001800410400010c00853000071c00c000114300018104824318a2c000000a04000104210338200100020704028300004b0800850000006807810420413c20d10000070803c11020430012c12003460c814004004338008100210f2c00050401000c10850000020800c124204018000200000100408500004000600300100000028200200800068800104100000448244000018208f0030040800060440000031ce14000004108000000438b0000010040012820800003421430000010860010400080020440000000c608200500008000620114e08e08504000004238200404214600004700000305a1400000420830c000518200100150000f10b44000010208800104a0800130400031803460800000470820040003830001010410032811400001025c30040440c60010410000031c21400000870830000050800060411490c90c210000004118000404108e0000400050011ca0000010c208224000009800a0412c900d0440400001c20860040410800020480003031c51400010510820000023820c000108900304a14000004220300104508600a04000000f1143400001070820010000801863410412c03430800000422c20040440c50c00480000031c114000108208304000550b0010411020042821400001c208f0030410802c60400080c27c700000104108000400038a0c010130800108a0400001c21430000440860020410000030441400002c70830002010800060015090d22855000000530820010420970800400880030461400010420822490002c300c04104000f10a30000010208000600d00000110a00304000200000508400100600100000014200b1800050020092ca01d00004700000110200100000500604718000300a08100000d0010050400010001810c00030060811c00010420003c000500c0c414400b0000410000010850030000412420c008400b0010850c024104200f0400050000833400050021c108001900200518c0450c20011c000500004400010110e00300000f0060c704400000308108000d15600f0400420001090880150060813800404420011800052062565c000800004100000100e00300404104a0490c20020060850c000110100304000b0000c11040030021c10800050420001800431021c909802d0000820001010420030000012060801c000900108108800d00a18504004b00038128000500408120004110200308000500e0053810010004c100000110608300004a2420c904400000a0870c004114218104000200010c0800030061c108600000200518104104324b0ca00f00004d00010110218300001300604728200900208108000d1412c60400440003c10840030060813c03010420000c000514509d1400090001c100010100e4c30040413020c02800050010870c010110a18304004d0000c35840010041410c80191420021000450c20062c102118004000000008b0000041401803c00052400010400000403a90c000144008004a0020001811420000400450c00012c000004410504048704200024008100000114008010420560000108200104008d04000704018301600324004104200034028314000104000f0420051401010480000440820800011403801c70411800010420030403850c00010c40830c11050000c15c20000400852c000108000104100524008504200300008914000114b08004a0052000013420030440850c000434018014a0820402810420001800413c00012c800c0443850c018104500104108f00000d1401803440080c00010420030403820c010104018300200b2c00411c20000440850c00013400030ce1011400870420004800820860011420800c20453400011420030400850c000d1401811c10230000810420001003851400010820030410051401810460030040850c20071400c01d01050400010420030403810c000124808024a0820803011420000440450400011000270440030c02870420072400830060c104014044200e1c00010820030410850c000704018300e1012400410420001442852000010c40070c24051401010480000400820820011421801860092400010420030403850c01012c50830410140c00c01402801c11c00002400000000410401851001400000030c01410401000060413800000027400803051c00441002000000010400c10450801800010000802402800010470800c10c214300000d4c00813000010041810400071020401400050806891811060000040400010021012005811c00870006000030410403cd11a0850000010000c10400950060411800800c21401401052c00873800080000010400c10c62831400011c000304204000c0450802010011510000051000410c01030021810404890022801400050003811001c50000020400c10420830401811c0080b4028000104104020d10a04f0000092001412881053040411c000100204014004508018d3400c30000010400c10c70831800010020890007001060500800c10c214300000204008104000b0021810400801022801400030c218304a10f00000d0400c10025030803051c600718004000204104010d1011450000040003410c01031c60413800c10021400401c53450851002c10000010400c10460431400012020802441001410470800010021410000051c028114010300410104000d2420400c000100268608031500000b0400c10c21034401111460870040000020410403cd10614f0000020400c104408d18000700200300308000604100000000214500000001800200c50000004100300104208600004714000e0000000010410080041853800000c808e00100414000104700000004108200010214130601014000004100300334408600000004200001a1000013421430030450800000410820011000000060410020040412c500010808524a0042000003411c000004d04900004714000904108000104100718404214000000008c00200408000104520300004508500010c2c21841002c00000410030013420850000430820010042c00011c21000000452800001070810064041400050410000090410850001000460490105c00002812c300304408100704714200010000000104100f0c414138000004108300100250018104d14000004a04500c1070883451c30c000004100300334208600000008000200108018110238300304508000010f08200310008004604101400004a3850000c809108100430000004108000004208200604414101210a20000104100830428514000034004e0090041000c10453c0003041081001102382196040000000041003003341085000045082000104b002415821c00000450400000410830013020c01860410c201c0421450000000883c20051c000034151100000100000404200300000100600310a00004600200000114000800400100030b0c200318004300000104100b0000010000803c50050030530000011020030000050060030000010400443c001914c00b0010010c004f08e0050403830000012800000041c20551871470010000470c00cd24200300000100024104100504408b0c000014200300a0410800c300000518004700000105a00900400158811311c00d0010410000010800030001c50061430c200004004220010908400300000138008b10400304019000000104100300408d08634000000100004a0c00c510200300000100200310c00904408b00000115001800104104004408800118004500630128400000000120024914400500c04f0c00011420430001c500624100000904004b30c10004500f0030011400c71020050403470000013401420041c408e1070c20090000410c004d0821830000010060832860000460820c000114200300c3010803430000011000470041010410cb00200118204010e00600a04300000110208300014500600320800104004710c10d1440070000010c004f08d0050403850000c114204000410208458300000900004b0c00c50421430001c100824104100b04408d00000014001b0000400003c01070c00072c00000400410001013401000000022400012c00001400850c00070422000404cb0000011000000440114400410400003c00831400010c000004210500000a0480012401cb1400014c00030440850c00071421800400020400012ce00300038218008104b0010c40a31400041c00000530010801031407831c020b0400010420003410850c000b04200004a1050000010800030440810c03010420120c000b0c00011cc0000400452c01010442090048023400011c00030440050c00071421800400830800010c60034821143c000104200010118314000d14000004408500010b08218d0c000b0400014c200334a0850c000304208004104b2c01010c00030040012c00c10400033400870440011c400004810508000d04c0036cd4071400410400000410810c00071421000c00050000010880031401c53c030104e0093c410b0c00074c00000410022c01011421450000821800010c20033420850c00040420000cc50b0805812c00030440910c00410420000c000504600114200004a2850000830480810c430b3c01014c00030560010c00031401800410530400011c50030041023c000104500318408e1400051c200004408108010d2c20c30c000b0800c00402c00c5000181480bc00000043800c010030068000108000f04014000010504008110200000028204054010028000000108008d0021000c01810400010000800000470800c010004618000100008b08008500000318068104410000030170004f1860c50000010800010420031401850403012401000000021c00c900c10b0800011400030c44030001833c02010000400040450001401c00410000010800860c21435c03c10402016d618000004b0800811020031810010400030401450000050400c100a1000001c11c02490ce2880000010800813401435c01850001010000800000033800c00440433c000134004b0c21c50001470800811021000043040400c32802813000010800050021030800810420010ca1000000421c00c110004f18400100050f0c04810c00074c02010010800000413402003c404500000f0800810c200318010504684128028000000b2c00d500e10f1c000108000704d1450003050403c12401000040c200e54708008914000308008d04214328018104004100108000004d08008010204318a0010400830c02811400072800c100c1000020811420030ce4d10000010800010400431401850061411c81000000020c00c91042871800010030000042c000104500000300a38000004200000c0010830031000050000420400001c314300400115800000b0000030461400001c208200400008000128100300628a00000004208010000408500704100000328434000004208200400a3860000400843820820800000932c80000420c000100500100b4c114000004208200300008300610114d00a1ca00000028e0830003442c20000420000812c51400000c108f0090013c000104038e0041ca0400000420823110450970060010080000421400003420820040000860000411420c30471400001cb2030004c408000104400000340b3000000420800010050850061001510020822000000462c300110a0c600004d0013c31030800065820820000000800c134114c00a28100000004208230004408200204100000338b0800010c20830040012860000404406c11c504000010114e0081041800c30070080043461400000420820040000860061011080000422000002851830003412d124004400018304b14000c1c208a00d0040800c61000830020822000000420800c104508501604100100928314000104208200404008330004108b0c310a0000001d35830000422c008105404000310174000004208300c00100000100200200000500200128000900600300000d1010010400010020cb2d00000000810000010420030c40050000071000050010cb00000328e00b00000100e0c340200b00e04108000000200304c0053022890400020000810000011020071c00450000d92c100e00608108010120200000000a0030410800010020456000031020030401cd0481050c400b00008100010100201118400520000008000300a3830c000404a0010001410020c11c40150020410806410410030430020c61c71c00000000810000011420093c004520024910400500108108010100200b0000010020c32800090060450c000008a0030405440060db0450050000810000c11420031040051000810810010023820d800368218000008900a04c0c402100404108010100200304100534210928000900008100400110208108004100000008a00300208108010104e1830000130050c13800080060c72c00031010030403420d15834c40000000810000410021461840056002471000050011cb0c800d1071870001010060c32c201800608108000008a00304400b14608104800100008100c04114228f7c00450403850c10150030810801010020c00000450020491400090000400000400853c000114000014010214004104000004008300000104008004a0022401810c200000028104000404008034170100000104200004008b0c00011400001c60031c01830820030c01850000012800c00441051801010420000400820c00010ce08324a0052400010420090440823c00011400000012910c03010420030400850800012c20810420050400811c50000c404b0c001008028b3c21110000010420000400836c000114c0001c40021400470c200318428104000d04008304a0810c008104200000008b0c000111418f1c100508000104200304408e3c00011400000ca0492c02810420030400850000011540800440052401011420002442820c00031c018334a3052c000104200b04008b0c61011480000010050400842c20010c10850800043c01430421052001810420000400430c028108208924a0080000010420000440810420010400002447011400410420030400850c00010443830c60031c01812c80000011910c000b2c018f0c110f0800010420030400852c61010c50001ca00b2400cd0820033442850000011c03804c41051401010420000440820c00412c41810420050400010420010440823c600114000000111418000028000000b0c004100010000004104000110038014000500028008028000a0410400c13c20801800013000011001000040030802000ca04000018120008b2400000000410404810020830800051c04400400c300608b08000300e14018030100008118410b0060010400c10c11430000020802492402c00000410400010c21071400051c00890cc0050010410400c10021401400014c004104008100200b08000004224300060400034500440000004104008110208f0c00052c024724028900a3420800cb0ca04004004120000110400300200104020100204300000d1000c71800c00000410401c11020891400050001800443c300a0410400c10021402000010400812401080060050802190c128300058208609628c1c01800410400010021031400050c004104004100118b08000324214018030100a08108208b1160010400c00420830000051022440002c00000410400810c204104000114008b2810030020410400c10021400800114c20011001210040052802030ca04300018d0060c32441400c00410400c110208d1400031c02400404c300a2840800cd0051401800c704608128410f0c60010402c100128300000208204104010000000800000400014000004100800000108000030300100100400000104100000404238500010008200101808000104100300004208600004108000600420000008200800304104000000204234a0000c00010410000000440820001040860030010000022822000c91452460000403820050422c00000410030010450800000d408924000b0800010410c200304d38300000708200a0401000010410030000450850000430800010040000001020800030810800002001423021052c000104100300404244500010708600100b08000408210330028104100000104200a1000c000004101b00004a08000004208e1890032000010410800040441450001000880031011400010410030090452d100004a0820090022001805825080012860800031c41420c02c008000104100200004a0850001050810010040000450425c00db0855060010403800020c42c00c004100300304108000010b0831890052000010412c80030410410000070420012800800810410030000450820000410820060031c01801c22c000304a08000b04014508510e2c00010410000040442850000db0880031c11400061420c33032852c600304838200a04010018004120900400300000914000f00000b00000300400500000700000028200200100100000710000104004200000110e00300400100808304400004004700000108200b00000100024108800500208320000904000700000108a0040010010400470000012820030044c14404400c000208108b0002cd14e00600000200010310a0030000410c00010420000023410c824d1480090400430000c10800030000010860490020050400450c000114100300004100004310000100608b0000c02420020010050840831ca0110400420000010820030042c12060c70440001820870c00c604000f0000010002810020010000476c000128200300a1011830070c000504004b00010150800300400108214028a0020400470c000114a19b0000410001031080030040812080c904200000000508524b0040110400470000010821430040c104004710000134308500200114118f00000900008310a0050000570c000008200900108114824f2c80060400420000c10400430000010880d20020000400470c00011420830004410003c108000500a08b00204944200b00a0050820032010080400440001011471430028012462402880092810900cc0c914618f0800401801c01020000010c00002400053c00011400000404051400011c000004a0850000c304000010000e0400012c00000483820c010704210000028b0000011c000004208518000104200304020f0c000104000324000100000704230034008b0400011d40030410810c01030400001c200f1400011400001440452000011020050401c21400011c200300408b0800410482001c72052400010800030400050c00070421832c01020000011c20000440850c00010400010410050400012c000004e0942c02041420c00c00433c00012c20030420820c010404818900a2070800010c00002400011c000104200304008b04000104800304108100030d0420001c20071400012c00030413850c01070420800c00832c00011420000440452c00010420090442021401810c00030060050800011423802c028514000108a0030440850c01030400011c10020042811c00000442851c00013420010402851400014c20000420892c010a0482003ca0482000011000030400010c000704230900008b0400011c20000440810c00010420030c200f0c01010400031410820003071420800c42832400011c20030410850c00870481801ca0940c01000801806812002002402800000430800890000000000020400c10c02800000010800800020401400810000070c05c000000b7c00c104e1002c01810400000000c00000050803810411480000010402010c00850000411c008000000048004104024f1821410000020800c10c20431840c100000700004000004708020610a14f00000d04038104a0850000010800011024401820c120020f2805890000030400810000030801010402401942800000070801811021030000010000010c03410000411c008100204014018504004310a0d100000d0800c10421031841812000072803c000004308008400000f0000010402410c20810000010800802420405c10410001470801450000021800c10c810318018104208300404000000708020110214b0000010402010401053000411400090001400801c505e24b3c11c80000040400c12420831840810000000c028014004b08044111814f0000020400410c50c30000010800810020401442c10882061001890000031c00810000034801810460095822800000050803c110104300000100014108008504004a1c00802422002c10450428431ca08d0000020800c10c210318000200300100408600604500000a0162000000820020000002000000010090031c21000000425c000900408e0010400000031c50000000530820030040860060410000001015000001c22c70010052c00000410080011c41400000470800000002c30010010896cf04a0400001c108300904108600304000000218a0000002820821040053800000410430032820800000422020000412c50010420081c41d620000008708200000008200600114000f04a2c000010208600404408000004000000334200000004708200900a08b00110138108d28314000004208300104408600b0470020001012000000c20822400001800000010890010840400000421400090410830010400001820471400001010820150020860c60410490072820800001c238f0040452c00000410030031140800010470820000005021811012c818428a1000001c20830010440860c204000000305300000110209a0440051c00002811010032821400000423c20010490860010480083ca1c52000000470820000000830c60011420000810400001c214800404108000004000000118414000104608001004d2ca0c61010440ce04224000018108800100100000110200118000500600304800300200100000900e00500000100004310000d0000850000011020020400020060c05c000900a04100000d0820031000050020090c10000060853800011420030000070c00c71820010001c100000100600504004420c1012800060060410c00410420030c00050060811c000200408108000014e00f00a0414400c908400500009500010128100004000720e28714500f00104108000500200318004500a00304000700608b18010110200b0000010000551000090001410000016060020440420423c00c700f0030410c004108200318000500624728100000208108001900e00500004b0c00c128000300008700000104200b04000500508538000900a0410800071021831800410023810880020040823c01001420010000071400c70840030001c100600100108004004d24a3c315000d0010410c00c110218308000500600304000900608108000914e0060080410400490c400500008500004130a18204000218328018800100204108000d0020c318004500624128000000608d3c010104200f00000500008f1c00030001c100800105614b04404120210908c0152800400000400850400071401800400450000810400001403811400014400000ca0050c00011c20000400850000011001801d60031802810420003400850c00010c00800422820001010850010000820c00011c00031c110b0400070420000400430000012c808c04400d3c00410420030400850c00051401800410012401810420031c03893c00010400002421053800011420000500820400070801890071c20c008104200f1800810c000114808004a00500018134e0030400872000011400031130050c00070420000403851c00010c00832424051403010420000440850c000714018004620204008104200300018214000124500304100714000134200004004e00000a1401811c40012400410420033400850c60010420800413052c01811080030440850400010400001c41090c000704200004028108000108508500a0021c01810420090410850c201014018004a00300028104200364014b3400410c00032420850c00011c20000410850c00011c03031ce20b0400810420003400830c600114818004a00208010108e00300008244000114000114100114000504200004a049000101044086242205 = true := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem ow_8 : outer ([2810, 2882, 3289, 3899, 4233, 4721, 5153, 6374, 7740, 18233, 20098, 28730, 29114, 33066, 36204, 36806, 42462, 42596, 42681, 44644, 44807, 45054, 45273, 46076, 56444] : List ℕ) 21 213 0x38000000010b3800015c00000c00450000030800c024014b1801810002c00810810000021c23800403020001011000400045c20000010420801000020c00040404400c12800000010830cc00010b0800410400000c41050000041c22000c00420000c40050c62420880000014cb0800410831400001c018004a4c200034a0820800000021804c104508018a2910000073820c000110200008108000f0d62d40000414c200010011a2c00040022000870410000020880cc24414b2803010400403c108500001608208004000200018a04554301f40000000104b08000110e0800015000000c12850003010820c064005a18004101d0001020880000043822000440420001803000cc2431450000410820801000020c30040458400472820000040850c30041023c00810400000ce2c80000031423c030028200318100514f0875c10000014c20001011055c30013400400d304400010b0820801000021804c10443403c10800000071c20c000a1020121c134000201e5c200004104208010004a5c300400bb000c108500000108e0cc0441431800400400001041050000040820800c100200018d0450c324714800000138b08000110b14200110800004a2c200034a0850c000040218018100b0800875c10000020c23804c12820097c108004a3900c50000530820001010021830040422000c704000000a0880cc00d10b0801c10412400c12d10000131c22c02800400000400402010000c000030f0001401800400000040802470000400833c73005400020400000412800c01000401830411000001821c00000c50803c10007c000f0421003405820420000400802c40c014c08010a0002400011000000441c00400041c044300a10008004204300c0456800c10000800020c40000400830482000c108000600d1c11493431002c00020400040400800c01001460811ca0002402821433003440403c10010400032cba4014018204a0150010800c60401442970422001800132c00000440800c000c0482030c110000038204200404008044100014000a04200024018704318024408004200b14038034b0402000010400040443800c010035418200a0000400422c33000c52862410017400040c41000c01020420030400800063000c30897c5000bc000a0c00000423820c000704008125a0802c00c20430000410460c100010000d0421c014018504b30000a0800960021c5392c561008400020400040400860c01000480831c10000002821c31003442920410011c00030424000c00820460010510800c610014e3801d70000400012c000404438a0c000d2412830031002400420420040400861810011400040c40000c010e04320034108000600d0400831852804400110400040414050c01004c41810420802401821433000c506320a0012c000b0cb10014018204200400008024604114c08a24720024400100000300208000034500c00600444d0000410000010020c300004500200728034900a04508000d00144100004700000c28e0430020410800000022c300004500e0071c01410000420800c100e2430003410080d30440800130410800010021510000452c03c10401490061c108000910204b0001010020045813930000410800c10070830040511060c00800c200104d08000310214f0000420000c31041430040410800c100208000c04508200910044900004b0800c104a1410001c700600928204b00204108000100114300004b0800473401410023413804402822c900004700e0130841460000410800c10021430040412020c704008000a04308000610a04f0000410000c104c14e0120410800010022c308404551e00108014800004b0800411025c300065100e0c02842c900104108000100214b0000423000c31001430043410800d90420800800c700c01b10a0430000410800c100e14300405350600728014100204508000310124f0000440003130840850060410800c00021421810451420195801490000420800c11050430004010020cb04408000c04108000100a1430000541003c10400d10061c114000330244b7802c520e00358120f0000410800c10020c30040457020c02802c900105308000b10a1410000470000c310c0430020412000c104208018404509a00610014100040b0800c104e1430001d100600908224300000a0050002930010090040000012c20080c400500000008000304200400010104100204008100500014200818400b0000000c100304138100600604700025a0100002810410060400450c00002c100e04100314018d05700000908a00e00114000a0c61058400000410030430820c60000470021c00010002811c20082c32910400001c800204130054c08104100004008a0030001530011160040400001010030431c20c60044400020021080030410410030440856c000008c0030430040c010a04200234008100500c0420023442905400000410030400840c20002c50000410040001811420000c40473c00002c000504a10416318104100300908200500014b0092490051800000810030432910410030472026c01000050810410080400850c000035100104100404008204d0000db08901e00a1402864c20502000000410030430850ca00015708200900a0000415c20083432813c00000480020437040c61010410020400810020001422880410034400002c10000410840c60064401800d50af0030c10410030440423c000010100904900214018404200800308a001001144382b4a30084000004100304008a0c50000471811c00010000811c20080c429724000050000e0411042c32810410000500850050000cc08e24e0072400000c10030433810c601304708200910a00b04104101b0402850c00000930030410040c00002000800400130000410400000002820800040c05800400ce00000a0400000c208218000100e0802402820000410400c01010850000014c20c00c010200034108008000104104000408b0861000030000010400c00011021400014c200024010000004408b00310114800000a0025400830850000410400c02411421400032c22491801480000010530c00cd0421804c01c108000400b00004104020000114200000b28238004011400018128500064144b0c00c400268254138c0000010400c00c10822000012c208024028200005008320c0ca1410000012020800c400200004104008000104214000408204610010000000a04200004d10218018100500008168b0000410400c010114d0000040421402400850063410942000c104218004020108a3530050000010400c00015020800010c208000004800604708b00310240e00000d00228004410e0150410400003c108b140004502189240a4800000a0540c00ca0810406011d10802440020000410406000011420000014c20400c01000010811c800000104914030400b21208320b0000010400c00411024400013020002412c80030420822030c104e0000000410802870050060410482c000128208000410244104011700000104b0000c25821803c100808000404b00c0410400c010108a0000042c22400501080061810830000c14410400c420e09e2810030000010482400404400001110000c00001c03000c00800410001000000450800c03000400011c40000420021400000512002401003404820072802400014c00000420800c00000401890ca0400010822c80002411402000000420032c00800c10011c00000410800c01020480011c30001402810400010440800c00001400950532802410011c30000021c02c010104900934210014d0020c018304a0000000003423866c00800400011c300004a0800c00070401800c10000411822c008424538018020004d0010c42805410011400000452800800940490c900b2002400814c30031810800c00000401890c00400010011cc0000450800c00430430011030000cd0021c00800413801c01001080840d05c044000104300004208d0c000504018905a2002411022c82830050003c000004200a2c00800410011c000004a04500011304118d1c40000400412800033540860c00001c04800c12802410012c30000454006c008c0490011c420014600214020304128624000004278d0001c04400011c30000420820c00170400010c40000013022c00840453803c00400430030c40800c10011c00000412852c01020482041cc2001802810430012440010c000714020a04008004100108b0000050800c00c10410131820000420022c008904905500010024d4820c52803c00014430030450860c00070401800c12002410821083032413801c200100000600420500005000000100014000010101c00b0142cf0000470000013020430000c108000300014500004400000110e2cf00c04108000300c5ce00004500000108a1490042c12082400080890000430000c90400430001c50860030012c00000472800c11021430010410000c710014100004700000105a14b00404908504300a0d10000410800011022430007c10860012883c90020420000c000008700004108024d0042c50000473000012810400040c15c004708068500104b0000c13421430001c508200300a14b00004b0800c10902c600404120000f1081c50000450000014000420001c20832400020810000470800c104214300040100000310050000a04b0000c910824f0010410800430020c300004708000105a14b0020412080c72882c900204100000900014300010108800100a2c90000426800c010204300a0411400470401c530004b0000012811400041cd0823030052c80000470800c10821430001c10860030481490060430000c910004f00004108000f0022c10000452800012821430044c10003c010008100a04b0000cd0421430001c90860032812c00000540800c110c24b0010410800cf10214330004708000100014700004108a0c90122c60000410800011020430000c10800010800820040420000c010e0870030410802430442050000470800010811400041012082471081c000101000500a04100804b0020000010870020000000020000410091810070000001ca0080490440000030400151c300e0000002c200210808500b0061410010400020000001020030440892c60000480003c300f1400011470020400040000070410090063814400001c20020410810c700204000004200d0000012c600304414d1ca0000410020c30850c00001c100e0400840001010470031cf00624c0000420002400000c200614100905208b0000000850030040810c62800400101c100e0410015d10080490440000063410010c42822400005c20020440850c60060410080400040000012c70022400051880000410002c350a1400001530060490810001020400000020011460002c20020410850c300614108804904b0000001c20030410912c60400420021030050cc0010c100204000000000110130324608a0400000420000430840c50040400080430160000010870030043813c60000410010c11021400001c20070440440000930482081c40162110002820022400050d20060412890402840000001c70030440810c63000400001c201014500114600b04d28400010608108e00e1c13400004c200204108c0c60160411880490460000012c70022400003c20000410022c30850400001c100f0400840001010400031c300a0410000420003430850c5006141201047282000000082003004081cc60000401c000010a0000411c00c02802850000010800000000021401800402403ca0820000010820c01000421800010000000441c500000a1822002401070000cd04050011a28c0000010820800401421801810401800071080000021c208000000e08000104c00a0c22c10000044c83c02410820003010000000c604000000108208c0401422c01840450401c108900001608e0c01014481800010800870c114200004704208000000b0000400450c03d02910000010820000c10421400810000000870820000411420c010004e18000104124304438500000608520004110b0002812001401076880000010820890000020801840572400021010000071cb0c01011021800010000060d35c00000444c260020008200318104204034a0510000010820800411420c03c104020024150800004a1c20800000064800000420830c11420000070511800010420030410000000962850000010820010c014214010404144038a08200000108e0c004104b18300110020e0441850000421c208000000f0031cd04c2401022810000010820802411025c018100000000610000004a1c20c010820e2cc0010510020ca0850000040883c01010820022c11482002870480000010820890000024801800452002412910000075c70c010104218000100000608114200004704268000d10b00304a0410c03cb2850000010823c030034000004c2800000000403800450804400800400001402800c10002c020f04a0002c00020400000440802d20001400031420000c00470400001c13800800004400810c21003c01821480000042800410001c81841d32000000020400000400801460014060002442801400c21c30040410802400001401824c70002401130510002420400c10410510862414002400020400010450800ca00014800900d2005400870422001001c000000104068304500018018134f0000440800c10001001833ca0002400020403000450801c61011c10122420400c00423430040412800400001c03010ce1000404870420000001800c100124568444a4000000020400090410804420001400001c400014028604300034a1482c00010400832531004401021ce0010420400c100008818d1c120008000204014004008214600114800900b0003801823430040440860000000400c30450002401810460001c42800c10c12c10872422002c000204000304508504400014800a1c20400400470421803403861400014402810ca1002001821460090010800c10001401821070000000020400130450aa18610105400024428014018210300104a2860c00081c03831d01004c00870420002400400c100164918604100024000204000104408e3d200014000300e00024028704320435a38b00000104008304208014000100000100214100004500000000824100a1c100000d00e44000004100a0011001610060471800010022c30001c500601518020900004108000100214f0000410000090410830010420800410021420001c70050031c408f00204108000001a04300006b2180c12803400000410802411023510000450000071000450031c10800cd00e2c70000510020c90841450040471800010410810001c200618704814100004108000100244500004520000028068700604d0800c100214000004100604110014600604108000d00624300a04108234928c14b0000410800411021430000450000070410830011010800c500e04500004a20a0012801570060452000001025030005850060c55800400000410803010022cf18404500000908814500a04b0800c12851410001c70060c758414100404108000900108300004220631304014200004108000100208908004500000018044900a1c10800cd00ea400000410820c110215500604514000110a1430001c70062472882c90000410800c10020450c00452000010400830010420800c104214900010500600338004800a04108000010e2c30080510020c40871400000410800c11021411800452000071082c100a1c10800cd00638500004920e0cc28014700404738000100108300010200604604014900004108000110224d18404120000028c14000100100000408700918000500000104100004400100500014700500900c00018134200304008501100104100204400000018004100648328a0000002c000e2410040000010410020440840590001470091c10010400460410033401850060002480000460021c01801470080000860c000f14400155201000000104100c04408934500004000d2432841400c12c20000490850110071c700204500484008004100f1410410c000008800504000500600104100004009621100014700200c0002402860410031071ca0050000400020410841841803ce0030430850400061020091c900800000104100204408414500014800e2410010c004108200304008500100c15f00004600424028004100800368a0c000004008324940400f0010410000440850c50001470061c300a14008604100334414100600044838204900434c1001ce0080400410c00040941827c00000000010410000440821c50001400080016841403013420030480850110010410c204400404018004100f3c318a0c000024220e4c90170070010410020400844410001440011c10010c004504100334018500500004008006110420c1801470000030850c00071c71831051cb00000104100f04408114500014801a04300a14018110200304008500f00c14f18204f00024010004100f1c10410c00000800861802040040001c00003c01000000010403c004004200000120038000014200004104000000108e0400041020405400080001410400c030614d1400000020801001140000163400000c11420000070852461401c80000410400801010451400042027800400420000410850c00011421800014450001840080000010402000cd2820000100010c90401140000410420001011411400041422400c72000001810400cc10d14518000120208024011c0000061472000010420003c150504c00400200004104000010108814000000220028011400004508400040114224004104e0801011050000010403c00ca04200000408214124030b00004104c0800011114400041c20800410020001010400c600d1421400010010000400840060041910000c11410001c71050c63874000000410402c01014451400042021800c028500604a0880c000114b0403011050405840080030010403000410420000000023090001020000410450001010823800041c22001472ce0011810400c410d04518000104208010011700600d14220000128200018408508524400800004104008010110e0c00040011800410420000410850000011411800c11c60005440800120010481000d32820000132020c32401ec0000410472000015850400041c20400c40050091810400cc24d14b1400000020803c41140030053440400001c00003411003c00000400000c45800c01804c00000010800000401401000c00402410012c00000423800c00000401811c45002c13024c00000450000c000008000404400014000104400024a08024028004e4891072801410011c00000442000c01070411810000800060010c30003450402c00000400060c23801401070c00000450800c01871421921cb0000410010800040411000c010004500324a1000812821c300004528018001314000d0c02000c00013c72010010800000000452003c40403410012c00000420000c010704818c1da0002460011c30c41451000c000004000404414014058e0480000460801c00c21413890c02002410012c00040443000c000004d2010010800010421400000450460c00072c00050c20000400011c81033410802c02800430090d05801410015c00000542850c01070421030c01002460011c31871052853c00000400010c44000c018e3c00000010000000471491801c50004410011000040421050c01000481893c73401411821c30000452013c000108000404020014000104f30324a08008000004e2093c42801410010c00040440830c01070491810010000060011433003410463c00080400090c21c01401072c800004d0802c010b1420cd0c02002010012c000404a1450c000005a2012441002410c21c000804500f0c400100000900450000004700000100205b0000450000010081c300004300000004214000034138500f0011450000430000010401430041c108600700008100004700000d00414f0000410800c100c1450003410000c128244200404509e00300820900004b0800c11061430000c17080000422c00000450000011001430000440801830003850000472000c52820830081c108000d4061c50000420000c11820430040c10060c30042c200004708000510a14600004108054310e0830063530000000402c00011c50860070000c10000473800c10041430041c120024359408500c05000000110a4480000420800c10051450000413800c928214900004118800710a0d500004d0000c11001430041c10860000002c00c004508000d10114f0000410802430622c50041470000c14c204b0041050140030081c90000422c00c128e1430003c11480c91048c500404300000110020300004d0805430000c10000473800000021400011c110000f1011450000440000c104e1430041c108634300808918004708000d10614700004108004110414500f1010000c11004420060450860074005c60000470800c11040830041c13800000421c00010450800011010470000450005430076c900005f2000c520208b0002810830061145c80000420000c11001430041c10860c72800c200c00000300604000200200a0000001c200834400400000004100004300200000504200000000a0030061410061c40050000001d30030401040020060470083d20010000015c20020440801c000008000304300414000004500214808400500104c0081032877400007c10030430020c61060410000000020000001420033400453c000004100504138b14000628700205508100e10e1400110c200a2400000930030493840c60020450001c31030000011c20080440050c00001410140430020c50001c30000000850020070440083c40451400001c70020410800c61060400050cf0010050000c201618468420000004100304314414000c0420020440080050c11410081ca0020400001c10030401040cf00704400000008a0000011420020440452c000014000c04100a14f00044600234908100a0020422003431173400000820030440040c61060411821c900a0050001c20031001050c00000410080431860c000d4c700000008001304314031c0c40052400000cb0030413040c70060471892c33410000015c200a0440100c000008100304300204500004e00224008500528104d0080d628b1400005010020430820c610604010000008a0050001420063440443c00000410000411c31400064c20020440010061861410d41870122000000830030401040c20002c00c02001021804803000000c04c200000308020010014200000c0401000cf08000000138300000014b0c004134018010114500000a08208004000218018100050008704800000708618c10010e0000000400000de0c50000010820801002421400440452031821d10000070420c00040820801c13400000012850000040820801000170000040021400471c50000011c508024104b3803c108000c0d34040000010820c010010218010104508024408000000708b0cc0041450000010402000cb08200034108200000000a0c030400b30308114800000a1820c00451022800801c00000c304b0000500821c01001420000010450c00c210500000138e08000114208004134020f34618500000d0420800c00021830c100500000128800000208518510110b00000104000004e2c50001810820801000421860c40451062870800000012820c00041021831c11400802442c200004708208010001700000400454008708200000138600000110b5c00801400070c10d10000040820c00401021831810454801c204800000708b0cc0041430000010400c00db1050001011c20802410021430440141433c71c50000020420c00cd0826023c15c80000012840000430823c010014200000a0425400470800000011c508000104b48c1c10802022cb2c50000011c23400400400000440800c600014018004a0000801802c00000c50803c00002800035820801400020400000406800011001000840052000400810400003440800460001405834c11000c00820420000450801400401430037c20002400054000000450402410040480862471002c02810420030400800c600014008004a2000001022da0000041803c00010400010c31000c000204000404108014110008d18a0500001800530430000c40800c400d1402090c60402401820420040401400c01003550031c208004000b1c01000442800010041c02830054003c00820420010440800c600014018a4c10001c01820831400c51c02400010430031041002c00020400090400400811000c80821ca2006002810430003420910c200514018004350000010204600400508014010004c0010520000c00031406000410822c10024483066571001400420420130400860c30001400890c70400400822c80c02442800400011c00033c20800c00020400000480860011001611840020002400ce0430000c40880c600404008b2c11002c02820420040402800c00404c30021c41003800065c020904404524100d1c03830c31408c03010430030420860c600114018004a0000001022c31000050801c00010480011461000c000204000504019e0c11000ac08f1d71c00410010000030021430000c10020010011400060410000010020c300004a00000704244500014708000100608000034400e00008c04800a0410800010021430000450060010401490060420800c300204700004f0000c510415500004108000100114200004d2021871c80c10020410800cb0421c10002c50060012931400020410800c000208500004110000d0801430001c308000104a3890000410023d22846460010410803010020c30000430820032811420060451800c91052cf0000470000f10420450000410800010021400040455060c01000890060410800031020430001c500e0130441450060410800c10022c30010530800c410414100034b08000110114100034700e0c93442c30020410800c100214318004550600108008000404408004010e08800004100000b2841c300004108000100a0c30040423020472884e10010410802451021430801050080030810490060410800c100214500c0453000c10401450000c708000110204000028b00e0c010409b0030410800010021430800454420070480c10020422800cb10a1c10000470000cd10414e0000410800014011450040451062470801470060410800430424431805812020012841400040410800c00100830040415000062843430001c508000104a5cb0000420050dd0870440000050020001410080490030000012c70030030060060000400023410000000010410030490820000001030030010010001800420000c30850050060470110400040005810410030400820c60000420011c30055400041410080430440000041c00020c25003403000410020410850c50001530060490020001012c20030040813c600004400034a1070c000104101b04008d00000008400e1c601a04004004200834308504301814000204d04400008104100304408514500015400244100414000d0c10000442820000030470030041012c82800410000400820c500014a00104000400018109a0031431893c10001c00020c210054400104100305004400000014700904d0042401800420020c10810c600c1471860451020001010410030000810c200004b0001c90030400061410070402860000010802823527108460400410030430850c50001411880410040001810c20000c438a2460000470023c109014c0010410140400820000000d40810040013c00c00420003430850c100414018204028000038104100304408514500014200204300424000234100804404100000c34738525a10a1431800410020400850c200014408e0462040000812d500300328104600004000018a1100c500104100304008500000009c1491c10042400000000800800020000410400c010014514000134000004010500008704000010205900000014e0c01000440000010400000011420800041023800000c00000410800c00ca4411800010020920c00030000410400c01c11020000041c21400401080000010910030411421400001c128024408b0000410400c00010423c00011020062401c200014404b20000524b00000100b08008c0050000010400c00c11420c000404220024010200004a0830001020461800011c208504120500004104010000108200000a8020c01000400000010820060c114114018400908000a0030000410400c01011451400010820830401070003420480001011020003001c130028428b0000010400800010821400034c204024008800304408b0c00ca0480400010020020840020000410400c00011450000014c21805801080000010940030c10421401040481402811020050410400c00012820800011020860404000003470452000ca08100028700e0801030030020010400000c114214000444224000010800604108b00010d38518000008108a0c414b0000410402000010820000031c204024429000900108b08404114204058400508008c00b0030410470c01010451400013020013801020000840430000020460000411c5380144220000001040 = true := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem ow_9 : outer ([2810, 2882, 3289, 3899, 4233, 4721, 5153, 6374, 7740, 18233, 20098, 28730, 29114, 33066, 36204, 36806, 42462, 42596, 42681, 44644, 44807, 45054, 45273, 46076, 56444] : List ℕ) 22 234 0x600100000100214100004500e00700826100004100000100e0430000510080000402c00010450800010011510000450000030402c90041c120001200208700804300200609a14500004d08004100a1430001010060c728450100204108000d0060c50000490803c11001430060413800000022c00001450060051000510000410800c100e2c30040411020c908408b00c05708000140a1410000420000c15881430021c10800c500204500004720a00428022100004d0800c11021c30007c50060000400c000104108000d00114f0000510003c304715500404118004120208300010500e0071884410000410800c10051430000418110c128074900604708000100215100004500004c1000430061412800000022400c104114200908115500004b0800c104e1410001c70060c758408900204108000601604500005d2000c12801450060411800c11025020800450060155803860004c10800c10065c30040430020000421400010450800011011430000440001830482c10021c10804990020851800490830015801c80000420800c100214300014100604518004900a04108000410a20f0000410803c90881430060413800000421407801c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030030040060070450021c900800000104100410400100000050100e04300400c18104500000008a00100c14b00254400500000004100304118d0050000c00022420010045814020000442850c00000870030530040400860410022440820050001c80080460075c00003410030400820c20041470000000000000410410061c40453c000004000c04120438f10104700305008101500714201a19500b0c00000410030433810c60000480022490130050c11c20080400851800001410020430030c018604100000008a00500014001a3c20444400001010000412850c80061c70021c500100008104100f3444d114000008800304a00414618104500204009600200114400110d0006c00000410030433890c500004008000008400c0411420030440450400001c70190c10085400860410043c408100500040278e0c90101c00000810030400840c10180471821c901000028104100834419a1c00000c000e3024020c418104d0000000850030071443861c40050400000410030411820c600024718204900100c1813420080400853c00000910010460001402840410021c908a0050000430882412041800003410030434050510071c718000008b00004104100f1440411400001080050c100454710104701204308100100a1420c25560032000000410030433840c50000400822421040052811420000442850c00001c10091c320b04008604100000008a00500014b1550440055c00001c100304008d0c20061441811d200024028104100f3445893c00000480030411441460001c00c030010500010104008010004214000420020024038500000d0400c00015820403c11c50000000080000410403c01011460000030011400401040000411c00004010422401c40822465804000000010400c00c50821800011570802401c200004708e2000011510000040420400c400200018104000000129a14000000268904011400000a0420000411414401811c50804840430000410403c41190450000012020c02401050000413910800011820400445050951840080000010400c00cd0821400010010000001140000440840001011420000071c224004710000018104050010104514002809a54158040e0000010470c000110208010110504024400200004104020c10a2450000000021800401020050413880000011416801c41cb6461011510000010400c004d04218000a1c508024004700605608220000114800000128208054400501518104008024128214000300120308010400000d04b0000c11422401c71c50000012800000410403cc1010850000082023800401140030411c52000010510800c40850451840180000010400c00c41021400000020800441020090470940c01011410000070423800c70820011810480000010450c000410915510016700000a0420c00011820401841c50805840480090410401c610d64e0000010010c00901050060411840002011421400441ce2061473800000010480c00cd08218001020800000029700004408720000115100000410204004401400314104048c1c10561400000021890531080000010540400001c00001010800c00000400800d70401411805c00000454001c01000400030c00801460011c018004a1800000000405420041003c02810400000450800c00001401a50c10000410011cf1401421003c004004300a3c410014100e5c000005304008010d1411060c01402400014430033420800c00000401800445000011022c00000050000c00c70450011c40000460011401040411002c01000450890d01c01400414c30000440800c00051401890c00402410012c70c42473802c000004e0023c20801410060c00000450800001071091840050000400010430011820800c00000400090c12801411821c80000453801800440410130c01002450010c02070490402400000462012445001403014c00000420110c00071401800480000010011c43040011000c028004c0013c41800c10051400000412811c01021421560c02004400014c30031440850c00000402020c40400811825000000450800c01810490031c20000460011c01800421050001000550040054001400c10430000540820c00071401060c020024100108f18448a1c03c00000430011c41001410054c00090450050c01071480cd1c70800400011c30033410860c000804008004a6800011021080000052003c01130420010c02000c60011406120412852c010005d3025c48801800410c00030440860c00071401850db0000410011c83042421003c030104e0033c208014100e1c000004a4c20001041415440005c02400010430013490850c00000422010c12801415824c00040450000c100100000f0041450001170000010010470044c50030030082d100004a0000050421430004c10860010040c00040440000001000830060410800060005c100004500000104414b0040415003d30165050010530000c11020430001c500400300114900004b2000c910e14f0000413800470424450003470000011000800041051460c000008100004108000d0021430001c108000304a1c50160570000c11080670010410803030041550000470800012811420003412080491052d10040430000c10404430001c50860010000c00000473800c008408800304114000d1142030001c500000104a04b00404201e5430072c90000430800cd10214300010108800310114500604d0000c11004430060413800c70004c11800471000010041400041c13800c010608500a0410000013420430001c50860030085c900004b3800c54061460001c10800441040c50003500000011001430041cd2061870002c10000470800c50421430001c108000119308000404b0000c011004f0044c10000030081c318004550000104a14b0000415c504710e8e10010530000c11001430001c50860032801410000472000c900414f01a0411000c30421c50003472000011880400044c508e0c000808800004108000d4c21430001c108800304a2cb0040420000c11024430011c10801471000c11800470800010811490041c12003091d62c50060470800c10420430000c50060010082c00000433800c010e08f0001c11800061148c30001c50003c1040a4300404d6863c72002c20030000030061400080420040000002c700314400401100004d0013c100300000c1c200f0440040000062c100300400100500004200014008500200604100804000b0000010870020440815c30000400050c30052450001c10080490440000020470001c350a4400002820020410100c600614100604901600000010e0030001013d20000440000c35060c000614700204020000010108000e0c200a1860004c20021030840c70120410010430440000010c200304400a0c61800410021c10020450001d30030401020000030450030045811400000420000550810c500314002c04000a00000008e0035443843c60000420003c310514000d4c10080440040001063410141c700a0450001c20023400850ce00704100804918b0000012c70020044001c60c00400000c20070c500015101b0401840000010502014831035400004c20020430050c60041411880d70040000001c70031401053c200004d0023c109614000d1c700204968100010a1001030040012640000420001890840c50020412000c028b0000010820030440110c60400410121030050450001c10030400440001070440050d68061400004c20020410800d30061411950422020000002c50030043812c700004b0003c334e0c00050c20070400140001010811441cf0020450001c20023410850c20070410080d20440000011c70020441415c61000400020c108a1440000d300604858400001e0452000034011400000420000440070c50061411940c000d0400000830034801050c60000402002401020004801c00000c00d100000108008004020218018404084024708100000714b0c000004e0800012c00000cd3820001841c208000000b0000410001403c71c800000108208c0c01020c00810400000c11020000530820c01002821800010450860415c00000073830c000410b0001c11000c011004500000108200014000214018400554000734800000118b0c010710b18000008000f0c41450001030481c010010200018d04210019f08100000108208c0011420801c10401802562c50000441c208010000e1800010020030c728200000228b18000a10b0000411400000d34c40000010820800c01421801840452001c11000000070cb0c000414348000134008f0412c50001071c20802400070030c40140c008704e0000010820056411021401800400000030cb0000410850c01002021800010452c60c40810000070480c00011020031c11c02001842850000100820800400020c01840041402471c800000a3860c010d0482030011000070d31c20001840973c000010200304104550028228000000708208c00114248010104020058110200004d1c20801010111830010110830415c500000718518025910b0022806480400ee05400000108200010040214018404510000708100000138b0c00041450800010802030c41450003460420805410420030c401d1403c728800000208208c0411025400810450000d308400004a0870c01000421860010420060c23800000040ce0c000410300304134020f3c62c50000130821400800400000480801400001401800420001c01801400000c22800c10004401845411002400020400000400800c61000c00001c720004004e1405003441400000001c00c30c51008403c10480000040400c110014518a04a0002400020403000450803c70010480094821000c02820420040403800c00000400821ce0803c010641b0002442800410171006033635000000020400030450801461001440120020001401872c32000c53809c000d4403810561001401870420090405800c11003430841c11c00400020403000440802020011c000024b1004c00420430040510800000001401830450001801811c30000040400c100704808614a1002c00020400010400800c61001460021c22000c00ce2c31001411a304000d0401430c30808c010204f0000440800c104014e18f7c20000000020400c00450821c70011c80060040401409870420040405830c00000c008104710004009315a0004822800c20051c01834c138024000204000404e08514610015400005400054004e0c36000c53860000020400830c51005405810420050000400cc1004d508210a20024000204030104408704f001140003b425000c00820430040410860800010401834420002001115c30000c42800c101044844f1961000000020400030400970c310014801f0040400400870832043443974400051c03810571008c01820460040420800c60c11431840410002400020401400450853c600104800014b1003800470420040401460000004d20820c52008400010000010020470000450000150042c300a0410000010070c20000410020071821410020455c000900a0830004070060067a00400000410800010021450040450000001001450061c20800c30024520000c10020011841d50060410800010132c300305308204704874900004108030110214100004700000908a0830010410800c10021400000451030c30801490060470800001010430001d10085552844450000410800010025030040458000070480c100210b0800cd04e38900014100e0cc34204f0040413800010020830010445061c12801400000410800c110208f0000410000001019c50130410800c10061430000510820015841510060456800050462c10005470060c30472020000410800c10021451840455c000708008700134b08004310e04000005100e0c31045c60160410800000010c30040421021871884410000410800011025cf0800450000130530430030410800c10021450000415050c15801570042830800031020830000c10023e11841400000410800c10024c31840452000001014c500a14b0800cd10a1c100034700e00140444300204118000104214300a0450860d104014900004108004110204f1800472000092840850010410800c10161400000532c20c31040810020471800001014430001470080c428404b0000410800014021451840455000010401430060cb0800c30422020001012020c51c21480040410800010060830010535020462881400000410800c11025c10c00470000c00814480000020000000c20031c000e0000010410080430040010001c000224a00000004104100305008500500014a0020440020001800c200800305100000304700c10500700600104100004008d0c50001540011c100a0c02852c20033401c60060030400020420840c40800410030430810c000014300e1810040000010410000440811830001c701a00305314018104100304008200200044100004900304008014500764128a0c00041c00024c01000110010410030440841450001500060510013800422c20030c40850060010470020441045433c004101800004a0c00000840011c90100000010410000430940510001400020c150a0c00810410030400850050000530020410041c01004020000c32810c001310748535510500f0010410020400820c20000c401100301a04008608200310339000100c1c018005610074c1800410030410850c00001421830400040000010410120440842050000470062451015400410410030408050080004d30810c40041801801c70080030460400060802027c24100040010410000440851450001430081c10040c00cd2c20000c038100600c0471424d50841451000410140402810c00002cd08e1c91430000010410020430963c10001c700200304014048104100304908500500014118004f0044401801420080c108a0c000404208314010e0030010410140440840c50001540011d320154004d1020031431850060011c03820c210284b0800410030030450c000009418c1010041c00000000807400230000010400c00c004200000434024024010800004104000010108e1800001c15400c01c50000410400c00011421800010420003c011100000464020004a1810001070050820000020000410400c01011051400040c268004004800034409700310d05a1800411ce0801040840000010404400010820000015023032400c000004104b0000c134e0400040020800430020000410400c00011421400014c208018010800000208b0000c20420003001c138528414b0000410400800015820c00041c20400c04c50001810840c40c598118030100e0000840170000010400c00411420000040850de0001020000410430001010461400041c214028404b0000410400c00010820800011020801001000010051c22000c144200018100609225000b0000410400001011451400044c22000401020060820850030023821800c01c108014110e00300104010000104200000450204624014800004104b0800c10814400040020800810030020410400c024114514000404500004010800600409400004a0420004cd0850cf0041c20000410404800010820800045c218024704000034a0910c60cd15104004700e0801030050120010420c00c11420000012c514124010800004104b00010144e1800001412000442820030410400c00011424400014c20405811200030164042000c5041000c4701908208414b0000410420801011451400041c260004010500618108300310d04618030a04e0003c410b0060010400000804000000454c01c00000400000c214054000004000000a0800c00400401891d00002010012c00000460000c01000400814800800410011400000450406c00000400010442000c05824c008024108000000044e5120c51001410010800000420800c00870581830030000460421c33033562803c000034000f0c04001400011c30000450802401020430003440401410012c00040443800c000005510a0c15000010011c30000450800c000a0400040c20001401820481030110002c00401c20823c00800410011c00000451000c01200481811c408014d2820c00801810401800002c00060441c00c000128600004108000008404e1461c50000410012c00030421400c01000421830001002c10011c30000451050c00010400160c42001400824c008104a0800800000439000c70404410011000000440850c01100411961c10000052822c33031050063c00000800020c00800400010430000050802c004304e4013c42001410012c00040413860c00000484410ca0801410011430000420420c00130400090430000402854472032410800000c05c23220c02804410011c00040421050c01070460030041001420421c00840502863c000104000a0c45001400013c800004a0800c03020411801870401810010c00030440050c01000420822405000010011c30070451054400130400010c21401401820400830010802c00471c55090d02802010017c00000420820c00840481811ca00004d1021433003560413c40010060000002c900004700000900014f00004d0000030020c10000470000011020890040410800060015c500004b0000010071430001c10880030042c00000470000010820430000410800c30000810060410000c040004b00128709200300a1480000470800c110414300410118000710208200204500000110114f0000410802410140c300005f9000c104244000a3410060041005d10000420000c10404430041c10820400022c100004708000110414f0000410800431063c50040430000090020890000450940030015d100004b5000c10820430020c1686147040bc000305300000d10004f0000450800c301c2d10000410800c01021430014c120000f10814500004b0000c134e1430001c122400300208900004508000110144300004100018110014301604a0000c90404400064d00820130020c10000470800c10440830040c12000401042c518104700000d00a14800004d0805430042c50000532000010820420020410860070801c10000440000c11000430041c108824300d2c00000470800011041630004010800c30485c50020410000c040214b00010150400340a0d100004f5000c14c21430044c10060072800890ca04308000510014f0001cb0800410021410000470800c10421400034c120c00f1063850000430000c10061430001c11060c05842d200004708000108204300004108014310038100405320000928204900604508e0060014c60000470800c11041430044c11403070485030040040060020470001c30010000011420033400050000002c100c0430040000004530020400810150130400081c200600000008100204100000300604100200e00a0000001c20080440843c000004101004300d1410014c70000400810020010410060c60421800002d10030430840c61130400081c001300c0010c20021440053c00000810010410820400000420020040840050420440003c30051400000ce0030401840d20040410000c908100000014200e0410410c00000400050420040480014c700224000002300c1410111042a24400000810030410840c610604800200300a0010011c20030402851c00000410040434021400004c30000490810034810400081cd0164400002c70020430040da0060410812400830000001c200f0441044c00000410000410161460010470020000850050061c10c80cf1051400003530030410810c609f0401801c200100c0011420021840001800002c10050431c40c00001c20020400840061120450083c30071400000810030401420c20060411020121020000001c20080440850c00000400080c30161510010c70001490010171811410814cf04a0400001020030431040c610f0480001c01ae00c0010c20031001853c00000810030c128b38000005300200108100504304d1851c20050400002c70020530000d81060414406c908100000014200f0440440c000004100c0432040c10014470020400850020060413040c428b4400000810030410840c60002800c00400421803c100020000018000001308008010000e0000010400c005208500000108508010010b1400c11400000c714500000a4c20c000010208018004000024104200000408e3c01004020000010002000cd1020000411c208000001a4c04c40410521022810000010420c00410821800812000000c42850000420820cc00014e00000d0515000ca2c50000011d70000410425c00410001460815c000000a1c20800c00023c01810482400132910000070853c01011030000010400000440850000411c208000014608018005d10318a08800001f0c20c044110218010100000024104200004408208910000e0000040410400c20c100000108808000110b1800812000030c75c50000010420c000010218318104508058328400000708e2000410420000010002000901800000411910002400020c60440518423415d10000070820c00c11021834811400000076850000560820c100014e0000000420c00530940000014050802412821404c10002063c714e0000031c208030000244318104100024104100000408e1801011050000010400000c610200004214208000115438918404550310a1d10000010420c00410421820c100508008428000004708b08c1000080000050515400d62c500000708f00010104218304108020f0c14050000042820c000d10208318004810000d0940000070863c01014420000010020c005e5850000411c508014028b1400c404104f3c20c10000070821400400400000420800c60001401800ca1000001800400002451c03400000c00034c21000c00025c000004104044100014019b0100006400870400003400800c600004020004a0002401822c60000446800c00000400011421001400070401800452800010014c808f2454002003820430010410800430001401820410000c010204220000038014010128c0033440803800021c00000440800810002c03831ce1000400410430003420800c60011400860c22800001820880040450803c00001480037cd0000c00070402000400401411010411460030001801820430030440800c20001401801d31002400820433004853803c00010430010c21001400021400010410800010001481821c50002402860420003400830c400144008904104014010234f0040040800c00004400031c40800400070400000456822410010c90842424006000410430010420860c600014019b0ca00000008204210024038014030104100304a0000c00023400040410430c100050030301710044008e0430001440920c60011c008024a6800801822ce0010410800400000430013420000c000704019004028501e10108808f2453808c01820430040440860d200714018304104004010204300000514018000144400318208054000314000005108e2530001081841c74004c00410420011000860c600104018f0430000001823480040441c00c00014c00031d61000c00070402000410523c11014d408f01010084c0010000010021430001c500600100014900204100000000508500004100000108039500004708000100a1430001c400e0051c446100104108000400214300004500200328a1400060422000410022c10000450000565804430001c10800010015c50040518023c04000a10030410800c11021430001c50060073840410160410800d700604f0000410800130441450000450800012821400003420063c71000c800204108014d0025c300004101200104008b00404d3800c011208300004a0000c710244e0001c108000101644200004b2020c334414d0010410800010021410004050060031801400060410800c900e0c500c0515000e128034300005708000104114300004d0050c058404100a0410800c60020431800432020130931490060443800c11025110000410000040401450001c108000100a14000404100e3c10802cf0060410800c11021430801c50060010412c90020410800c000e08f0000512000c91021550000470800010025c10003450030475808c300104108000d00214318004508200328014000604d2000c110214300004d0000c74c40410001c108000104104b0000541021400900a100a0410800c11021434803452060135800c20020410800cd00e2c500104100000104014500004508000110a1400001c200e0c71042e100234108030d10244318005320200104114b00404d14004000208100004514004610038900010108000100e0c50040444020c91d050200300500100715100204e00400000104100314400a00500004200024100400000114100004008400000a0840011c400a00028004100b3430820050001400080400040001013450030030810d100044400218300004000404100604418100000010300324140474c0400420000400850c500c1410110490030000810410032441ca14600004000204200f0c30013410030400450000013c700200f0016c00800410023430870c50001480150491040001812cd00004008e0420000420007c100514000504100f04928200000008000e24400a1461800420030430850d10041530020400000001010410030043813c50000c800234108438c0011c100804009400000c1470031cd0232400400410003410850c500004018e0420040001810850030430850c10004d400214c0100c000604100804005100000034508501114118f2800420000400850420041441810520040003c10410033c43821460000400001010051450011410030430840000030873821c400004028004100f3430810c30005c308504004400010114e00300008145100014700274300324000604100404f3af0000000400c304201c5440400420000410850c10071411820c910400008104100324438a2050004480020ca1040cc0014010000400420000011471810050012402800410023430820c50001c808d4490040001812ce0030430850c80000420001c110004000604100f04428100000008708e2413843c60000400402401030000410400c01000851800010000802804020000500400c000108200000c1cb0803400000000010400800c10421400040c214004010200004538000000135120000108201e0400c500018104010024a1050000000023800802940000010820c00c11420401843050800010080000410400c01040451400011020820c010c0000470480000013410003041c504014c4c80000010400030410821400040014402401040000411ce0c00c114218000150208654400000018104020000104b0000032023800400600000010840000011423803041c56805471020000410400c010d2851800000020010401450000440450c00c11020001c11ce0801040080000010403040c144214000420220000008b00304d34b00000104108000110204c0c14030001810403c030d08200000a0010c03406910000010940000411421401c40450802440000060410400c010504e1400010c208904010200004505700000158b0000441451405440450020010400860c138214000000818008010200604439d0c00c11420400010820030440050001810403c010a10e0000011c238010310e01e0010820000011410801841c50400011080030410480c010d0451800100010910c01c40000470480c00c114200010a1c208058400000000104000c04104214000304294004a10f0060411c40c00012881800041c208e4c440200018104320000108500000000b30008005400500108c0c00002c00001413800800000402000445007411001c000004d0400c01000801953c32000000011c00000450803c0000040002244500141047ac00000450800c00000401930c00000460011c80000022800c048004c0960c13002400024c00000450003c01071410051c40404410011c33843421000000000407810c51001411011430000440800c00473421840c00002400010403030410802c00800480000022800c13050c000004114024000404014304e2000440010c600f48d0400c00000430023d35000000022c00000450800c01011420090c00000410012c310418a3802c000004008a0c40804415814000000020000c010414118f7c10800800011c03030420800c000005a0093c404014128e08300004508f0000020401810c000044600114f0041416800c00400452013c41c02c00020400000450924401071480000022000410011c31843411062400000400020573401411811c30000450400c028734218d0c00000000016c03010450853c01000550090c43001410474c000004a0022c00070407850d00804450011c80000021000c00000451961011001400023c00030450910c010a1420120c00003810012c34443413050000020400c10c41001811010c00000444000c004714e18418a2000400010403030520833c00000480000022800c13052c30030410810800140401030405000460011cc0045510400c02880430a13c45c00000022800000450022c00010000030040c50000450000010020430011cd00600300014100004100000110208f00404120000000a50300034b0000010400420001c101e0010020c900004700000d0812c300040108024f00438000004a00000110214300404508000300008500004b0800cd00714b0001c10880431022cd00f0430000000404430041c508655b0084410000430800c110214f0000413800191012c500a1420000c110204000004108400300014100004530000910e0830011c13820cd12214b0000410000c110004b0040450000000022c30000440800c40441430001010800c13542c50060470000011012c30031c20861830002c000004b3800010021460020411000091130850011cd0000c128014b0001c10955430020811800471000000445030007c138004b0540c20000530000c11020430040450800030002c10000420800cd28e1400000410820031041610040450000011000430011c50060cb0020c90000414400c108214f0000412000000445c300c34b0000c10424430002810860c10002cf1800473800190011430021c108804f10e20000004300000110015b0040455c00070880810000430800cd28414b0002c10800434022c500c04b08000004204300c1040843430005c10000530800c11021480041c11400121012c50033530000c14c00400000410030031021461800453800090840830001c13880c628e1450000410800c11020830044c50800000002ca0010010000041000041000020000001c10020410040030000450083c300a00000d08200204409000300104100004400400000014e00324030100000204d00018300500000105a00204400260500014000600100a0400000c200334010500800a04100104650b1400001c20020440400c02860810150cf00e00600028b0000400843c2000054008243b011400064c200304900100600304001204f0022450001c700b00111c0c001a04b0083c08100000014c10020440840c610014100c0c300a5400000820031403840060010410000431047400001470080430010c00461400033420050050000430020440843c50000470010012830c000410200204008000600304100204d0140430001c50034800440c00070420850c331b00000145300004400119e1001400041c30011400001c200318110500f00f04100804b0821400003c20020010900c07062c118e0c000a0080002c10020400842d20000590004c304a14000d08200305d00e0060010403800420040450000ce0082431010c000604d0013c91c50000010420020440800c510014100d00100a0400002c200334038400200704108204334b3400001c700f0530010c010308018c3d20820050001d30000410840ce00005700824368114000650200204408500601304118b0ca00a4450001c70030002840c008204418010014b0000014c10020440042031001410111c204a040000082003349105006 = true := by
  decide +kernel
theorem rep_range : ∀ n : ℕ, 2671 < n → n ≤ 98000 → n ∉ ([2810, 2882, 3289, 3899, 4233, 4721, 5153, 6374, 7740, 18233, 20098, 28730, 29114, 33066, 36204, 36806, 42462, 42596, 42681, 44644, 44807, 45054, 45273, 46076, 56444] : List ℕ) → IsRepresentable n := by
  intro n h1 h2 hn
  have e42 : polygonal 42 = 2625 := by decide
  have e63 : polygonal 63 = 5922 := by decide
  have e84 : polygonal 84 = 10542 := by decide
  have e106 : polygonal 106 = 16801 := by decide
  have e127 : polygonal 127 = 24130 := by decide
  have e149 : polygonal 149 = 33227 := by decide
  have e170 : polygonal 170 = 43265 := by decide
  have e191 : polygonal 191 = 54626 := by decide
  have e213 : polygonal 213 = 67947 := by decide
  have e234 : polygonal 234 = 82017 := by decide
  have e256 : polygonal 256 = 98176 := by decide
  by_cases c0 : n ≤ polygonal 63
  · exact rep_of_outer _ 21 42 _ ow_0 n (by omega) (by simp only [Nat.reduceAdd]; omega) (by omega) h2 hn
  by_cases c1 : n ≤ polygonal 84
  · exact rep_of_outer _ 21 63 _ ow_1 n (by omega) (by simp only [Nat.reduceAdd]; omega) (by omega) h2 hn
  by_cases c2 : n ≤ polygonal 106
  · exact rep_of_outer _ 22 84 _ ow_2 n (by omega) (by simp only [Nat.reduceAdd]; omega) (by omega) h2 hn
  by_cases c3 : n ≤ polygonal 127
  · exact rep_of_outer _ 21 106 _ ow_3 n (by omega) (by simp only [Nat.reduceAdd]; omega) (by omega) h2 hn
  by_cases c4 : n ≤ polygonal 149
  · exact rep_of_outer _ 22 127 _ ow_4 n (by omega) (by simp only [Nat.reduceAdd]; omega) (by omega) h2 hn
  by_cases c5 : n ≤ polygonal 170
  · exact rep_of_outer _ 21 149 _ ow_5 n (by omega) (by simp only [Nat.reduceAdd]; omega) (by omega) h2 hn
  by_cases c6 : n ≤ polygonal 191
  · exact rep_of_outer _ 21 170 _ ow_6 n (by omega) (by simp only [Nat.reduceAdd]; omega) (by omega) h2 hn
  by_cases c7 : n ≤ polygonal 213
  · exact rep_of_outer _ 22 191 _ ow_7 n (by omega) (by simp only [Nat.reduceAdd]; omega) (by omega) h2 hn
  by_cases c8 : n ≤ polygonal 234
  · exact rep_of_outer _ 21 213 _ ow_8 n (by omega) (by simp only [Nat.reduceAdd]; omega) (by omega) h2 hn
  exact rep_of_outer _ 22 234 _ ow_9 n (by omega) (by simp only [Nat.reduceAdd]; omega) (by omega) h2 hn
theorem rep_upto_98000 : ∀ n : ℕ, 2671 < n → n ≤ 98000 → IsRepresentable n := by
  intro n h1 h2
  by_cases hn : n ∈ ([2810, 2882, 3289, 3899, 4233, 4721, 5153, 6374, 7740, 18233, 20098, 28730, 29114, 33066, 36204, 36806, 42462, 42596, 42681, 44644, 44807, 45054, 45273, 46076, 56444] : List ℕ)
  · exact rep_exc n hn
  · exact rep_range n h1 h2 hn
end OMA_A373421_Proof
theorem A373421asm.r1h2r1h1 : OMA.R_oeis_a373421_R1_H2_R1.H1 := OMA_A373421_Proof.rep_upto_98000
end
section
namespace PracticalPentagonal
open OMA.S_oeis_a373421
lemma complete_subsetSum (S : Finset ℕ) (hS : (∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y)) :
    ∀ N ≤ ∑ y ∈ S, y, ∃ T ⊆ S, ∑ y ∈ T, y = N := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro N hN
    exact ⟨∅, Finset.empty_subset _, by simp at hN ⊢; omega⟩
  | insert M S hlt ih =>
    have hMS : M ∉ S := fun h => lt_irrefl _ (hlt M h)
    have hS' : (∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y) := by
      intro x hx
      have h1 := hS x (Finset.mem_insert_of_mem hx)
      have hxM := hlt x hx
      rwa [Finset.filter_insert, if_neg (by omega)] at h1
    have hM := hS M (Finset.mem_insert_self M S)
    rw [Finset.filter_insert, if_neg (lt_irrefl M), Finset.filter_true_of_mem hlt] at hM
    intro N hN
    rw [Finset.sum_insert hMS] at hN
    by_cases h : N ≤ ∑ y ∈ S, y
    · obtain ⟨T, hT, hsum⟩ := ih hS' N h
      exact ⟨T, hT.trans (Finset.subset_insert M S), hsum⟩
    · obtain ⟨T, hT, hsum⟩ := ih hS' (N - M) (by omega)
      refine ⟨insert M T, Finset.insert_subset_insert M hT, ?_⟩
      have hMT : M ∉ T := fun h => hMS (hT h)
      rw [Finset.sum_insert hMT, hsum]
      omega
lemma complete_divisors {m : ℕ} (hm : IsPractical m) : (∀ x ∈ m.divisors, x ≤ 1 + ∑ y ∈ m.divisors.filter (· < x), y) := by
  intro x hx
  have hxm : x ≤ m := Nat.divisor_le hx
  have hx0 : 0 < x := Nat.pos_of_mem_divisors hx
  obtain ⟨T, hT, hsum⟩ := hm.2 (x - 1) (by omega)
  have hsub : T ⊆ m.divisors.filter (· < x) := by
    intro d hd
    rw [Finset.mem_filter]
    refine ⟨hT hd, ?_⟩
    have hdle : d ≤ ∑ i ∈ T, i := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd
    omega
  have h2 : ∑ i ∈ T, i ≤ ∑ y ∈ m.divisors.filter (· < x), y :=
    Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  omega
lemma practical_subsetSum_sigma {m : ℕ} (hm : IsPractical m) {N : ℕ}
    (hN : N ≤ ∑ d ∈ m.divisors, d) : ∃ T ⊆ m.divisors, ∑ d ∈ T, d = N :=
  complete_subsetSum _ (complete_divisors hm) N hN
lemma practical_mul {m n : ℕ} (hm : IsPractical m) (hn0 : 0 < n)
    (hn : n ≤ ∑ d ∈ m.divisors, d + 1) : IsPractical (m * n) := by
  have hmn : 0 < m * n := Nat.mul_pos hm.1 hn0
  refine ⟨hmn, ?_⟩
  intro N hN
  have hr : N % n < n := Nat.mod_lt _ hn0
  have hq : N / n ≤ m := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hN)
  obtain ⟨R, hR, hRs⟩ := practical_subsetSum_sigma hm (N := N % n) (by omega)
  obtain ⟨Q, hQ, hQs⟩ := hm.2 (N / n) hq
  refine ⟨R ∪ Q.image (n * ·), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Nat.mem_divisors.mpr
        ⟨Dvd.dvd.mul_right (Nat.dvd_of_mem_divisors (hR hx)) n, hmn.ne'⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      refine Nat.mem_divisors.mpr ⟨?_, hmn.ne'⟩
      rw [Nat.mul_comm m n]
      exact Nat.mul_dvd_mul_left n (Nat.dvd_of_mem_divisors (hQ hd))
  · have hdisj : Disjoint R (Q.image (n * ·)) := by
      rw [Finset.disjoint_left]
      intro x hxR hxQ
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hxQ
      have hd0 : 0 < d := Nat.pos_of_mem_divisors (hQ hd)
      have h1 : n * d ≤ N % n := by
        rw [← hRs]; exact Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hxR
      have h2 : n ≤ n * d := Nat.le_mul_of_pos_right n hd0
      omega
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hn0 h),
      ← Finset.mul_sum, hRs, hQs]
    have := Nat.div_add_mod N n
    omega
lemma practical_one : IsPractical 1 := by
  refine ⟨Nat.one_pos, ?_⟩
  intro m hm
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩
lemma one_le_sigma {m : ℕ} (hm : 0 < m) : 1 ≤ ∑ d ∈ m.divisors, d :=
  Finset.single_le_sum (f := fun d => d) (fun i _ => Nat.zero_le i)
    (Nat.one_mem_divisors.mpr hm.ne')
lemma practical_two_pow (a : ℕ) : IsPractical (2 ^ a) := by
  induction a with
  | zero => simpa using practical_one
  | succ a ih =>
    rw [pow_succ]
    exact practical_mul ih (by norm_num) (by have := one_le_sigma ih.1; omega)
theorem sigma_mul_lower (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    k * (∑ d ∈ m.divisors, d) ≤ ∑ d ∈ (k*m).divisors, d := by
  let S := m.divisors.image (k * ·)
  have sub : S ⊆ (k*m).divisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left k (Nat.dvd_of_mem_divisors hd),
      (Nat.mul_pos hk hm).ne'⟩
  have H := Finset.sum_le_sum_of_subset (f:=fun x : ℕ => x) sub
  dsimp [S] at H
  rwa [Finset.sum_image (fun x _ y _ eq => Nat.eq_of_mul_eq_mul_left hk eq),
    ← Finset.mul_sum] at H
theorem practical_smooth (a b : ℕ) (ha : 1≤a) : IsPractical (2^a*3^b) := by
  induction b with
  | zero => simpa using practical_two_pow a
  | succ b ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    apply practical_mul ih (by decide)
    have H : 2 ≤ 2^a*3^b := by
      exact le_trans (by simpa using (Nat.pow_le_pow_right (by decide : 0<2) ha))
        (Nat.le_mul_of_pos_right _ (by positivity))
    have H' := Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ ih.1.ne')
    omega
end PracticalPentagonal
namespace PracticalPentagonal
open OMA.S_oeis_a373421
theorem even_index (x : ℕ) : polygonal (2*x) = x*(6*x-1) := by
  unfold polygonal
  rw [show 3*(2*x)=6*x by ring, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0<2)]
theorem cast_even_index (q x : ℕ) : (polygonal (2*x) : ZMod q) = x*(6*x-1) := by
  rw [even_index]
  cases x with
  | zero => simp
  | succ x =>
    have h : 1≤6*(x+1) := by omega
    push_cast [Nat.cast_sub h]
    ring
theorem even_index_surjective (a b n : ℕ) :
    ∃ u < 2^a*3^b, polygonal (2*u) ≡ n [MOD 2^a*3^b] := by
  let t := 2^a * 3^b
  have ht : 0<t := by dsimp [t]; positivity
  have : NeZero t := ⟨ht.ne'⟩
  let f (x : ZMod t) := x*(6*x-1)
  have inj : Function.Injective f := by
    intro x y eq
    let z : ℤ := 6*((x+y).val:ℤ)-1
    have h2 : IsCoprime z 2 := ⟨-1, 3*((x+y).val:ℤ), by dsimp [z]; ring⟩
    have h3 : IsCoprime z 3 := ⟨-1, 2*((x+y).val:ℤ), by dsimp [z]; ring⟩
    have cp : IsCoprime z (t:ℤ) := by
      dsimp [t]; exact h2.pow_right.mul_right h3.pow_right
    have U := (ZMod.coe_int_isUnit_iff_isCoprime z t).mpr cp.symm
    have cz : (z : ZMod t) = 6*(x+y)-1 := by
      dsimp [z]; push_cast; rw [ZMod.natCast_zmod_val]
    rw [cz] at U
    apply U.mul_left_cancel
    dsimp [f] at eq
    linear_combination eq
  obtain ⟨x,xe⟩ := Finite.surjective_of_injective inj (n : ZMod t)
  refine ⟨x.val, ZMod.val_lt x, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [cast_even_index]
  change (x.val : ZMod t)*(6*(x.val : ZMod t)-1) = _
  rwa [ZMod.natCast_zmod_val]
theorem five_lift (a b n : ℕ)
    (cl : (n%5=0 ∧ ((2^a*3^b)%5=2 ∨ (2^a*3^b)%5=3)) ∨
          (n%5=2 ∧ ((2^a*3^b)%5=1 ∨ (2^a*3^b)%5=4))) :
    ∃ v < 3*(2^a*3^b), polygonal (2*v) ≡ n [MOD 5*(2^a*3^b)] := by
  let t := 2^a * 3^b
  have tp : 0<t := by dsimp [t]; positivity
  obtain ⟨u,ul,root⟩ := even_index_surjective a b n
  have tab : ∀ A B R : ZMod 5, ((R=0 ∧ (B=2 ∨ B=3)) ∨ (R=2 ∧ (B=1 ∨ B=4))) →
      ∃ j : Fin 3, (A+j.val*B)*(6*(A+j.val*B)-1)=R := by decide
  have cond : (((n:ZMod 5)=0 ∧ ((t:ZMod 5)=2 ∨ (t:ZMod 5)=3)) ∨
      ((n:ZMod 5)=2 ∧ ((t:ZMod 5)=1 ∨ (t:ZMod 5)=4))) := by
    have tr (v c : ℕ) (hc : c<5) (eq : v%5=c) : (v:ZMod 5) = c :=
      (ZMod.natCast_eq_natCast_iff ..).mpr (Eq.trans eq (Nat.mod_eq_of_lt hc).symm)
    rcases cl with ⟨hr,ht|ht⟩|⟨hr,ht|ht⟩
    · exact Or.inl ⟨tr n 0 (by decide) hr, Or.inl (tr t 2 (by decide) ht)⟩
    · exact Or.inl ⟨tr n 0 (by decide) hr, Or.inr (tr t 3 (by decide) ht)⟩
    · exact Or.inr ⟨tr n 2 (by decide) hr, Or.inl (tr t 1 (by decide) ht)⟩
    · exact Or.inr ⟨tr n 2 (by decide) hr, Or.inr (tr t 4 (by decide) ht)⟩
  obtain ⟨j,done⟩ := tab u t n cond
  have jt : j.val*t ≤ 2*t := Nat.mul_le_mul_right t (by omega)
  refine ⟨u+j.val*t,by change u+j.val*t < 3*t; change u<t at ul; omega,?_⟩
  have cop : Nat.Coprime 5 t := (show Nat.Coprime 5 2 by decide).pow_right a |>.mul_right
    ((show Nat.Coprime 5 3 by decide).pow_right b)
  apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
  constructor
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa only [cast_even_index,Nat.cast_add,Nat.cast_mul] using done
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    have old := (ZMod.natCast_eq_natCast_iff ..).mpr root
    change (polygonal (2*u) : ZMod t) = n at old
    simpa only [cast_even_index,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero] using old
end PracticalPentagonal
namespace PracticalPentagonal
open OMA.S_oeis_a373421
theorem five_sigma (a b : ℕ) : (∑ d ∈ (5*(2^a*3^b)).divisors, d) =
    6*(∑ i ∈ Finset.range (a+1), 2^i)*(∑ i ∈ Finset.range (b+1), 3^i) := by
  have A : Nat.Coprime 5 (2^a*3^b) :=
    ((show Nat.Coprime 5 2 by decide).pow_right a).mul_right ((show Nat.Coprime 5 3 by decide).pow_right b)
  have B : Nat.Coprime (2^a) (3^b) := Nat.Coprime.pow a b (by decide)
  rw [Nat.Coprime.sum_divisors_mul A,Nat.Coprime.sum_divisors_mul B,
    Nat.sum_divisors_prime_pow Nat.prime_two,Nat.sum_divisors_prime_pow Nat.prime_three,
    show (∑ d ∈ Nat.divisors 5,d)=6 by decide]
  ring
theorem five_window (a b n : ℕ) (ha : 1 ≤ a) (base : 5 ≤ 2^a*3^b)
    (cl : (n%5=0 ∧ ((2^a*3^b)%5=2 ∨ (2^a*3^b)%5=3)) ∨
          (n%5=2 ∧ ((2^a*3^b)%5=1 ∨ (2^a*3^b)%5=4)))
    (lo : 54*(2^a*3^b)^2 ≤ n)
    (hi : n ≤ (5*(2^a*3^b))*(∑ d ∈ (5*(2^a*3^b)).divisors, d)) :
    IsRepresentable n := by
  let t := 2^a*3^b
  have ht : 0<t := by dsimp [t]; positivity
  obtain ⟨v,hv,hr⟩ := five_lift a b n cl
  change v < 3*t at hv
  change 54*t^2 ≤ n at lo
  change n ≤ (5*t)*(∑ d ∈ (5*t).divisors, d) at hi
  have sq := Nat.pow_lt_pow_left hv (by decide : 2≠0)
  have pt : polygonal (2*v) < n := by
    rw [even_index]
    have le : v*(6*v-1) ≤ v*(6*v) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    nlinarith only [le,lo,sq]
  have div : 5*t ∣ n-polygonal (2*v) := (Nat.modEq_iff_dvd' pt.le).mp hr
  obtain ⟨q,hq⟩ := div
  have E : 5*t*q + polygonal (2*v) = n := by omega
  have D := practical_smooth a b ha
  have sig : t ≤ ∑ d ∈ t.divisors,d := Finset.single_le_sum (f:=fun i : ℕ => i)
    (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ ht.ne')
  have D5 : IsPractical (5*t) := by
    rw [Nat.mul_comm]; exact practical_mul D (by decide) (by change 5≤t at base; omega)
  have qpos : 0<q := by
    cases q with
    | zero =>
      have bad : polygonal (2*v)=n := by simpa using E
      exact (pt.ne bad).elim
    | succ q => exact Nat.succ_pos _
  have qle : q ≤ (∑ d ∈ (5*t).divisors,d) := Nat.le_of_mul_le_mul_left
    (le_trans (by omega : 5*t*q≤n) hi) (by positivity)
  exact ⟨5*t*q,2*v,practical_mul D5 qpos (by omega),E⟩
end PracticalPentagonal
namespace PracticalPentagonal
open OMA.S_oeis_a373421
private theorem four_mod (h : ℕ) : 4^h%5=1 ∨ 4^h%5=4 := by
  induction h with
  | zero => decide
  | succ h ih => rw [pow_succ,Nat.mul_mod]; rcases ih with e|e <;> rw [e] <;> decide
theorem scaled_window (a b s W h n : ℕ) (ha : 1≤a) (base : 5 ≤ s) (shape : 2^a*3^b=s)
    (weight : (∑ d ∈ (5*s).divisors, d)=W)
    (cl : (n%5=0 ∧ (s%5=2 ∨ s%5=3)) ∨ (n%5=2 ∧ (s%5=1 ∨ s%5=4)))
    (low : 54*s^2*16^h≤n) (high : n≤5*s*W*16^h) : IsRepresentable n := by
  let z := 4^h
  have zpos : 0<z := by dsimp [z]; positivity
  have zmod := four_mod h
  change z%5=1 ∨ z%5=4 at zmod
  have zs : z^2=16^h := by dsimp [z]; rw [← pow_mul,Nat.mul_comm h 2,pow_mul]; rfl
  have t : 2^(a+2*h)*3^b=z*s := by
    rw [pow_add,pow_mul,←shape]; dsimp [z]; ring
  apply five_window (a+2*h) b n (by omega)
  · rw [t]; exact base.trans (Nat.le_mul_of_pos_left _ zpos)
  · rw [t, Nat.mul_mod z s]
    rcases cl with ⟨N,S|S⟩|⟨N,S|S⟩ <;> rcases zmod with Z|Z <;> simp [N,S,Z]
  · rw [t]
    rw [←zs] at low
    convert low using 1; ring
  · rw [t]
    have H := sigma_mul_lower z (5*s) zpos (by omega)
    rw [weight,show z*(5*s)=5*(z*s) by ring] at H
    calc
      n ≤ 5*s*W*16^h := high
      _ = (5*(z*s))*(z*W) := by rw [←zs]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ H
private theorem annulus (A n : ℕ) (apos : 0<A) (large : A≤n) :
    ∃ h : ℕ, A*16^h≤n ∧ n < (16*A)*16^h := by
  let h := Nat.log 16 (n/A)
  have q : 0<n/A := Nat.div_pos large apos
  have L := Nat.pow_log_le_self 16 q.ne'
  have U := Nat.lt_pow_succ_log_self (by decide : 1<16) (n/A)
  refine ⟨h,?_,?_⟩
  · simpa [h,Nat.mul_comm] using (Nat.le_div_iff_mul_le apos).mp L
  · have B := (Nat.div_lt_iff_lt_mul apos).mp U
    change n < 16^(h+1)*A at B
    rw [pow_succ] at B
    convert B using 1; ring
theorem cover_2 (n : ℕ) (large : 3265173504≤n) (remainder : n%5=2) : IsRepresentable n := by
  obtain ⟨h,lower,upper⟩ := annulus 3265173504 n (by decide) large
  by_cases u0 : n≤5349576960*16^h
  · apply scaled_window 5 5 7776 137592 h n (by decide) (by decide) (by decide)
    · rw [show 7776=2^5*3^5 by decide,five_sigma]; decide
    · exact Or.inr ⟨remainder,by decide⟩
    · change 3265173504*16^h ≤ n; omega
    · change n ≤ 5349576960*16^h; omega
  by_cases u1 : n≤7357409280*16^h
  · apply scaled_window 10 2 9216 159666 h n (by decide) (by decide) (by decide)
    · rw [show 9216=2^10*3^2 by decide,five_sigma]; decide
    · exact Or.inr ⟨remainder,by decide⟩
    · change 4586471424*16^h ≤ n; omega
    · change n ≤ 7357409280*16^h; omega
  by_cases u2 : n≤11856339360*16^h
  · apply scaled_window 4 6 11664 203298 h n (by decide) (by decide) (by decide)
    · rw [show 11664=2^4*3^6 by decide,five_sigma]; decide
    · exact Or.inr ⟨remainder,by decide⟩
    · change 7346640384*16^h ≤ n; omega
    · change n ≤ 11856339360*16^h; omega
  by_cases u3 : n≤16970342400*16^h
  · apply scaled_window 9 3 13824 245520 h n (by decide) (by decide) (by decide)
    · rw [show 13824=2^9*3^3 by decide,five_sigma]; decide
    · exact Or.inr ⟨remainder,by decide⟩
    · change 10319560704*16^h ≤ n; omega
    · change n ≤ 16970342400*16^h; omega
  by_cases u4 : n≤25824096000*16^h
  · apply scaled_window 3 7 17496 295200 h n (by decide) (by decide) (by decide)
    · rw [show 17496=2^3*3^7 by decide,five_sigma]; decide
    · exact Or.inr ⟨remainder,by decide⟩
    · change 16529940864*16^h ≤ n; omega
    · change n ≤ 25824096000*16^h; omega
  by_cases u5 : n≤38463828480*16^h
  · apply scaled_window 8 4 20736 370986 h n (by decide) (by decide) (by decide)
    · rw [show 20736=2^8*3^4 by decide,five_sigma]; decide
    · exact Or.inr ⟨remainder,by decide⟩
    · change 23219011584*16^h ≤ n; omega
    · change n ≤ 38463828480*16^h; omega
  apply scaled_window 2 8 26244 413322 h n (by decide) (by decide) (by decide)
  · rw [show 26244=2^2*3^8 by decide,five_sigma]; decide
  · exact Or.inr ⟨remainder,by decide⟩
  · change 37192366944*16^h ≤ n; omega
  · change n ≤ 54236112840*16^h; omega
theorem cover_0 (n : ℕ) (large : 13060694016≤n) (remainder : n%5=0) : IsRepresentable n := by
  obtain ⟨h,lower,upper⟩ := annulus 13060694016 n (by decide) large
  by_cases u0 : n≤21568135680*16^h
  · apply scaled_window 6 5 15552 277368 h n (by decide) (by decide) (by decide)
    · rw [show 15552=2^6*3^5 by decide,five_sigma]; decide
    · exact Or.inl ⟨remainder,by decide⟩
    · change 13060694016*16^h ≤ n; omega
    · change n ≤ 21568135680*16^h; omega
  by_cases u1 : n≤29436825600*16^h
  · apply scaled_window 11 2 18432 319410 h n (by decide) (by decide) (by decide)
    · rw [show 18432=2^11*3^2 by decide,five_sigma]; decide
    · exact Or.inl ⟨remainder,by decide⟩
    · change 18345885696*16^h ≤ n; omega
    · change n ≤ 29436825600*16^h; omega
  by_cases u2 : n≤48190282560*16^h
  · apply scaled_window 5 6 23328 413154 h n (by decide) (by decide) (by decide)
    · rw [show 23328=2^5*3^6 by decide,five_sigma]; decide
    · exact Or.inl ⟨remainder,by decide⟩
    · change 29386561536*16^h ≤ n; omega
    · change n ≤ 48190282560*16^h; omega
  by_cases u3 : n≤67914547200*16^h
  · apply scaled_window 10 3 27648 491280 h n (by decide) (by decide) (by decide)
    · rw [show 27648=2^10*3^3 by decide,five_sigma]; decide
    · exact Or.inl ⟨remainder,by decide⟩
    · change 41278242816*16^h ≤ n; omega
    · change n ≤ 67914547200*16^h; omega
  by_cases u4 : n≤106739596800*16^h
  · apply scaled_window 4 7 34992 610080 h n (by decide) (by decide) (by decide)
    · rw [show 34992=2^4*3^7 by decide,five_sigma]; decide
    · exact Or.inl ⟨remainder,by decide⟩
    · change 66119763456*16^h ≤ n; omega
    · change n ≤ 106739596800*16^h; omega
  by_cases u5 : n≤154005857280*16^h
  · apply scaled_window 9 4 41472 742698 h n (by decide) (by decide) (by decide)
    · rw [show 41472=2^9*3^4 by decide,five_sigma]; decide
    · exact Or.inl ⟨remainder,by decide⟩
    · change 92876046336*16^h ≤ n; omega
    · change n ≤ 154005857280*16^h; omega
  apply scaled_window 3 8 52488 885690 h n (by decide) (by decide) (by decide)
  · rw [show 52488=2^3*3^8 by decide,five_sigma]; decide
  · exact Or.inl ⟨remainder,by decide⟩
  · change 148769467776*16^h ≤ n; omega
  · change n ≤ 232440483600*16^h; omega
end PracticalPentagonal
namespace OMA.R_oeis_a373421_R1_H2_R1_H2_R1
open OMA.S_oeis_a373421
def H1 : Prop := ∀ n : ℕ, 98000 < n →
  ((n%5=0 ∧ n < 13060694016) ∨ (n%5=2 ∧ n < 3265173504)) → IsRepresentable n
def H2 : Prop := ∀ n : ℕ, 98000 < n → (n%5=1 ∨ n%5=3 ∨ n%5=4) → IsRepresentable n
theorem main : H1 → H2 → OMA.R_oeis_a373421_R1_H2_R1.H2 := by
  intro small other n large
  by_cases zero : n%5=0
  · by_cases bound : n < 13060694016
    · exact small n large (Or.inl ⟨zero,bound⟩)
    · exact PracticalPentagonal.cover_0 n (by omega) zero
  by_cases two : n%5=2
  · by_cases bound : n < 3265173504
    · exact small n large (Or.inr ⟨two,bound⟩)
    · exact PracticalPentagonal.cover_2 n (by omega) two
  exact other n large (by omega)
end OMA.R_oeis_a373421_R1_H2_R1_H2_R1
end
section
namespace PracticalPentagonal
open OMA.S_oeis_a373421
private def seeds : List (ℕ × ℕ) :=
  [(270, 720), (180, 546), (360, 1170), (540, 1680), (216, 600), (240, 744)]
private theorem practical_five_smooth (a b : ℕ) (ha : 1 ≤ a) (ht : 5 ≤ 2 ^ a * 3 ^ b) :
    IsPractical (5 * (2 ^ a * 3 ^ b)) := by
  have hp := practical_smooth a b ha
  have hσ : 2 ^ a * 3 ^ b ≤ ∑ d ∈ (2 ^ a * 3 ^ b).divisors, d :=
    Finset.single_le_sum (f := id) (fun d _ => Nat.zero_le d)
      (Nat.mem_divisors_self _ hp.1.ne')
  rw [Nat.mul_comm]
  exact practical_mul hp (by decide) (by omega)
set_option maxRecDepth 4096 in
private theorem seed_spec {s : ℕ × ℕ} (hs : s ∈ seeds) :
    IsPractical s.1 ∧ s.1 ∣ 2160 ∧ s.2 ≤ ∑ d ∈ s.1.divisors, d := by
  simp only [seeds, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨practical_five_smooth 1 3 (by decide) (by decide), by decide, by decide +kernel⟩
  · exact ⟨practical_five_smooth 2 2 (by decide) (by decide), by decide, by decide +kernel⟩
  · exact ⟨practical_five_smooth 3 2 (by decide) (by decide), by decide, by decide +kernel⟩
  · exact ⟨practical_five_smooth 2 3 (by decide) (by decide), by decide, by decide +kernel⟩
  · exact ⟨practical_smooth 3 3 (by decide), by decide, by decide +kernel⟩
  · exact ⟨practical_five_smooth 4 1 (by decide) (by decide), by decide, by decide +kernel⟩
private theorem practical_scaled {m : ℕ} (hm : IsPractical m) (h : ℕ) :
    IsPractical (2 ^ h * m) := by
  induction h with
  | zero => simpa using hm
  | succ h ih =>
    rw [pow_succ', mul_assoc, mul_comm 2]
    exact practical_mul ih (by decide) (by have := one_le_sigma ih.1; omega)
private theorem polygonal_even_modEq {m a b : ℕ} (h : a ≡ b [MOD m]) :
    polygonal (2 * a) ≡ polygonal (2 * b) [MOD m] := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [cast_even_index, cast_even_index, (ZMod.natCast_eq_natCast_iff ..).mpr h]
private theorem paired_lifts_mod_five : ∀ u t n : ZMod 5, t ≠ 0 → (n = 0 ∨ n = 2) →
    ∃ (i : Fin 5) (d : Fin 2),
      let v := u + (i.val : ZMod 5) * t
      let w := v + ((d.val + 1 : ℕ) : ZMod 5) * t
      v * (6 * v - 1) = n ∧ w * (6 * w - 1) = n := by decide
private theorem paired_lifts (h n : ℕ) (hn : n % 5 = 0 ∨ n % 5 = 2) :
    let z := 2 ^ h
    ∃ r < z, ∃ (x : Fin 2160) (d : Fin 2),
      polygonal (2 * (r + z * x.val)) ≡ n [MOD z * 2160] ∧
      polygonal (2 * (r + z * (x.val + (d.val + 1) * 432))) ≡ n [MOD z * 2160] := by
  intro z
  have hz : 0 < z := by dsimp [z]; positivity
  let t := z * 432
  have ht : 2 ^ (h + 4) * 3 ^ 3 = t := by simp [t, z, pow_add, mul_assoc]
  obtain ⟨u, hu, hroot⟩ := even_index_surjective (h + 4) 3 n
  rw [ht] at hu hroot
  have hcop : Nat.Coprime 5 t := ((show Nat.Coprime 5 2 by decide).pow_right h).mul_right
    (show Nat.Coprime 5 432 by decide)
  have ht5 : (t : ZMod 5) ≠ 0 := by
    intro ht0
    exact ((show Nat.Prime 5 by decide).dvd_iff_not_coprime.mp
      ((ZMod.natCast_eq_zero_iff t 5).mp ht0)) hcop
  have hn5 : (n : ZMod 5) = 0 ∨ (n : ZMod 5) = 2 := by
    rcases hn with h0 | h2
    · exact Or.inl ((ZMod.natCast_eq_natCast_iff n 0 5).mpr h0)
    · exact Or.inr ((ZMod.natCast_eq_natCast_iff n 2 5).mpr h2)
  obtain ⟨i, d, h0, h1⟩ := paired_lifts_mod_five u t n ht5 hn5
  let x := u / z + i.val * 432
  have hx : x < 2160 := by
    have hq : u / z < 432 := (Nat.div_lt_iff_lt_mul hz).mpr (by simpa [t, mul_comm] using hu)
    have hi := i.isLt
    dsimp [x]
    omega
  refine ⟨u % z, Nat.mod_lt _ hz, ⟨x, hx⟩, d, ?_⟩
  have lift (j : ℕ) (hj : let v : ZMod 5 := (u : ZMod 5) + (j : ZMod 5) * (t : ZMod 5)
      v * (6 * v - 1) = (n : ZMod 5)) : polygonal (2 * (u + j * t)) ≡ n [MOD z * 2160] := by
    rw [show z * 2160 = 5 * t by dsimp [t]; ring]
    apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
    constructor
    · apply (ZMod.natCast_eq_natCast_iff ..).mp
      simpa only [cast_even_index, Nat.cast_add, Nat.cast_mul] using hj
    · have hju : u + j * t ≡ u [MOD t] := (Nat.add_mul_modulus_modEq_iff).mpr (Nat.ModEq.refl _)
      exact (polygonal_even_modEq hju).trans hroot
  have decompose (j : ℕ) : u + j * t = u % z + z * (u / z + j * 432) := by
    have hd := Nat.div_add_mod u z
    dsimp [t]
    rw [Nat.mul_add, show j * (z * 432) = z * (j * 432) by ring]
    omega
  constructor
  · rw [← decompose i.val]
    exact lift i.val h0
  · have eq : u % z + z * (x + (d.val + 1) * 432) = u + (i.val + (d.val + 1)) * t := by
      rw [decompose]
      dsimp [x]
      ring
    rw [eq]
    apply lift
    dsimp only at h1 ⊢
    push_cast at h1 ⊢
    simpa only [add_mul, add_assoc] using h1
private theorem represent_of_window {n h r x : ℕ} {s : ℕ × ℕ} (hs : s ∈ seeds) :
    let z := 2 ^ h
    r < z → polygonal (2 * (r + z * x)) ≡ n [MOD z * 2160] →
    (6 * (x % s.1 + 1) ^ 2) * z ^ 2 ≤ n →
    n ≤ (s.1 * s.2 + polygonal (2 * (x % s.1))) * z ^ 2 → IsRepresentable n := by
  intro z hr hroot hlo hhi
  obtain ⟨hp, hd, hw⟩ := seed_spec hs
  have hz : 0 < z := by dsimp [z]; positivity
  let j := x % s.1
  let v := r + z * j
  have hv : v < z * (j + 1) := by dsimp [v]; rw [Nat.mul_succ]; omega
  have hlt : polygonal (2 * v) < n := calc
    polygonal (2 * v) = v * (6 * v - 1) := even_index v
    _ ≤ v * (6 * v) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    _ = 6 * v ^ 2 := by ring
    _ < 6 * (z * (j + 1)) ^ 2 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hv (by decide)) (by decide)
    _ = (6 * (j + 1) ^ 2) * z ^ 2 := by ring
    _ ≤ n := hlo
  have hge : polygonal (2 * j) * z ^ 2 ≤ polygonal (2 * v) := by
    rw [even_index, even_index]
    have hzj : z * j ≤ v := Nat.le_add_left _ _
    calc
      j * (6 * j - 1) * z ^ 2 = (z * j) * (z * (6 * j - 1)) := by ring
      _ ≤ (z * j) * (6 * (z * j) - 1) := by
        apply Nat.mul_le_mul_left
        rw [Nat.mul_sub_left_distrib, show z * (6 * j) = 6 * (z * j) by ring, Nat.mul_one]
        exact Nat.sub_le_sub_left (by omega) _
      _ ≤ v * (6 * v - 1) :=
        Nat.mul_le_mul hzj (Nat.sub_le_sub_right (Nat.mul_le_mul_left 6 hzj) _)
  have hred : v ≡ r + z * x [MOD z * s.1] :=
    ((Nat.mod_modEq x s.1).mul_left' z).add_left r
  have hcongr := (polygonal_even_modEq hred).trans (hroot.of_dvd (Nat.mul_dvd_mul_left z hd))
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hcongr
  have he : z * s.1 * q + polygonal (2 * v) = n := by omega
  have hqpos : 0 < q := by
    by_contra! h
    have hzero : q = 0 := by omega
    simp [hzero] at he
    omega
  have hqs : z * s.2 ≤ ∑ d ∈ (z * s.1).divisors, d :=
    (Nat.mul_le_mul_left z hw).trans (sigma_mul_lower z s.1 hz hp.1)
  have hqle : q ≤ z * s.2 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hz hp.1)
    have heq : (s.1 * s.2 + polygonal (2 * j)) * z ^ 2 =
        (z * s.1) * (z * s.2) + polygonal (2 * j) * z ^ 2 := by ring
    change n ≤ (s.1 * s.2 + polygonal (2 * j)) * z ^ 2 at hhi
    rw [heq] at hhi
    omega
  exact ⟨z * s.1 * q, 2 * v, practical_mul (practical_scaled hp h) hqpos
    ((hqle.trans hqs).trans (Nat.le_succ _)), he⟩
private def intervals : ℕ → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | lo, hi :: rest => (lo, hi) :: intervals hi rest
private def cuts : List ℕ :=
  [101000, 132000, 180000, 195000, 222000, 244000, 261000, 275000, 280000]
private def fitsWindow (x : ℕ) (I s : ℕ × ℕ) : Bool :=
  let j := x % s.1
  Nat.ble (6 * (j + 1) ^ 2) I.1 && Nat.ble I.2 (s.1 * s.2 + j * (6 * j - 1))
private def coversWindows (x d : ℕ) : Bool :=
  (intervals 70000 cuts).all fun I =>
    seeds.any fun s => fitsWindow x I s || fitsWindow (x + (d + 1) * 432) I s
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_verified (x : Fin 2160) (d : Fin 2) : coversWindows x.val d.val = true := by
  let e : Fin 12 × Fin 180 ≃ Fin 2160 := finProdFinEquiv
  suffices ∀ (q : Fin 12) (r : Fin 180) (d : Fin 2), coversWindows (e (q, r)).val d.val = true by
    obtain ⟨⟨q, r⟩, rfl⟩ := e.surjective x
    exact this q r d
  dsimp only [e]
  intro q
  fin_cases q <;> decide +kernel
private theorem interval_of_bounds (n k lo : ℕ) (ends : List ℕ) (hlo : lo * k ≤ n)
    (hhi : n < ends.foldl (fun _ u => u) lo * k) :
    ∃ I ∈ intervals lo ends, I.1 * k ≤ n ∧ n ≤ I.2 * k := by
  induction ends generalizing lo with
  | nil => simp at hhi; omega
  | cons hi ends ih =>
    by_cases h : n < hi * k
    · exact ⟨(lo, hi), List.mem_cons_self, hlo, h.le⟩
    · obtain ⟨I, hI, hl, hu⟩ := ih hi (Nat.le_of_not_gt h) hhi
      exact ⟨I, List.mem_cons_of_mem _ hI, hl, hu⟩
private theorem cover_interval (h n : ℕ) (hn : n % 5 = 0 ∨ n % 5 = 2)
    (hlo : 70000 * (2 ^ h) ^ 2 ≤ n) (hhi : n < 280000 * (2 ^ h) ^ 2) :
    IsRepresentable n := by
  obtain ⟨r, hr, x, d, hroot₀, hroot₁⟩ := paired_lifts h n hn
  obtain ⟨I, hI, hl, hu⟩ := interval_of_bounds n ((2 ^ h) ^ 2) 70000 cuts hlo hhi
  have hcheck := List.all_eq_true.mp (windows_verified x d) I hI
  obtain ⟨s, hs, hcheck⟩ := List.any_eq_true.mp hcheck
  have useLift (y : ℕ) (hroot : polygonal (2 * (r + 2 ^ h * y)) ≡ n [MOD 2 ^ h * 2160])
      (hy : fitsWindow y I s = true) : IsRepresentable n := by
    have ⟨hL, hU⟩ :
        6 * (y % s.1 + 1) ^ 2 ≤ I.1 ∧ I.2 ≤ s.1 * s.2 + polygonal (2 * (y % s.1)) := by
      simpa only [fitsWindow, Bool.and_eq_true, Nat.ble_eq, even_index] using hy
    exact represent_of_window hs hr hroot ((Nat.mul_le_mul_right _ hL).trans hl)
      (hu.trans (Nat.mul_le_mul_right _ hU))
  simp only [Bool.or_eq_true] at hcheck
  rcases hcheck with hcheck | hcheck
  · exact useLift x.val hroot₀ hcheck
  · exact useLift _ hroot₁ hcheck
end PracticalPentagonal
theorem A373421asm.r1h2r1h2r1h1 : OMA.R_oeis_a373421_R1_H2_R1_H2_R1.H1 := by
  intro n hn hr
  have hr' : n % 5 = 0 ∨ n % 5 = 2 := hr.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  let h := Nat.log 4 (n / 70000)
  have hpos : 0 < n / 70000 := Nat.div_pos (by omega) (by decide)
  have hlo : 4 ^ h ≤ n / 70000 := Nat.pow_log_le_self 4 hpos.ne'
  have hhi : n / 70000 < 4 ^ (h + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hs : (2 ^ h : ℕ) ^ 2 = 4 ^ h := by
    rw [← pow_mul, Nat.mul_comm h 2, pow_mul]
    rfl
  apply PracticalPentagonal.cover_interval h n hr'
  · rw [hs, Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 70000)).mp hlo
  · rw [hs]
    have hu := (Nat.div_lt_iff_lt_mul (by decide : 0 < 70000)).mp hhi
    rw [pow_succ] at hu
    convert hu using 1
    ring
end
section
namespace Pen
open OMA.S_oeis_a373421 PracticalPentagonal
lemma twiceP (k : ℕ) : 2 * polygonal k + k = 3*k*k := by
  unfold polygonal
  have p : 2 ∣ k * (3*k - 1) := by
    rcases Nat.even_or_odd k with h | h
    · exact dvd_mul_of_dvd_left h.two_dvd _
    · apply dvd_mul_of_dvd_right
      obtain ⟨j,hj⟩ := h
      exact ⟨3*j+1, by omega⟩
  rw [Nat.mul_div_cancel' p]
  cases k with
  | zero => rfl
  | succ k =>
    rw [Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel (by nlinarith : k+1 ≤ (k+1)*(3*(k+1)))]
    ring
lemma squareP (k : ℕ) (hk : 0 < k) : 24 * polygonal k + 1 = (6*k-1)^2 := by
  have g : 6*k-1+1 = 6*k := by omega
  nlinarith [twiceP k, congrArg (fun x : ℕ => x^2) g]
lemma int2 (k : ℕ) : 2 * (polygonal k : ℤ) + k = 3*k*k := by
  exact_mod_cast twiceP k
lemma pdiff (k l : ℕ) :
    2 * ((polygonal l : ℤ) - polygonal k) =
      ((l:ℤ)-k)*(3*((l:ℤ)+k)-1) := by
  linear_combination int2 l - int2 k
lemma shiftP {m k l : ℕ} (h : k ≡ l [MOD 2*m]) :
    polygonal k ≡ polygonal l [MOD m] := by
  apply Nat.modEq_iff_dvd.mpr
  obtain ⟨z,hz⟩ := h.dvd
  push_cast at hz
  refine ⟨z*(3*((l:ℤ)+k)-1), ?_⟩
  apply mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0)
  rw [pdiff,hz]
  ring
lemma rootMul {k l m : ℕ} (h : polygonal k ≡ polygonal l [MOD m]) :
    (2*(m:ℤ)) ∣ ((l:ℤ)-k)*(3*((l:ℤ)+k)-1) := by
  rw [← pdiff]
  exact mul_dvd_mul_left _ h.dvd
lemma sameParity {k l a b : ℕ}
    (h : polygonal k ≡ polygonal l [MOD 2^a*3^b])
    (p : k%2=l%2) : k ≡ l [MOD 2*(2^a*3^b)] := by
  let z : ℤ := 3*((l:ℤ)+k)-1
  obtain ⟨u,hu⟩ : ∃ u : ℤ, (l:ℤ)+k=2*u := ⟨((l:ℤ)+k)/2, by omega⟩
  have h2 : IsCoprime z 2 := ⟨-1,3*u, by dsimp [z]; rw [hu]; ring⟩
  have h3 : IsCoprime z 3 := ⟨-1,(l:ℤ)+k, by dsimp [z];ring⟩
  have hc : IsCoprime z (2*((2^a*3^b:ℕ):ℤ)) := by
    push_cast
    exact h2.mul_right (h2.pow_right.mul_right h3.pow_right)
  apply Nat.modEq_iff_dvd.mpr
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact hc.symm.dvd_of_dvd_mul_right (rootMul h)
lemma sameThree {k l b : ℕ} (h : polygonal k ≡ polygonal l [MOD 3^b]) :
    k ≡ l [MOD 3^b] := by
  have h3 : IsCoprime (3*((l:ℤ)+k)-1) 3 := ⟨-1,(l:ℤ)+k, by ring⟩
  have hc : IsCoprime (3*((l:ℤ)+k)-1) ((3^b:ℕ):ℤ) := by
    push_cast;exact h3.pow_right
  exact Nat.modEq_iff_dvd.mpr (hc.symm.dvd_of_dvd_mul_right
    (dvd_trans (dvd_mul_left _ 2) (rootMul h)))
lemma binarySum {k l a : ℕ} (h : polygonal k ≡ polygonal l [MOD 2^a])
    (p : k%2≠l%2) : (2*(2^a:ℤ)) ∣ 3*((l:ℤ)+k)-1 := by
  have hc : IsCoprime ((l:ℤ)-k) 2 := by
    refine ⟨1, (1-((l:ℤ)-k))/2, ?_⟩
    omega
  have cp : IsCoprime ((l:ℤ)-k) (2*((2^a:ℕ):ℤ)) := by
    push_cast;exact hc.mul_right hc.pow_right
  have z := cp.symm.dvd_of_dvd_mul_left (rootMul h)
  push_cast at z
  exact z
def rootAt (n r a b k : ℕ) : Prop :=
  k < 2 * (2^a*3^b) ∧ k%2 = r ∧ polygonal k ≡ n [MOD 2^a*3^b]
lemma roots (n r : ℕ) (hr : r≤1) :
    ∃ k : ℕ → ℕ → ℕ, ∀ a b, rootAt n r a b (k a b) := by
  suffices ∀ a b, ∃ k, rootAt n r a b k from by
    choose k h using this
    exact ⟨k,h⟩
  intro a b
  let m := 2^a*3^b
  have hm : 0 < m := by dsimp [m]; positivity
  let f : Fin m → Fin m := fun x => ⟨polygonal (2*x.val+r)%m, Nat.mod_lt _ hm⟩
  have fi : Function.Injective f := by
    intro x y he
    have pe : polygonal (2*x.val+r) ≡ polygonal (2*y.val+r) [MOD 2^a*3^b] :=
      congrArg Fin.val he
    have eq : (2*x.val+r)%(2*m) = (2*y.val+r)%(2*m) := sameParity pe (by omega)
    rw [Nat.mod_eq_of_lt (by omega : 2*x.val+r<2*m),Nat.mod_eq_of_lt (by omega : 2*y.val+r<2*m)] at eq
    exact Fin.ext (by omega)
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective fi ⟨n%m, Nat.mod_lt _ hm⟩
  exact ⟨2*x.val+r, show 2*x.val+r<2*m by omega, by omega, congrArg Fin.val hx⟩
def sig (m : ℕ) : ℕ := ∑ d ∈ m.divisors, d
lemma sigSmooth (a b : ℕ) :
    2 * sig (2^a*3^b) = (2*2^a - 1)*(3*3^b - 1) := by
  have hc : Nat.Coprime (2^a) (3^b) := Nat.Coprime.pow a b (by decide)
  unfold sig
  rw [Nat.Coprime.sum_divisors_mul hc, Nat.sum_divisors_prime_pow Nat.prime_two,Nat.sum_divisors_prime_pow Nat.prime_three, Nat.geomSum_eq (by decide : 2≤2),Nat.geomSum_eq (by decide : 2≤3),pow_succ',pow_succ', Nat.div_one]
  have h : 2 * ((3*3^b-1)/2) = 3*3^b-1 := by
    have : 3^b % 2 = 1 := by
      rw [Nat.pow_mod];norm_num
    omega
  rw [mul_left_comm,h]
def cap (a b : ℕ) : ℕ :=
  12*(2^a*3^b)*((2*2^a - 1)*(3*3^b - 1)+2)
lemma cap_eq (a b : ℕ) : cap a b = 24 * ((2^a*3^b)*(sig (2^a*3^b)+1)) := by
  unfold cap
  rw [← sigSmooth]
  ring
lemma fit {n k m : ℕ} (hm : IsPractical m) (hc : polygonal k ≡ n [MOD m])
    (hl : polygonal k < n) (hu : 24*n ≤ 24*polygonal k + 24*(m*(sig m+1))) :
    IsRepresentable n := by
  obtain ⟨u,hu'⟩ := (Nat.modEq_iff_dvd' hl.le).mp hc
  have pos : 0 < m := hm.1
  have up : u ≤ sig m+1 := Nat.le_of_mul_le_mul_left (by omega) pos
  have pu : 0 < u := by
    by_contra! h
    have : u=0 := by omega
    rw [this,mul_zero] at hu'
    omega
  exact ⟨m*u,k,practical_mul hm pu up,by omega⟩
def radius (n : ℕ) : ℕ := Nat.sqrt (24*n)+1
def excess (n k : ℕ) : ℕ := 6*k-1-radius n
lemma rad_le (n : ℕ) : 24*n+1 ≤ (radius n)^2 := by
  unfold radius
  rw [pow_two]
  exact Nat.lt_succ_sqrt _
lemma le_rad (n : ℕ) : (radius n-1)^2 ≤ 24*n := by
  unfold radius
  rw [Nat.add_sub_cancel,pow_two]
  exact Nat.sqrt_le _
lemma inside {n k x : ℕ} (hx : 6*k=x+1) (hl : x < radius n) : polygonal k < n := by
  have hp := squareP k (by omega)
  rw [hx,Nat.add_sub_cancel] at hp
  have := le_trans (Nat.pow_le_pow_left (by omega : x ≤ radius n-1) 2) (le_rad n)
  omega
lemma above {n r a b k : ℕ} (hn : 0 < n) (bad : ¬ IsRepresentable n)
    (hr : rootAt n r a b k) (ha : 1 ≤ a)
    (big : (radius n)^2 ≤ cap a b) :
    6*k = radius n + 1 + excess n k := by
  have le : radius n + 1 ≤ 6*k := by
    by_contra! h
    apply bad
    apply fit (practical_smooth a b ha) hr.2.2
    · by_cases kh : k=0
      · simpa [kh,polygonal] using hn
      · exact inside (x:=6*k-1) (by omega) (by omega)
    rw [cap_eq] at big
    have := rad_le n
    omega
  unfold excess
  omega
lemma missed {n k a b u δ : ℕ} (bad : ¬ IsRepresentable n)
    (hk : 6*k = radius n + 1 + excess n k) (ha : 1 ≤ a)
    (hc : polygonal k ≡ n [MOD 2^a*3^b])
    (crossing : excess n k + δ = 12*u*(2^a*3^b))
    (pos : 0 < δ) (cut : δ ≤ radius n)
    (bound : 2*radius n*δ ≤ cap a b + δ^2) : False := by
  let f := 2^a*3^b
  have move : 2*f*u ≤ k := by
    have e : 6*(2*f*u) = 12*u*(2^a*3^b) := by dsimp [f];ring
    omega
  let j := k-2*f*u
  have hj : k = j+2*f*u := (Nat.sub_add_cancel move).symm
  have d : 6*j+δ = radius n+1 := by
    have e : 6*k = 6*j+12*u*(2^a*3^b) := by rw [hj];dsimp [f];ring
    omega
  have lm : j ≡ k [MOD 2*f] := by
    apply (Nat.modEq_iff_dvd' (show j≤k by omega)).mpr
    exact ⟨u,by omega⟩
  apply bad
  apply fit (practical_smooth a b ha) ((shiftP lm).trans hc)
  · exact inside (x:=radius n-δ) (by omega) (by omega)
  rw [← cap_eq]
  have sq := squareP j (by omega)
  have ss : radius n = (6*j-1) + δ := by omega
  have eq : (radius n)^2 + δ^2 = (6*j-1)^2 + 2*radius n*δ := by
    rw [ss];ring
  have := rad_le n
  omega
end Pen
namespace Pen
open OMA.S_oeis_a373421 PracticalPentagonal
structure Level where
  a : ℕ
  b : ℕ
def sz (v : Level) : ℕ := Nat.mul (Nat.pow 2 v.a) (Nat.pow 3 v.b)
def heat (v : Level) : ℕ := Nat.mul (Nat.mul 12 (sz v))
  (Nat.mul (Nat.sub (Nat.mul 2 (Nat.pow 2 v.a)) 1) (Nat.sub (Nat.mul 3 (Nat.pow 3 v.b)) 1))
lemma szPos (v : Level) : 0 < sz v := by
  change 0 < 2^v.a*3^v.b
  positivity
lemma heat_eq (v : Level) : heat v = 24 * (sz v * sig (sz v)) := by
  change 12 * sz v * ((2*2^v.a-1)*(3*3^v.b-1)) = _
  rw [← sigSmooth]
  change 12 * sz v * (2 * sig (sz v)) = _
  ring
lemma scaled (v r : Level) :
    2^(v.a+r.a)*3^(v.b+r.b) = sz v * sz r := by
  change _ = (2^v.a*3^v.b)*(2^r.a*3^r.b)
  rw [pow_add,pow_add]; ring
lemma heat_le (v r : Level) : heat v * sz r ^ 2 ≤ cap (v.a+r.a) (v.b+r.b) := by
  rw [heat_eq, cap_eq, scaled]
  have z : sz r * sig (sz v) ≤ sig (sz v*sz r) := by
    rw [mul_comm (sz v)]
    exact sigma_mul_lower _ _ (szPos r) (szPos v)
  calc
    _ = 24 * (sz v * sz r * (sz r * sig (sz v))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (z.trans (Nat.le_succ _)))
structure Band where
  l : ℕ
  h : ℕ
  g : ℕ
  d : ℕ
structure Region (n : ℕ) (c : Band) (r : Level) : Prop where
  pos : 0 < n
  bad : ¬ IsRepresentable n
  g : 0 < c.g
  d : 0 < c.d
  lo : c.l * sz r ≤ radius n
  hi : radius n ≤ c.h * sz r
def coord (c : Band) (r : Level) (e : ℕ) : ℕ := e*c.g/(c.d*sz r)
def OK (c : Band) (v : Level) : Bool :=
  Nat.ble 1 v.a && Nat.ble (Nat.mul c.h c.h) (heat v)
def At (n p : ℕ) (r v : Level) (k : ℕ) : Prop :=
  rootAt n p (v.a+r.a) (v.b+r.b) k
variable {n p k : ℕ} {c : Band} {r v : Level}
lemma bound (R : Region n c r) (o : OK c v) (K : At n p r v k) :
    6*k = radius n+1+excess n k ∧ 6*k < 12*sz v*sz r := by
  simp only [OK,Bool.and_eq_true,Nat.ble_eq] at o
  have big : (radius n)^2 ≤ cap (v.a+r.a) (v.b+r.b) := by
    refine le_trans (Nat.pow_le_pow_left R.hi 2) (le_trans ?_ (heat_le v r))
    rw [mul_pow,pow_two c.h]
    exact Nat.mul_le_mul_right _ o.2
  have lt := K.1
  rw [scaled] at lt
  rw [Nat.mul_assoc 12]
  exact ⟨above R.pos R.bad K (by omega) big,by omega⟩
def dn (c : Band) (z : ℕ) : ℕ := Nat.div (Nat.mul z c.g) c.d
def up (c : Band) (z : ℕ) : ℕ := Nat.div (Nat.sub (Nat.add (Nat.mul z c.g) c.d) 1) c.d
lemma ls_dn (R : Region n c r) (e x : ℕ) (h : coord c r e < dn c x) :
    e < x*sz r := by
  have hp := szPos r
  have hd := R.d
  have hm := Nat.div_lt_iff_lt_mul (Nat.mul_pos hd hp) |>.mp h
  have lt : dn c x*c.d ≤ x*c.g := by
    rw [mul_comm]
    exact Nat.mul_div_le _ _
  apply Nat.lt_of_mul_lt_mul_right (a:=c.g)
  calc
    e*c.g < dn c x*(c.d*sz r) := hm
    _ ≤ x*c.g*sz r := by rw [← mul_assoc];exact Nat.mul_le_mul_right _ lt
    _ = x*sz r*c.g := by ring
lemma up_le (R : Region n c r) (e x : ℕ) (h : up c x ≤ coord c r e) :
    x*sz r ≤ e := by
  have hp := szPos r
  have hd := R.d
  have hm := Nat.le_div_iff_mul_le (Nat.mul_pos hd hp) |>.mp h
  have lt : x*c.g ≤ up c x*c.d := by
    have H := Nat.lt_div_mul_add (a:=x*c.g+c.d-1) hd
    change x*c.g ≤ (x*c.g+c.d-1)/c.d*c.d
    omega
  apply Nat.le_of_mul_le_mul_right _ R.g
  calc
    x*sz r*c.g = x*c.g*sz r := by ring
    _ ≤ up c x*c.d*sz r := Nat.mul_le_mul_right _ lt
    _ ≤ e*c.g := by rw [mul_assoc];exact hm
def ones (z : ℕ) : ℕ := Nat.sub (Nat.shiftLeft 1 z) 1
def top (c : Band) (v : Level) : ℕ := ones (up c (Nat.sub (Nat.mul 12 (sz v)) c.l))
def hit (b i : ℕ) : Prop := Nat.testBit b i = true
lemma hit_ones {x y : ℕ} (h : y < x) : hit (ones x) y := by
  change ((1 <<< x)-1 : ℕ).testBit y = true
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true h
lemma inTop (R : Region n c r) (o : OK c v) (K : At n p r v k) :
    hit (top c v) (coord c r (excess n k)) := by
  apply hit_ones
  by_contra! h
  have e := up_le R _ _ h
  change (12*sz v-c.l)*sz r ≤ excess n k at e
  rw [Nat.sub_mul] at e
  have := R.lo
  obtain ⟨h₁,h₂⟩ := bound R o K
  omega
def stepD (c : Band) (f : Level) (u : ℕ) :=
  Nat.min c.l (Nat.div (heat f) (Nat.sub (Nat.mul 2 c.h) u))
def gap (c : Band) (f : Level) :=
  let d := stepD c f (stepD c f (stepD c f (stepD c f 0)))
  if Nat.ble d c.l && Nat.ble (Nat.mul (Nat.mul 2 c.h) d) (Nat.add (heat f) (Nat.mul d d)) then d else 0
lemma gap_ok (c : Band) (f : Level) :
    gap c f ≤ c.l ∧ 2*c.h*gap c f ≤ heat f + gap c f ^ 2 := by
  simp only [gap]
  split
  · rename_i h
    simp only [Bool.and_eq_true,Nat.ble_eq] at h
    rw [pow_two];exact h
  · simp
lemma less_quad {x y w : ℕ} (h : x≤y) (g : y≤w) :
    2*w*x+y^2 ≤ 2*w*y+x^2 := by
  zify at *
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g),sq_nonneg (y-x)]
lemma gap_bound (R : Region n c r) (f : Level) {δ : ℕ} (h : δ ≤ gap c f * sz r) :
    δ ≤ radius n ∧ 2*radius n*δ ≤ cap (f.a+r.a) (f.b+r.b) + δ^2 := by
  obtain ⟨hl, hh⟩ := gap_ok c f
  have g : gap c f * sz r ≤ radius n :=
    le_trans (Nat.mul_le_mul_right _ hl) R.lo
  refine ⟨h.trans g, ?_⟩
  have z : 2*radius n*(gap c f *sz r) ≤ cap (f.a+r.a) (f.b+r.b) + (gap c f *sz r)^2 := by
    calc
      _ ≤ 2*(c.h*sz r)*(gap c f*sz r) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ R.hi)
      _ = 2*c.h*gap c f * sz r^2 := by ring
      _ ≤ (heat f + gap c f ^2) * sz r^2 := Nat.mul_le_mul_right _ hh
      _ ≤ _ := by rw [add_mul,← mul_pow];exact Nat.add_le_add_right (heat_le f r) _
  have := less_quad h g
  omega
def drop (v : Level) (i : ℕ) : Level := ⟨Nat.sub v.a i,v.b⟩
lemma avoid (R : Region n c r) (o : OK c v) (K : At n p r v k)
    {i : ℕ} (hi : i < v.a) (u : ℕ) :
    let f := drop v i
    let x := 12*u*sz f
    let j := coord c r (excess n k)
    j < up c (x-gap c f) ∨ dn c x ≤ j := by
  intro f x j
  by_contra! h
  have h₁ := up_le R _ _ h.1
  have h₂ := ls_dn R _ _ h.2
  rw [Nat.sub_mul] at h₁
  let δ := x*sz r-excess n k
  have δl : 0 < δ := by dsimp [δ];omega
  have δu : δ ≤ gap c f *sz r := by dsimp [δ];omega
  obtain ⟨cut,b⟩ := gap_bound R f δu
  have fa : f.a = v.a - i := rfl
  have fb : f.b = v.b := rfl
  have dvd : 2^(f.a+r.a)*3^(f.b+r.b) ∣ 2^(v.a+r.a)*3^(v.b+r.b) := by
    rw [fb]
    exact Nat.mul_dvd_mul_right (pow_dvd_pow _ (by omega)) _
  have eq : excess n k + δ = 12*u*(2^(f.a+r.a)*3^(f.b+r.b)) := by
    rw [scaled,← Nat.mul_assoc]
    change excess n k + (x*sz r-excess n k) = x*sz r
    omega
  exact missed R.bad (bound R o K).1 (by omega) (K.2.2.of_dvd dvd) eq δl cut b
def trim (x l h : ℕ) : ℕ :=
  Nat.lor (Nat.land x (ones l)) (Nat.shiftLeft (Nat.shiftRight x h) h)
lemma trim_keeps {x l h t : ℕ} (ht : hit x t) (hs : t < l ∨ h ≤ t) :
    hit (trim x l h) t := by
  change Nat.testBit ((x &&& ones l) ||| ((x >>> h) <<< h)) t = true
  rw [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  unfold hit at ht
  rcases hs with hl | hh
  · have := hit_ones hl
    unfold hit at this
    simp [this,ht]
  · have e : h + (t-h) = t := by omega
    simp [e,ht,hh]
def slit (c : Band) (f : Level) (u x : ℕ) : ℕ :=
  let z := Nat.mul (Nat.mul 12 u) (sz f)
  trim x (up c (Nat.sub z (gap c f))) (dn c z)
def teeth (c : Band) (f : Level) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | j+1 => slit c f (Nat.add (Nat.mul 2 j) 1) (teeth c f x j)
def comb (c : Band) (v : Level) : ℕ → ℕ
  | 0 => top c v
  | j+1 =>
      if Nat.ble (j+2) v.a then teeth c (drop v (j+1)) (comb c v j) (Nat.shiftLeft 1 j)
      else comb c v j
def screen (c : Band) (v : Level) : ℕ := comb c v 5
lemma inScreen (R : Region n c r) (o : OK c v) (K : At n p r v k) :
    hit (screen c v) (coord c r (excess n k)) := by
  suffices ∀ j, hit (comb c v j) (coord c r (excess n k)) from this 5
  intro j
  induction j with
  | zero => exact inTop R o K
  | succ j ih =>
    rw [comb]
    split
    · rename_i h
      have g : j+1 < v.a := Nat.ble_eq.mp h
      generalize Nat.shiftLeft 1 j = b
      induction b with
      | zero => exact ih
      | succ b hb =>
        rw [teeth]
        exact trim_keeps hb (avoid R o K g _)
    · exact ih
end Pen
namespace Pen
open OMA.S_oeis_a373421 PracticalPentagonal
variable {n p k l : ℕ} {c : Band} {r v w : Level}
def meet (v w : Level) : Level := ⟨Nat.min v.a w.a, Nat.min v.b w.b⟩
def stride (v w : Level) : ℕ := Nat.mul 12 (sz (meet v w))
def link (c : Band) (v w : Level) : Bool :=
  let z := Nat.add c.l (Nat.mul 3 (stride v w))
  Nat.ble (Nat.mul 12 (sz v)) z && Nat.ble (Nat.mul 12 (sz w)) z
lemma swapS (v w : Level) : stride v w = stride w v := by
  have t : meet v w = meet w v := by
    change Level.mk (min v.a w.a) (min v.b w.b) = Level.mk (min w.a v.a) (min w.b v.b)
    rw [min_comm v.a,min_comm v.b]
  unfold stride;rw [t]
lemma swapL (c : Band) (v w : Level) (h : link c v w) : link c w v := by
  simp only [link,Bool.and_eq_true] at h ⊢
  rw [swapS w v]
  exact ⟨h.2,h.1⟩
lemma common (A : At n p r v k) (B : At n p r w l) :
    6*k ≡ 6*l [MOD stride v w*sz r] := by
  let f := meet v w
  have f1 : f.a ≤ v.a := min_le_left _ _
  have f2 : f.b ≤ v.b := min_le_left _ _
  have g1 : f.a ≤ w.a := min_le_right _ _
  have g2 : f.b ≤ w.b := min_le_right _ _
  have ua : 2^(f.a+r.a)*3^(f.b+r.b) ∣ 2^(v.a+r.a)*3^(v.b+r.b) :=
    Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
  have ub : 2^(f.a+r.a)*3^(f.b+r.b) ∣ 2^(w.a+r.a)*3^(w.b+r.b) :=
    Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
  have h := sameParity ((A.2.2.of_dvd ua).trans (B.2.2.of_dvd ub).symm)
    (A.2.1.trans B.2.1.symm)
  change 6*k ≡ 6*l [MOD 12*sz f*sz r]
  rw [show 12*sz f*sz r=6*(2*(2^(f.a+r.a)*3^(f.b+r.b))) by rw [scaled];ring]
  exact h.mul_left' 6
lemma smallJump {x y d : ℕ} (h : x ≡ y [MOD d]) (hx : x < 3*d) (hy : y < 3*d) :
    ∃ j ≤ 4, x+j*d = y+2*d := by
  have le : x ≤ y+2*d := by
    by_contra! e
    obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' (show y ≤ x by omega)).mp h.symm
    have low : 3 ≤ u := by
      by_contra! e'
      have := Nat.mul_le_mul_left d (show u≤2 by omega)
      omega
    have := Nat.mul_le_mul_left d low
    omega
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' le).mp (h.trans (by
      apply (Nat.modEq_iff_dvd' (by omega)).mpr
      exact ⟨2,by omega⟩))
  exact ⟨q,by
    by_contra! h5
    have := Nat.mul_le_mul_left d (show 5≤q by omega)
    omega, by rw [mul_comm q d]; omega⟩
lemma step (R : Region n c r)
    (a : OK c v) (b : OK c w) (g : link c v w)
    (A : At n p r v k) (B : At n p r w l) :
    ∃ j ≤ 4, excess n k + j * (stride v w * sz r) =
      excess n l + 2 * (stride v w * sz r) := by
  obtain ⟨ak,lk⟩ := bound R a A
  obtain ⟨bl,ll⟩ := bound R b B
  have h := common A B
  rw [ak,bl] at h
  have eq := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) h
  simp only [link,Bool.and_eq_true,Nat.ble_eq] at g
  change 12*sz v ≤ c.l+3*stride v w ∧ 12*sz w ≤ c.l+3*stride v w at g
  have x := Nat.mul_le_mul_right (sz r) g.1
  have y := Nat.mul_le_mul_right (sz r) g.2
  rw [add_mul,mul_assoc 3] at x y
  have := R.lo
  exact smallJump eq (by omega) (by omega)
def rise (x t : ℕ) := Nat.shiftLeft (Nat.lor x (Nat.shiftLeft x 1)) t
def sink (x t : ℕ) := Nat.shiftRight (Nat.lor x (Nat.shiftRight x 1)) t
def hop (c : Band) (d x : ℕ) : ℕ → ℕ
  | 0 => sink x (dn c (Nat.mul 2 d))
  | 1 => sink x (dn c d)
  | 2 => x
  | 3 => rise x (dn c d)
  | _ => rise x (dn c (Nat.mul 2 d))
def cover (c : Band) (d x : ℕ) :=
  Nat.lor (Nat.lor (hop c d x 0) (hop c d x 1))
    (Nat.lor x (Nat.lor (hop c d x 3) (hop c d x 4)))
lemma hit_left {x i j : ℕ} (h : hit x i) (hij : i=j) : hit x j := hij ▸ h
lemma hit_or {x y i : ℕ} : hit (Nat.lor x y) i ↔ hit x i ∨ hit y i := by
  unfold hit
  change (x ||| y).testBit i = true ↔ _
  rw [Nat.testBit_lor,Bool.or_eq_true]
lemma hit_and {x y i : ℕ} : hit (Nat.land x y) i ↔ hit x i ∧ hit y i := by
  unfold hit
  change (x &&& y).testBit i = true ↔ _
  rw [Nat.testBit_land,Bool.and_eq_true]
lemma grow {x i j t : ℕ} (h : hit x i) (g : j=i+t ∨ j=i+t+1) : hit (rise x t) j := by
  change ((x ||| (x <<< 1)) <<< t).testBit j = true
  rw [Nat.testBit_shiftLeft,Nat.testBit_or,Nat.testBit_shiftLeft]
  unfold hit at h
  rcases g with g|g
  · have a : j-t=i := by omega
    simp [a,h,show j ≥ t by omega]
  · have a : j-t-1=i := by omega
    simp [a,h,show j ≥ t by omega,show j-t≥1 by omega]
lemma shrink {x i j t : ℕ} (h : hit x i) (g : i=j+t ∨ i=j+t+1) : hit (sink x t) j := by
  change ((x ||| (x >>> 1)) >>> t).testBit j = true
  rw [Nat.testBit_shiftRight,Nat.testBit_or,Nat.testBit_shiftRight]
  unfold hit at h
  rcases g with g|g
  · simp [show t+j=i by omega,h]
  · simp [show 1+(t+j)=i by omega,h]
lemma cell (R : Region n c r) {x y d : ℕ} (h : y=x+d*sz r) :
    coord c r y=coord c r x+dn c d ∨ coord c r y=coord c r x+dn c d+1 := by
  unfold coord
  change y*c.g / (c.d*sz r) = _ + d*c.g / c.d ∨ _ = _ + d*c.g / c.d + 1
  rw [h,add_mul,mul_right_comm d (sz r) c.g, Nat.add_div (Nat.mul_pos R.d (szPos r)),Nat.mul_div_mul_right _ _ (szPos r)]
  split <;> omega
lemma hop_keeps (R : Region n c r) {x z y j d : ℕ} (hj : j ≤ 4)
    (ht : x+j*(d*sz r) = y+2*(d*sz r))
    (h : hit z (coord c r x)) : hit (hop c d z j) (coord c r y) := by
  interval_cases j
  · exact shrink h (cell R (d:=2*d) (by rw [mul_assoc];omega))
  · exact shrink h (cell R (by omega))
  · exact hit_left h (by rw [show x=y by omega])
  · exact grow h (cell R (by omega))
  · exact grow h (cell R (d:=2*d) (by rw [mul_assoc];omega))
lemma cover_step (R : Region n c r)
    (a : OK c v) (b : OK c w) (g : link c v w)
    (A : At n p r v k) (B : At n p r w l) {z : ℕ}
    (h : hit z (coord c r (excess n k))) :
    hit (cover c (stride v w) z) (coord c r (excess n l)) := by
  obtain ⟨j,hj,e⟩ := step R a b g A B
  have t := hop_keeps R hj e h
  simp only [cover,hit_or]
  interval_cases j
  · exact Or.inl (Or.inl t)
  · exact Or.inl (Or.inr t)
  · exact Or.inr (Or.inl t)
  · exact Or.inr (Or.inr (Or.inl t))
  · exact Or.inr (Or.inr (Or.inr t))
def pathOK (c : Band) : Level → List Level → Bool
  | v, [] => OK c v
  | v, w::u => OK c v && link c v w && pathOK c w u
def back (c : Band) : Level → List Level → ℕ
  | v, [] => screen c v
  | v, w::u => Nat.land (screen c v) (cover c (stride v w) (back c w u))
lemma pathOK.start {u : List Level} (g : pathOK c v u) : OK c v := by
  cases u with
  | nil => exact g
  | cons w u =>
    simp only [pathOK,Bool.and_eq_true] at g
    exact g.1.1
lemma inBack (R : Region n c r) {u : List Level} (o : pathOK c v u)
    (K : At n p r v k) :
    hit (back c v u) (coord c r (excess n k)) := by
  induction u generalizing v k with
  | nil => exact inScreen R o K
  | cons w u ih =>
    rw [back]
    simp only [pathOK,Bool.and_eq_true] at o
    have hp : p≤1 := by have := K.2.1;omega
    obtain ⟨f,hf⟩ := roots n p hp
    have A : At n p r w (f (w.a+r.a) (w.b+r.b)) := hf _ _
    apply hit_and.mpr
    refine ⟨inScreen R o.1.1 K, ?_⟩
    rw [swapS]
    exact cover_step R (pathOK.start o.2) o.1.1 (swapL _ _ _ o.1.2) A K (ih o.2 A)
def narrow (c : Band) (v : Level) (l h : List Level) (z : ℕ) : Bool :=
  pathOK c v l && pathOK c v h &&
  Nat.ble (Nat.land (back c v l) (back c v h)) (ones (dn c z))
lemma below {i m z : ℕ} (ht : hit m i) (h : m≤ones z) : i<z := by
  have hm : m < 2^z := by
    change m ≤ (1 <<< z)-1 at h
    rw [Nat.shiftLeft_eq,one_mul] at h
    have : 0 < 2^z := by positivity
    omega
  by_contra! hh
  have lw := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  have nh : m.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm lw)
  unfold hit at ht
  simp [nh] at ht
lemma narrow_lemma (R : Region n c r) (K : At n p r v k)
    {l h : List Level} {z : ℕ} (g : narrow c v l h z) :
    excess n k < z*sz r := by
  simp only [narrow,Bool.and_eq_true,Nat.ble_eq] at g
  exact ls_dn R _ _ (below (hit_and.mpr ⟨inBack R g.1.1 K,inBack R g.1.2 K⟩) g.2)
end Pen
namespace Pen
def pivot : Level := ⟨64,54⟩
def cenBand (i : ℕ) : Band :=
  ⟨(8+i)*(sz pivot/2), (9+i)*(sz pivot/2), 12288, 6*sz pivot⟩
def cenL0 : List Level := [⟨65,53⟩,⟨67,52⟩,⟨68,51⟩,⟨70,50⟩,⟨72,49⟩,⟨73,48⟩,⟨75,47⟩,⟨76,46⟩,⟨78,45⟩,⟨79,44⟩,⟨81,43⟩,⟨83,42⟩,⟨84,41⟩,⟨86,40⟩,⟨87,39⟩,⟨89,38⟩,⟨91,37⟩,⟨92,36⟩,⟨94,35⟩,⟨95,34⟩,⟨97,33⟩,⟨98,32⟩,⟨100,31⟩,⟨102,30⟩,⟨103,29⟩,⟨105,28⟩,⟨106,27⟩,⟨108,26⟩,⟨110,25⟩,⟨111,24⟩,⟨113,23⟩,⟨114,22⟩,⟨116,21⟩,⟨117,20⟩,⟨119,19⟩,⟨121,18⟩,⟨122,17⟩,⟨124,16⟩,⟨125,15⟩,⟨127,14⟩,⟨129,13⟩,⟨130,12⟩,⟨132,11⟩,⟨133,10⟩,⟨135,9⟩,⟨136,8⟩,⟨138,7⟩,⟨140,6⟩,⟨141,5⟩,⟨143,4⟩,⟨144,3⟩,⟨146,2⟩,⟨148,1⟩]
def cenR0 : List Level := [⟨62,55⟩,⟨60,56⟩,⟨59,57⟩,⟨57,58⟩,⟨56,59⟩,⟨54,60⟩,⟨52,61⟩,⟨51,62⟩,⟨49,63⟩,⟨48,64⟩,⟨46,65⟩,⟨45,66⟩,⟨43,67⟩,⟨41,68⟩,⟨40,69⟩,⟨38,70⟩,⟨37,71⟩,⟨35,72⟩,⟨33,73⟩,⟨32,74⟩,⟨30,75⟩,⟨29,76⟩,⟨27,77⟩,⟨26,78⟩,⟨24,79⟩,⟨22,80⟩,⟨21,81⟩,⟨19,82⟩,⟨18,83⟩,⟨16,84⟩,⟨14,85⟩,⟨13,86⟩,⟨11,87⟩,⟨10,88⟩,⟨8,89⟩,⟨7,90⟩,⟨5,91⟩,⟨3,92⟩]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 10000 in
theorem cen0 : narrow (cenBand 0) pivot cenL0 cenR0 (sz pivot) = true := by decide +kernel
def cenL1 : List Level := [⟨65,53⟩,⟨67,52⟩,⟨68,51⟩,⟨70,50⟩,⟨72,49⟩,⟨73,48⟩,⟨75,47⟩,⟨76,46⟩,⟨78,45⟩,⟨80,44⟩,⟨81,43⟩,⟨83,42⟩,⟨84,41⟩,⟨86,40⟩,⟨88,39⟩,⟨89,38⟩,⟨91,37⟩,⟨92,36⟩,⟨94,35⟩,⟨95,34⟩,⟨97,33⟩,⟨99,32⟩,⟨100,31⟩,⟨102,30⟩,⟨103,29⟩,⟨105,28⟩,⟨107,27⟩,⟨108,26⟩,⟨110,25⟩,⟨111,24⟩,⟨113,23⟩,⟨114,22⟩,⟨116,21⟩,⟨118,20⟩,⟨119,19⟩,⟨121,18⟩,⟨122,17⟩,⟨124,16⟩,⟨126,15⟩,⟨127,14⟩,⟨129,13⟩,⟨130,12⟩,⟨132,11⟩,⟨133,10⟩,⟨135,9⟩,⟨137,8⟩,⟨138,7⟩,⟨140,6⟩,⟨141,5⟩,⟨143,4⟩,⟨145,3⟩,⟨146,2⟩,⟨148,1⟩]
def cenR1 : List Level := [⟨62,55⟩,⟨61,56⟩,⟨59,57⟩,⟨57,58⟩,⟨56,59⟩,⟨54,60⟩,⟨53,61⟩,⟨51,62⟩,⟨49,63⟩,⟨48,64⟩,⟨46,65⟩,⟨45,66⟩,⟨43,67⟩,⟨42,68⟩,⟨40,69⟩,⟨38,70⟩,⟨37,71⟩,⟨35,72⟩,⟨34,73⟩,⟨32,74⟩,⟨30,75⟩,⟨29,76⟩,⟨27,77⟩,⟨26,78⟩,⟨24,79⟩,⟨23,80⟩,⟨21,81⟩,⟨19,82⟩,⟨18,83⟩,⟨16,84⟩,⟨15,85⟩,⟨13,86⟩,⟨11,87⟩,⟨10,88⟩,⟨8,89⟩,⟨7,90⟩,⟨5,91⟩,⟨4,92⟩]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 10000 in
theorem cen1 : narrow (cenBand 1) pivot cenL1 cenR1 (sz pivot) = true := by decide +kernel
def cenL2 : List Level := [⟨65,53⟩,⟨67,52⟩,⟨69,51⟩,⟨70,50⟩,⟨72,49⟩,⟨73,48⟩,⟨75,47⟩,⟨77,46⟩,⟨78,45⟩,⟨80,44⟩,⟨81,43⟩,⟨83,42⟩,⟨84,41⟩,⟨86,40⟩,⟨88,39⟩,⟨89,38⟩,⟨91,37⟩,⟨92,36⟩,⟨94,35⟩,⟨96,34⟩,⟨97,33⟩,⟨99,32⟩,⟨100,31⟩,⟨102,30⟩,⟨103,29⟩,⟨105,28⟩,⟨107,27⟩,⟨108,26⟩,⟨110,25⟩,⟨111,24⟩,⟨113,23⟩,⟨115,22⟩,⟨116,21⟩,⟨118,20⟩,⟨119,19⟩,⟨121,18⟩,⟨123,17⟩,⟨124,16⟩,⟨126,15⟩,⟨127,14⟩,⟨129,13⟩,⟨130,12⟩,⟨132,11⟩,⟨134,10⟩,⟨135,9⟩,⟨137,8⟩,⟨138,7⟩,⟨140,6⟩,⟨142,5⟩,⟨143,4⟩,⟨145,3⟩,⟨146,2⟩,⟨148,1⟩]
def cenR2 : List Level := [⟨62,55⟩,⟨61,56⟩,⟨59,57⟩,⟨58,58⟩,⟨56,59⟩,⟨54,60⟩,⟨53,61⟩,⟨51,62⟩,⟨50,63⟩,⟨48,64⟩,⟨46,65⟩,⟨45,66⟩,⟨43,67⟩,⟨42,68⟩,⟨40,69⟩,⟨39,70⟩,⟨37,71⟩,⟨35,72⟩,⟨34,73⟩,⟨32,74⟩,⟨31,75⟩,⟨29,76⟩,⟨27,77⟩,⟨26,78⟩,⟨24,79⟩,⟨23,80⟩,⟨21,81⟩,⟨19,82⟩,⟨18,83⟩,⟨16,84⟩,⟨15,85⟩,⟨13,86⟩,⟨12,87⟩,⟨10,88⟩,⟨8,89⟩,⟨7,90⟩,⟨5,91⟩,⟨4,92⟩]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 10000 in
theorem cen2 : narrow (cenBand 2) pivot cenL2 cenR2 (sz pivot) = true := by decide +kernel
def cenL3 : List Level := [⟨66,53⟩,⟨67,52⟩,⟨69,51⟩,⟨70,50⟩,⟨72,49⟩,⟨74,48⟩,⟨75,47⟩,⟨77,46⟩,⟨78,45⟩,⟨80,44⟩,⟨81,43⟩,⟨83,42⟩,⟨85,41⟩,⟨86,40⟩,⟨88,39⟩,⟨89,38⟩,⟨91,37⟩,⟨93,36⟩,⟨94,35⟩,⟨96,34⟩,⟨97,33⟩,⟨99,32⟩,⟨100,31⟩,⟨102,30⟩,⟨104,29⟩,⟨105,28⟩,⟨107,27⟩,⟨108,26⟩,⟨110,25⟩,⟨112,24⟩,⟨113,23⟩,⟨115,22⟩,⟨116,21⟩,⟨118,20⟩,⟨119,19⟩,⟨121,18⟩,⟨123,17⟩,⟨124,16⟩,⟨126,15⟩,⟨127,14⟩,⟨129,13⟩,⟨131,12⟩,⟨132,11⟩,⟨134,10⟩,⟨135,9⟩,⟨137,8⟩,⟨138,7⟩,⟨140,6⟩,⟨142,5⟩,⟨143,4⟩,⟨145,3⟩,⟨146,2⟩,⟨148,1⟩]
def cenR3 : List Level := [⟨62,55⟩,⟨61,56⟩,⟨59,57⟩,⟨58,58⟩,⟨56,59⟩,⟨54,60⟩,⟨53,61⟩,⟨51,62⟩,⟨50,63⟩,⟨48,64⟩,⟨47,65⟩,⟨45,66⟩,⟨43,67⟩,⟨42,68⟩,⟨40,69⟩,⟨39,70⟩,⟨37,71⟩,⟨35,72⟩,⟨34,73⟩,⟨32,74⟩,⟨31,75⟩,⟨29,76⟩,⟨28,77⟩,⟨26,78⟩,⟨24,79⟩,⟨23,80⟩,⟨21,81⟩,⟨20,82⟩,⟨18,83⟩,⟨16,84⟩,⟨15,85⟩,⟨13,86⟩,⟨12,87⟩,⟨10,88⟩,⟨9,89⟩,⟨7,90⟩,⟨5,91⟩,⟨4,92⟩]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 10000 in
theorem cen3 : narrow (cenBand 3) pivot cenL3 cenR3 (sz pivot) = true := by decide +kernel
def cenL4 : List Level := [⟨66,53⟩,⟨67,52⟩,⟨69,51⟩,⟨70,50⟩,⟨72,49⟩,⟨74,48⟩,⟨75,47⟩,⟨77,46⟩,⟨78,45⟩,⟨80,44⟩,⟨82,43⟩,⟨83,42⟩,⟨85,41⟩,⟨86,40⟩,⟨88,39⟩,⟨89,38⟩,⟨91,37⟩,⟨93,36⟩,⟨94,35⟩,⟨96,34⟩,⟨97,33⟩,⟨99,32⟩,⟨101,31⟩,⟨102,30⟩,⟨104,29⟩,⟨105,28⟩,⟨107,27⟩,⟨108,26⟩,⟨110,25⟩,⟨112,24⟩,⟨113,23⟩,⟨115,22⟩,⟨116,21⟩,⟨118,20⟩,⟨120,19⟩,⟨121,18⟩,⟨123,17⟩,⟨124,16⟩,⟨126,15⟩,⟨128,14⟩,⟨129,13⟩,⟨131,12⟩,⟨132,11⟩,⟨134,10⟩,⟨135,9⟩,⟨137,8⟩,⟨139,7⟩,⟨140,6⟩,⟨142,5⟩,⟨143,4⟩,⟨145,3⟩,⟨147,2⟩,⟨148,1⟩]
def cenR4 : List Level := [⟨63,55⟩,⟨61,56⟩,⟨59,57⟩,⟨58,58⟩,⟨56,59⟩,⟨55,60⟩,⟨53,61⟩,⟨51,62⟩,⟨50,63⟩,⟨48,64⟩,⟨47,65⟩,⟨45,66⟩,⟨44,67⟩,⟨42,68⟩,⟨40,69⟩,⟨39,70⟩,⟨37,71⟩,⟨36,72⟩,⟨34,73⟩,⟨32,74⟩,⟨31,75⟩,⟨29,76⟩,⟨28,77⟩,⟨26,78⟩,⟨24,79⟩,⟨23,80⟩,⟨21,81⟩,⟨20,82⟩,⟨18,83⟩,⟨17,84⟩,⟨15,85⟩,⟨13,86⟩,⟨12,87⟩,⟨10,88⟩,⟨9,89⟩,⟨7,90⟩,⟨5,91⟩,⟨4,92⟩]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 10000 in
theorem cen4 : narrow (cenBand 4) pivot cenL4 cenR4 (sz pivot) = true := by decide +kernel
def cenL5 : List Level := [⟨66,53⟩,⟨67,52⟩,⟨69,51⟩,⟨71,50⟩,⟨72,49⟩,⟨74,48⟩,⟨75,47⟩,⟨77,46⟩,⟨78,45⟩,⟨80,44⟩,⟨82,43⟩,⟨83,42⟩,⟨85,41⟩,⟨86,40⟩,⟨88,39⟩,⟨90,38⟩,⟨91,37⟩,⟨93,36⟩,⟨94,35⟩,⟨96,34⟩,⟨98,33⟩,⟨99,32⟩,⟨101,31⟩,⟨102,30⟩,⟨104,29⟩,⟨105,28⟩,⟨107,27⟩,⟨109,26⟩,⟨110,25⟩,⟨112,24⟩,⟨113,23⟩,⟨115,22⟩,⟨117,21⟩,⟨118,20⟩,⟨120,19⟩,⟨121,18⟩,⟨123,17⟩,⟨124,16⟩,⟨126,15⟩,⟨128,14⟩,⟨129,13⟩,⟨131,12⟩,⟨132,11⟩,⟨134,10⟩,⟨136,9⟩,⟨137,8⟩,⟨139,7⟩,⟨140,6⟩,⟨142,5⟩,⟨143,4⟩,⟨145,3⟩,⟨147,2⟩,⟨148,1⟩]
def cenR5 : List Level := [⟨63,55⟩,⟨61,56⟩,⟨59,57⟩,⟨58,58⟩,⟨56,59⟩,⟨55,60⟩,⟨53,61⟩,⟨52,62⟩,⟨50,63⟩,⟨48,64⟩,⟨47,65⟩,⟨45,66⟩,⟨44,67⟩,⟨42,68⟩,⟨40,69⟩,⟨39,70⟩,⟨37,71⟩,⟨36,72⟩,⟨34,73⟩,⟨33,74⟩,⟨31,75⟩,⟨29,76⟩,⟨28,77⟩,⟨26,78⟩,⟨25,79⟩,⟨23,80⟩,⟨21,81⟩,⟨20,82⟩,⟨18,83⟩,⟨17,84⟩,⟨15,85⟩,⟨14,86⟩,⟨12,87⟩,⟨10,88⟩,⟨9,89⟩,⟨7,90⟩,⟨6,91⟩,⟨4,92⟩]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 10000 in
theorem cen5 : narrow (cenBand 5) pivot cenL5 cenR5 (sz pivot) = true := by decide +kernel
def cenL6 : List Level := [⟨66,53⟩,⟨67,52⟩,⟨69,51⟩,⟨71,50⟩,⟨72,49⟩,⟨74,48⟩,⟨75,47⟩,⟨77,46⟩,⟨79,45⟩,⟨80,44⟩,⟨82,43⟩,⟨83,42⟩,⟨85,41⟩,⟨87,40⟩,⟨88,39⟩,⟨90,38⟩,⟨91,37⟩,⟨93,36⟩,⟨94,35⟩,⟨96,34⟩,⟨98,33⟩,⟨99,32⟩,⟨101,31⟩,⟨102,30⟩,⟨104,29⟩,⟨106,28⟩,⟨107,27⟩,⟨109,26⟩,⟨110,25⟩,⟨112,24⟩,⟨113,23⟩,⟨115,22⟩,⟨117,21⟩,⟨118,20⟩,⟨120,19⟩,⟨121,18⟩,⟨123,17⟩,⟨125,16⟩,⟨126,15⟩,⟨128,14⟩,⟨129,13⟩,⟨131,12⟩,⟨132,11⟩,⟨134,10⟩,⟨136,9⟩,⟨137,8⟩,⟨139,7⟩,⟨140,6⟩,⟨142,5⟩,⟨144,4⟩,⟨145,3⟩,⟨147,2⟩,⟨148,1⟩]
def cenR6 : List Level := [⟨63,55⟩,⟨61,56⟩,⟨60,57⟩,⟨58,58⟩,⟨56,59⟩,⟨55,60⟩,⟨53,61⟩,⟨52,62⟩,⟨50,63⟩,⟨48,64⟩,⟨47,65⟩,⟨45,66⟩,⟨44,67⟩,⟨42,68⟩,⟨41,69⟩,⟨39,70⟩,⟨37,71⟩,⟨36,72⟩,⟨34,73⟩,⟨33,74⟩,⟨31,75⟩,⟨29,76⟩,⟨28,77⟩,⟨26,78⟩,⟨25,79⟩,⟨23,80⟩,⟨22,81⟩,⟨20,82⟩,⟨18,83⟩,⟨17,84⟩,⟨15,85⟩,⟨14,86⟩,⟨12,87⟩,⟨10,88⟩,⟨9,89⟩,⟨7,90⟩,⟨6,91⟩,⟨4,92⟩]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 10000 in
theorem cen6 : narrow (cenBand 6) pivot cenL6 cenR6 (sz pivot) = true := by decide +kernel
def cenL7 : List Level := [⟨66,53⟩,⟨68,52⟩,⟨69,51⟩,⟨71,50⟩,⟨72,49⟩,⟨74,48⟩,⟨76,47⟩,⟨77,46⟩,⟨79,45⟩,⟨80,44⟩,⟨82,43⟩,⟨83,42⟩,⟨85,41⟩,⟨87,40⟩,⟨88,39⟩,⟨90,38⟩,⟨91,37⟩,⟨93,36⟩,⟨95,35⟩,⟨96,34⟩,⟨98,33⟩,⟨99,32⟩,⟨101,31⟩,⟨102,30⟩,⟨104,29⟩,⟨106,28⟩,⟨107,27⟩,⟨109,26⟩,⟨110,25⟩,⟨112,24⟩,⟨114,23⟩,⟨115,22⟩,⟨117,21⟩,⟨118,20⟩,⟨120,19⟩,⟨121,18⟩,⟨123,17⟩,⟨125,16⟩,⟨126,15⟩,⟨128,14⟩,⟨129,13⟩,⟨131,12⟩,⟨133,11⟩,⟨134,10⟩,⟨136,9⟩,⟨137,8⟩,⟨139,7⟩,⟨140,6⟩,⟨142,5⟩,⟨144,4⟩,⟨145,3⟩,⟨147,2⟩,⟨149,1⟩]
def cenR7 : List Level := [⟨63,55⟩,⟨61,56⟩,⟨60,57⟩,⟨58,58⟩,⟨56,59⟩,⟨55,60⟩,⟨53,61⟩,⟨52,62⟩,⟨50,63⟩,⟨49,64⟩,⟨47,65⟩,⟨45,66⟩,⟨44,67⟩,⟨42,68⟩,⟨41,69⟩,⟨39,70⟩,⟨37,71⟩,⟨36,72⟩,⟨34,73⟩,⟨33,74⟩,⟨31,75⟩,⟨30,76⟩,⟨28,77⟩,⟨26,78⟩,⟨25,79⟩,⟨23,80⟩,⟨22,81⟩,⟨20,82⟩,⟨18,83⟩,⟨17,84⟩,⟨15,85⟩,⟨14,86⟩,⟨12,87⟩,⟨11,88⟩,⟨9,89⟩,⟨7,90⟩,⟨6,91⟩,⟨4,92⟩]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 10000 in
theorem cen7 : narrow (cenBand 7) pivot cenL7 cenR7 (sz pivot) = true := by decide +kernel
lemma window {w t a b : ℕ} (ht : 0 < t) (hab : a<b)
    (lo : a*t ≤ w) (hi : w ≤ b*t) :
    ∃ i < b-a, (a+i)*t ≤ w ∧ w ≤ (a+1+i)*t := by
  by_cases eq : w=b*t
  · refine ⟨b-a-1, by omega, ?_, ?_⟩
    · rw [eq]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [show a+1+(b-a-1)=b by omega,eq]
  have low := (Nat.le_div_iff_mul_le ht).mpr lo
  have high := (Nat.div_lt_iff_lt_mul ht).mpr (show w < b*t by omega)
  refine ⟨w/t-a, by omega, ?_, ?_⟩
  · rw [Nat.add_sub_cancel' low,mul_comm]
    exact Nat.mul_div_le _ _
  rw [show a+1+(w/t-a)=w/t+1 by omega,add_mul,one_mul]
  exact (Nat.lt_div_mul_add ht).le
lemma pivotTables (i : ℕ) (h : i < 8) :
    ∃ u v, narrow (cenBand i) pivot u v (sz pivot) := by
  interval_cases i
  · exact ⟨_,_,cen0⟩
  · exact ⟨_,_,cen1⟩
  · exact ⟨_,_,cen2⟩
  · exact ⟨_,_,cen3⟩
  · exact ⟨_,_,cen4⟩
  · exact ⟨_,_,cen5⟩
  · exact ⟨_,_,cen6⟩
  · exact ⟨_,_,cen7⟩
open OMA.S_oeis_a373421
variable {n p k : ℕ}
lemma pivotSmall (hn : 0 < n) (bad : ¬ IsRepresentable n) {r : Level}
    (lo : 4*(sz pivot*sz r) ≤ radius n) (hi : radius n ≤ 8*(sz pivot*sz r))
    (K : At n p r pivot k) :
    6*k = radius n+1+excess n k ∧ excess n k < sz pivot*sz r := by
  have p0 : 0 < sz pivot/2 := by decide +kernel
  have p2 : sz pivot = 2*(sz pivot/2) := by decide +kernel
  have e : sz pivot * sz r = 2*(sz pivot/2*sz r) := by
    rw [← mul_assoc,← p2]
  rw [e] at lo hi
  obtain ⟨i,hi,hl,hh⟩ := window (Nat.mul_pos p0 (szPos r)) (show 8<16 by decide)
    (w:=radius n) (by omega) (by omega)
  have R : Region n (cenBand i) r := by
    refine ⟨hn,bad,show 0<12288 by decide,?_,?_,?_⟩
    · change 0<6*sz pivot
      exact Nat.mul_pos (by decide) (szPos _)
    · change (8+i)*(sz pivot/2)*sz r ≤ _
      rwa [mul_assoc]
    · change _ ≤ (9+i)*(sz pivot/2)*sz r
      rwa [mul_assoc]
  obtain ⟨u,v,ht⟩ := pivotTables i hi
  refine ⟨?_,narrow_lemma R K ht⟩
  simp only [narrow,Bool.and_eq_true] at ht
  exact (bound R (pathOK.start ht.1.1) K).1
lemma centralSmall (hn : 0 < n) (bad : ¬ IsRepresentable n)
    {a b : ℕ} (ha : 64 ≤ a) (hb : 54 ≤ b)
    (lo : 4*(2^a*3^b) ≤ radius n) (hi : radius n ≤ 8*(2^a*3^b))
    (K : rootAt n p a b k) :
    6*k = radius n+1+excess n k ∧ excess n k < 2^a*3^b := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hb
  have eq : 2^(64+x)*3^(54+y) = sz pivot * sz ⟨x,y⟩ := scaled pivot ⟨x,y⟩
  rw [eq] at lo hi ⊢
  exact pivotSmall hn bad lo hi K
lemma canonical (b w : ℕ) (g : 4*(2^64*3^b) ≤ w) :
    ∃ a : ℕ, 64≤a ∧ 4*(2^a*3^b) ≤ w ∧ w ≤ 8*(2^a*3^b) := by
  have large : ∃ t : ℕ, w ≤ 8*(2^(64+t)*3^b) := by
    refine ⟨w, ?_⟩
    have e : w < 2^w := Nat.lt_two_pow_self
    have s := Nat.pow_le_pow_right (by decide : 0<2) (show w≤64+w by omega)
    have h := Nat.le_mul_of_pos_right (2^(64+w)) (by positivity : 0 < 3^b)
    omega
  let t := Nat.find large
  have ht : w ≤ 8*(2^(64+t)*3^b) := Nat.find_spec large
  refine ⟨64+t, by omega, ?_, ht⟩
  by_cases z : t=0
  · simpa [z] using g
  have h : ¬ w ≤ 8*(2^(64+(t-1))*3^b) := Nat.find_min large (show t-1<t by omega)
  rw [show 64+t=64+(t-1)+1 by omega, pow_succ]
  linarith
lemma equidistant {a b k' : ℕ} (p₁ : k%2=k'%2)
    (h : polygonal k ≡ polygonal k' [MOD 2^a*3^b])
    (l : 6*k=radius n+1+excess n k) (l' : 6*k'=radius n+1+excess n k')
    (e : excess n k<12*(2^a*3^b)) (e' : excess n k'<12*(2^a*3^b)) :
    k=k' := by
  have he := (sameParity h p₁).mul_left' 6
  rw [show 6*(2*(2^a*3^b))=12*(2^a*3^b:ℕ) by ring,l,l'] at he
  have t := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) he
  unfold Nat.ModEq at t
  rw [Nat.mod_eq_of_lt e,Nat.mod_eq_of_lt e'] at t
  omega
lemma adj (hn : 0 < n) (bad : ¬ IsRepresentable n)
    {a b a' k' : ℕ} (ha : 64 ≤ a) (ha' : 64 ≤ a') (hb : 54 ≤ b)
    (lo : 4*(2^a*3^b) ≤ radius n) (hi : radius n ≤ 8*(2^a*3^b))
    (lo' : 4*(2^a'*3^(b+1)) ≤ radius n) (hi' : radius n ≤ 8*(2^a'*3^(b+1)))
    (K : rootAt n p a b k) (K' : rootAt n p a' (b+1) k') : k=k' := by
  obtain ⟨l,e⟩ := centralSmall hn bad ha hb lo hi K
  obtain ⟨l',e'⟩ := centralSmall hn bad ha' (by omega) lo' hi' K'
  have three : 2^a'*3^(b+1)=3*(2^a'*3^b:ℕ) := by rw [pow_succ];ring
  rw [three] at lo' hi' e'
  have pl : a'≤a := by
    by_contra! h
    have m := Nat.mul_le_mul_right (3^b) (Nat.pow_le_pow_right (by decide : 0<2) h.le)
    omega
  have eq : polygonal k ≡ polygonal k' [MOD 2^a'*3^b] :=
    (K.2.2.of_dvd (Nat.mul_dvd_mul_right (pow_dvd_pow _ pl) _)).trans
      (K'.2.2.of_dvd (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.le_succ _)))).symm
  exact equidistant (K.2.1.trans K'.2.1.symm) eq l l' (by omega) (by omega)
lemma align {a b a' k' : ℕ}
    (K : rootAt n p a b k) (K' : rootAt n p a' b k')
    (l : 6*k=radius n+1+excess n k) (l' : 6*k'=radius n+1+excess n k')
    (e : excess n k < radius n) (e' : excess n k' < radius n) : k=k' := by
  have f : min a a' ≤ a := min_le_left _ _
  have g : min a a' ≤ a' := min_le_right _ _
  have h : polygonal k ≡ polygonal k' [MOD 2^(min a a')*3^b] :=
    (K.2.2.of_dvd (Nat.mul_dvd_mul_right (pow_dvd_pow _ f) _)).trans
      (K'.2.2.of_dvd (Nat.mul_dvd_mul_right (pow_dvd_pow _ g) _)).symm
  have q : radius n < 12*(2^(min a a')*3^b) := by
    rcases le_total a a' with t|t
    · rw [min_eq_left t];have := K.1;omega
    · rw [min_eq_right t];have := K'.1;omega
  exact equidistant (K.2.1.trans K'.2.1.symm) h l l' (e.trans q) (e'.trans q)
lemma stationary (hn : 0 < n) (bad : ¬ IsRepresentable n)
    {a b a' b' k' : ℕ} (b0 : 54 ≤ b) (bb : b ≤ b')
    (room : 4*(2^64*3^b') ≤ radius n)
    (K : rootAt n p a b k) (K' : rootAt n p a' b' k')
    (l : 6*k=radius n+1+excess n k) (l' : 6*k'=radius n+1+excess n k')
    (e : excess n k < radius n) (e' : excess n k' < radius n) : k=k' := by
  obtain ⟨f,hf⟩ := roots n p (by have := K.2.1;omega)
  induction b',bb using Nat.le_induction generalizing a' k' with
  | base => exact align K K' l l' e e'
  | succ t bt ih =>
    have prev : 4*(2^64*3^t) ≤ radius n := by
      exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide : 0<3) (Nat.le_succ t)))) room
    obtain ⟨v,hv,lv,uv⟩ := canonical t _ prev
    obtain ⟨w,hw,lw,uw⟩ := canonical (t+1) _ room
    obtain ⟨xv,ev⟩ := centralSmall hn bad hv (by omega) lv uv (hf v t)
    obtain ⟨xw,ew⟩ := centralSmall hn bad hw (by omega) lw uw (hf w (t+1))
    have step₁ : k=f v t := ih prev (hf v t) xv (by omega)
    have step₂ := adj hn bad hv hw (by omega) lv uv lw uw (hf v t) (hf w (t+1))
    exact step₁.trans (step₂.trans (align (hf w (t+1)) K' xw l' (by omega) e'))
end Pen
namespace Pen
structure Gate where
  d : ℕ
  z : ℕ
structure Road where
  start : ℕ
  gates : List Gate
def route (c : Band) : Level → List Level → ℕ → Road
  | v, [], x => ⟨Nat.land (screen c v) x, []⟩
  | v, w::u, x =>
    let r := route c w u x
    let d := stride v w
    ⟨Nat.land (screen c v) (cover c d r.start), ⟨d,r.start⟩::r.gates⟩
def leftLevel (c : Band) (v : Level) : Level :=
  let w := Level.mk (Nat.sub v.a 2) (Nat.add v.b 1)
  if OK c w then w else Level.mk (Nat.sub v.a 1) (Nat.add v.b 1)
def spine (c : Band) : ℕ → Level → List Level
  | 0, _ => []
  | t+1, v =>
    if Nat.ble v.a 1 then []
    else
      let w := leftLevel c v
      w::spine c t w
def middle : Level → List Level → Level
  | v, [] => v
  | _, w::u => middle w u
structure Rail where
  d : ℕ
  l : ℕ
  h : ℕ
def smooth (c : Band) : ℕ → List Gate → List Rail
  | _, [] => []
  | b, g::gs =>
    let z := Nat.land g.z (cover c g.d b)
    ⟨g.d,b,z⟩::smooth c z gs
def padB (c : Band) := Nat.mul 8 c.d
def move (c : Band) (d t z : ℕ) :=
  if Nat.beq d t then z
  else if Nat.ble d t then sink z (dn c (Nat.sub t d))
  else rise z (dn c (Nat.sub d t))
def attempt (c : Band) (g : Rail) (j : ℕ) (u : List Rail) : List Rail :=
  let z := Nat.land g.h (hop c g.d g.l j)
  if Nat.beq z 0 then u else
  ⟨Nat.sub (Nat.add (padB c) (Nat.mul j g.d)) (Nat.mul 2 g.d),Nat.land g.l (hop c g.d g.h (Nat.sub 4 j)), z⟩::u
def leaf (c : Band) (g : Rail) : List Rail :=
  attempt c g 0 (attempt c g 1 (attempt c g 2 (attempt c g 3 (attempt c g 4 []))))
def joinOne (c : Band) (a b : Rail) (u : List Rail) : List Rail :=
  let z := Nat.land a.h b.l
  bif Nat.beq z 0 then u else
    let m := padB c
    let x := Nat.land a.l (move c m a.d z)
    let y := Nat.land b.h (move c b.d m z)
    ⟨Nat.sub (Nat.add a.d b.d) m,x,y⟩::u
noncomputable def joinRow (c : Band) (a : Rail) (u : List Rail) : List Rail → List Rail :=
  List.rec u fun b _ t => joinOne c a b t
noncomputable def joins (c : Band) (bs : List Rail) : List Rail → List Rail :=
  List.rec [] fun a _ t => joinRow c a t bs
structure Run where
  marks : List Rail
  tail : List Rail
noncomputable def reduce (c : Band) : ℕ → List Rail → Run
  | 0, [] => ⟨[],[]⟩
  | 0, g::gs => ⟨leaf c g,gs⟩
  | k+1, gs =>
    let a := reduce c k gs
    if a.tail.isEmpty then a else
    let b := reduce c k a.tail
    ⟨joins c b.marks a.marks,b.tail⟩
variable {n x y z k p : ℕ} {c : Band} {r : Level}
lemma hit_ne {m i : ℕ} (a : hit m i) : Nat.beq m 0 = false := by
  by_contra! h
  have b := Nat.beq_eq.mp (Bool.eq_true_of_not_eq_false h)
  simp [hit,b] at a
lemma move_keeps (R : Region n c r) {d t m : ℕ} (eq : x+d*sz r = y+t*sz r)
    (h : hit m (coord c r x)) : hit (move c d t m) (coord c r y) := by
  unfold move
  split
  · rename_i hdt
    have := Nat.beq_eq.mp hdt
    subst t
    rwa [show y=x by omega]
  split
  · rename_i hdt
    have t1 := Nat.mul_le_mul_right (sz r) (Nat.ble_eq.mp hdt)
    exact shrink h (cell R (d:=t-d) (by rw [Nat.sub_mul];omega))
  · rename_i hh
    have t1 := Nat.mul_le_mul_right (sz r) (show t ≤ d by
      by_contra! e
      exact hh (Nat.ble_eq.mpr e.le))
    exact grow h (cell R (d:=d-t) (by rw [Nat.sub_mul];omega))
structure Track (c : Band) (r : Level) (a : Rail) (x y : ℕ) : Prop where
  bound : x ≤ padB c * sz r
  src : hit a.l (coord c r x)
  dst : hit a.h (coord c r y)
  flight : x+a.d*sz r = y+padB c*sz r
def found (c : Band) (r : Level) (l : List Rail) (x y : ℕ) : Prop :=
  ∃ a ∈ l, Track c r a x y
structure Hurdle (c : Band) (r : Level) (a : Rail) (x y : ℕ) : Prop where
  bound : x ≤ padB c * sz r
  src : hit a.l (coord c r x)
  dst : hit a.h (coord c r y)
  jump : ∃ j ≤ 4, x+j*(a.d*sz r) = y+2*(a.d*sz r)
lemma try_step (R : Region n c r) {a : Rail} (H : Hurdle c r a x y) (j : ℕ) (hj : j≤4)
    (u : List Rail) (e : x+j*(a.d*sz r)=y+2*(a.d*sz r) ∨ found c r u x y) :
    found c r (attempt c a j u) x y := by
  rcases e with e|⟨b,hb,hb'⟩
  · have ez := hit_and.mpr ⟨H.dst,hop_keeps R hj e H.src⟩
    simp only [attempt,hit_ne ez,Bool.false_eq_true,if_false]
    refine ⟨_,List.mem_cons_self, H.bound, hit_and.mpr ⟨H.src,?_⟩,ez,?_⟩
    · exact hop_keeps R (show 4-j≤4 by omega) (by
        change y+(4-j)*(a.d*sz r)=x+2*(a.d*sz r)
        rw [Nat.sub_mul];have := Nat.mul_le_mul_right (a.d*sz r) hj;omega) H.dst
    · change x+(padB c+j*a.d-2*a.d)*sz r = y+padB c*sz r
      rw [Nat.sub_mul,add_mul,mul_assoc j,mul_assoc 2]
      have := H.bound
      omega
  · refine ⟨b,?_,hb'⟩
    simp only [attempt]
    split
    · exact hb
    · exact List.mem_cons_of_mem _ hb
lemma in_leaf (R : Region n c r) {a : Rail} (H : Hurdle c r a x y) :
    found c r (leaf c a) x y := by
  obtain ⟨j,hj,e⟩ := H.jump
  apply try_step R H 0 (by decide)
  by_cases h : j=0
  · exact Or.inl (h ▸ e)
  right
  apply try_step R H 1 (by decide)
  by_cases h : j=1
  · exact Or.inl (h ▸ e)
  right
  apply try_step R H 2 (by decide)
  by_cases h : j=2
  · exact Or.inl (h ▸ e)
  right
  apply try_step R H 3 (by decide)
  by_cases h : j=3
  · exact Or.inl (h ▸ e)
  right
  apply try_step R H 4 le_rfl
  exact Or.inl ((show j=4 by omega) ▸ e)
lemma join_step (R : Region n c r) {a b : Rail} (u : List Rail)
    (ha : Track c r a x y) (e : Track c r b y z ∨ found c r u x z) :
    found c r (joinOne c a b u) x z := by
  rcases e with hb|⟨v,hv,hv'⟩
  · have mid := hit_and.mpr ⟨ha.dst,hb.src⟩
    simp only [joinOne,hit_ne mid,cond_false]
    refine ⟨_,List.mem_cons_self,ha.bound,hit_and.mpr ⟨ha.src,move_keeps R ha.flight.symm mid⟩,hit_and.mpr ⟨hb.dst,move_keeps R hb.flight mid⟩,?_⟩
    change x+(a.d+b.d-padB c)*sz r=z+padB c*sz r
    rw [Nat.sub_mul,add_mul]
    have := ha.bound
    have := ha.flight
    have := hb.flight
    omega
  · refine ⟨v,?_,hv'⟩
    simp only [joinOne]
    cases Nat.beq (Nat.land a.h b.l) 0
    · exact List.mem_cons_of_mem _ hv
    · exact hv
lemma join_row_ok (R : Region n c r) {a : Rail} {u bs : List Rail}
    (ha : Track c r a x y) (e : found c r bs y z ∨ found c r u x z) :
    found c r (joinRow c a u bs) x z := by
  induction bs with
  | nil =>
    rcases e with ⟨_,he,_⟩|h
    · simp at he
    · exact h
  | cons b bs ih =>
    apply join_step R _ ha
    rcases e with ⟨v,hv,hv'⟩|h
    · rcases List.mem_cons.mp hv with rfl|t
      · exact Or.inl hv'
      · exact Or.inr (ih (Or.inl ⟨_,t,hv'⟩))
    · exact Or.inr (ih (Or.inr h))
lemma joins_ok (R : Region n c r) {as bs : List Rail}
    (h : found c r as x y) (k : found c r bs y z) : found c r (joins c bs as) x z := by
  obtain ⟨v,hv,hv'⟩ := h
  induction as with
  | nil => simp at hv
  | cons a as ih =>
    rcases List.mem_cons.mp hv with rfl|hv
    · exact join_row_ok R hv' (Or.inl k)
    · obtain ⟨w,hw,hw'⟩ := ih hv
      refine ⟨w,?_,hw'⟩
      change w ∈ joinRow c a (joins c bs as) bs
      generalize joins c bs as = u at *
      clear k
      induction bs with
      | nil => exact hw
      | cons b bs hb =>
        change w ∈ joinOne c a b (joinRow c a u bs)
        simp only [joinOne]
        cases Nat.beq (Nat.land a.h b.l) 0
        · exact List.mem_cons_of_mem _ hb
        · exact hb
inductive Across (c : Band) (r : Level) : List Rail → ℕ → ℕ → Prop
  | nil (x : ℕ) : Across c r [] x x
  | cons {x y z : ℕ} {a : Rail} {u : List Rail} :
      Hurdle c r a x y → Across c r u y z → Across c r (a::u) x z
lemma reduce_sound (R : Region n c r) (d : ℕ) {gs : List Rail}
    (hne : gs ≠ []) (h : Across c r gs x y) :
    ∃ z, found c r (reduce c d gs).marks x z ∧ Across c r (reduce c d gs).tail z y := by
  induction d generalizing gs x with
  | zero =>
    cases h with
    | nil => contradiction
    | cons h t => exact ⟨_,in_leaf R h,t⟩
  | succ d ih =>
    obtain ⟨w,hw,ht⟩ := ih hne h
    simp only [reduce]
    split
    · exact ⟨w,hw,ht⟩
    · rename_i hne'
      have hn : (reduce c d gs).tail ≠ [] := by
        intro e
        rw [e] at hne'
        contradiction
      obtain ⟨z,hz,hz'⟩ := ih hn ht
      exact ⟨z,joins_ok R hw hz,hz'⟩
lemma picks (R : Region n c r) {d : ℕ} {gs : List Rail}
    (hne : gs ≠ []) (h : Across c r gs x y) (t : (reduce c d gs).tail.isEmpty) :
    found c r (reduce c d gs).marks x y := by
  obtain ⟨z,hz,ht⟩ := reduce_sound R d hne h
  have e := List.isEmpty_iff.mp t
  rw [e] at ht
  cases ht
  exact hz
def roomy (c : Band) : Level → List Level → Bool
  | _, [] => true
  | v, w::u => Nat.ble (Nat.mul 12 (sz v)) (padB c) && roomy c w u
variable {v : Level} {u : List Level} {f : Level → ℕ}
lemma route_start (R : Region n c r)
    (F : ∀ a, At n p r a (f a)) (o : pathOK c v u)
    (h : hit z (coord c r (excess n (f (middle v u))))) :
    hit (route c v u z).start (coord c r (excess n (f v))) := by
  induction u generalizing v with
  | nil => exact hit_and.mpr ⟨inScreen R o (F v),h⟩
  | cons w u ih =>
    simp only [pathOK,Bool.and_eq_true] at o
    rw [route]
    apply hit_and.mpr
    refine ⟨inScreen R o.1.1 (F v),?_⟩
    rw [swapS]
    exact cover_step R (pathOK.start o.2) o.1.1 (swapL _ _ _ o.1.2) (F w) (F v) (ih o.2 h)
lemma smooth_across (R : Region n c r)
    (F : ∀ a, At n p r a (f a)) (o : pathOK c v u) (space : roomy c v u)
    (h : hit z (coord c r (excess n (f (middle v u)))))
    (hx : hit x (coord c r (excess n (f v)))) :
    Across c r (smooth c x (route c v u z).gates)
      (excess n (f v)) (excess n (f (middle v u))) := by
  induction u generalizing v x with
  | nil => exact Across.nil _
  | cons w u ih =>
    simp only [pathOK,Bool.and_eq_true] at o
    simp only [roomy,Bool.and_eq_true,Nat.ble_eq] at space
    have ws := pathOK.start o.2
    have hy := hit_and.mpr ⟨route_start R F o.2 h,cover_step R o.1.1 ws o.1.2 (F v) (F w) hx⟩
    simp only [route,middle,smooth]
    apply Across.cons _ (ih o.2 space.2 h hy)
    refine ⟨?_,hx,hy,step R o.1.1 ws o.1.2 (F v) (F w)⟩
    obtain ⟨a,b⟩ := bound R o.1.1 (F v)
    have := Nat.mul_le_mul_right (sz r) (show 12*sz v≤padB c from space.1)
    omega
lemma lift_marks (R : Region n c r) {d : ℕ}
    (F : ∀ a, At n p r a (f a)) (o : pathOK c v u) (space : roomy c v u)
    (ne : u≠[]) (h : hit z (coord c r (excess n (f (middle v u)))))
    (hx : hit x (coord c r (excess n (f v))))
    (t : (reduce c d (smooth c x (route c v u z).gates)).tail.isEmpty) :
    found c r (reduce c d (smooth c x (route c v u z).gates)).marks
      (excess n (f v)) (excess n (f (middle v u))) := by
  refine picks R ?_ (smooth_across R F o space h hx) t
  cases u with
  | nil => contradiction
  | cons w u => simp only [route,smooth,ne_eq,List.cons_ne_nil,not_false_eq_true]
end Pen
namespace Pen
def win (l h : ℕ) := Nat.sub (Nat.shiftLeft 1 h) (Nat.shiftLeft 1 l)
def wish (l h i j : ℕ) := win (Nat.sub l j) (Nat.sub h i)
def dmin (c : Band) (S : ℕ) := dn c (Nat.sub S (Nat.mul 2 c.h))
def dmax (c : Band) (S : ℕ) := Nat.add 1 (up c (Nat.sub S (Nat.mul 2 c.l)))
noncomputable def echoMask (m w l h : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i r =>
    let a := Nat.mul i w
    let b := Nat.add a w
    bif Nat.beq (Nat.land m (win a b)) 0 then r
    else Nat.lor r (wish l h a b))
noncomputable def mirrors (c : Band) (S m : ℕ) :=
   echoMask m (Nat.div c.g 32) (dmin c S) (dmax c S) 64
variable {i j l h m n x y S w : ℕ} {c : Band} {r : Level}
lemma hit_win (a : l ≤ i) (b : i < h) : hit (win l h) i := by
  change Nat.testBit ((1 <<< h) - (1 <<< l)) i = true
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul]
  have e : 2^h-2^l = ((2^(h-l)-1 : ℕ) <<< l) := by
    rw [Nat.shiftLeft_eq,Nat.sub_mul,← pow_add,Nat.sub_add_cancel (a.trans b.le),one_mul]
  rw [e,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
  simp [a,show i-l<h-l by omega]
lemma hit_wish (a : i ≤ x) (b : x < j) (e : l ≤ x+y+1) (f : x+y < h) :
    hit (wish l h i j) y := by
  exact hit_win (l:=l-j) (h:=h-i) (by omega) (by omega)
lemma echo_sound (e : l ≤ x+y+1) (f : x+y < h) (q : x < i*w) (z : hit m x) :
    hit (echoMask m w l h i) y := by
  induction i with
  | zero => simp at q
  | succ i ih =>
    let a := i*w
    let b := a+w
    let g := echoMask m w l h i
    change hit (bif Nat.beq (Nat.land m (win a b)) 0 then g else Nat.lor g (wish l h a b)) y
    by_cases q' : x < i*w
    · cases Nat.beq (Nat.land m (win a b)) 0
      · exact hit_or.mpr (Or.inl (ih q'))
      · exact ih q'
    have lt : x<b := by rwa [Nat.succ_mul] at q
    have le : a≤x := Nat.le_of_not_gt q'
    rw [hit_ne (hit_and.mpr ⟨z,hit_win le lt⟩)]
    exact hit_or.mpr (Or.inr (hit_wish le lt e f))
lemma up_dn (c : Band) (hd : 0<c.d) (w : ℕ) : dn c w ≤ up c w := by
  exact Nat.div_le_div_right (show w*c.g ≤ w*c.g+c.d-1 by omega)
lemma coord_le (R : Region n c r) (e : x ≤ w*sz r) : coord c r x ≤ up c w := by
  rcases e.eq_or_lt with he | he
  · rw [he,coord,mul_right_comm w (sz r) c.g,Nat.mul_div_mul_right _ _ (szPos r)]
    exact up_dn c R.d w
  exact (lt_of_not_ge (fun q => (not_le_of_gt he) (up_le R _ _ q))).le
lemma csum (R : Region n c r) (e : x+y+2*radius n = S*sz r) :
    dmin c S ≤ coord c r x+coord c r y+1 ∧ coord c r x+coord c r y < dmax c S := by
  have a : (S-2*c.h)*sz r ≤ x+y := by
    rw [Nat.sub_mul,mul_assoc]
    have := R.hi
    omega
  have b : x+y ≤ (S-2*c.l)*sz r := by
    rw [Nat.sub_mul,mul_assoc]
    have := R.lo
    omega
  have u : dn c (S-2*c.h) ≤ coord c r (x+y) :=
    Nat.le_of_not_gt (fun z => (not_lt_of_ge a) (ls_dn R _ _ z))
  have v := coord_le R b
  change dn c (S-2*c.h) ≤ _ ∧ _ < 1+up c (S-2*c.l)
  have f : coord c r (x+y) = coord c r x+coord c r y ∨
      coord c r (x+y) = coord c r x+coord c r y+1 := by
    unfold coord
    rw [add_mul,Nat.add_div (Nat.mul_pos R.d (szPos r))]
    split <;> omega
  omega
lemma echo_start (R : Region n c r) (e : x+y+2*radius n = S*sz r)
    (q : coord c r x < 64*(c.g/32)) (z : hit m (coord c r x)) :
    hit (mirrors c S m) (coord c r y) := by
  obtain ⟨u,v⟩ := csum R e
  exact echo_sound u v q z
noncomputable def loPack (f : ℕ) : List Rail → List Rail :=
  List.rec [] fun a _ t =>
    let z := Nat.land a.h f
    bif Nat.beq z 0 then t else ⟨a.d,a.l,z⟩ :: t
noncomputable def hiPack (f d : ℕ) : List Rail → List Rail :=
  List.rec [] fun a _ t =>
    let z := Nat.land f (sink a.h d)
    bif Nat.beq z 0 then t else ⟨a.d,a.l,z⟩ :: t
noncomputable def keepL (m : ℕ) : List Rail → List Rail :=
  List.rec [] fun a _ t =>
      bif Nat.beq (Nat.land a.l m) 0 then t else a::t
noncomputable def checkRow (trial : ℕ → ℕ → ℕ → Bool) (a : Rail) (t : Bool) : List Rail → Bool :=
  List.rec t fun b _ s =>
    let p := Nat.land a.h b.h
    bif Nat.beq p 0 then s else trial a.d b.d p && s
noncomputable def checkGroup (trial : ℕ → ℕ → ℕ → Bool) (x y : List Rail) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ t => checkRow trial a t y) x
noncomputable def descend (trial : ℕ → ℕ → ℕ → Bool) (l h : ℕ) :
    ℕ → ℕ → ℕ → List Rail → List Rail → Bool
  | 0, _, _, x, y => checkGroup trial x y
  | t+1, i, j, x, y =>
    bif x.isEmpty || y.isEmpty then true else
    let m := Nat.div (Nat.add i j) 2
    let recu := fun a b => descend trial l h t a b (keepL (win a b) x) (keepL (wish l h a b) y)
    recu i m && recu m j
noncomputable def dualTest (c : Band) (f d S : ℕ) (u : List Rail)
    (trial : ℕ → ℕ → ℕ → Bool) : Bool :=
  let dd := dn c d
  let a := loPack (sink f dd) u
  let b := hiPack f dd u
  descend trial (dmin c S) (dmax c S) 5 0 (Nat.mul 2 c.g) a b
variable {a b : Rail} {u v : List Rail} {trial : ℕ → ℕ → ℕ → Bool} {z : ℕ}
lemma lo_pack (ha : a ∈ u) (g : hit (Nat.land a.h m) i) :
    ⟨a.d,a.l,Nat.land a.h m⟩ ∈ loPack m u := by
  induction u with
  | nil => simp at ha
  | cons w u ih =>
    change _ ∈ (bif Nat.beq (Nat.land w.h m) 0 then loPack m u
      else (⟨w.d,w.l,Nat.land w.h m⟩::loPack m u))
    rcases List.mem_cons.mp ha with rfl|e
    · rw [hit_ne g]
      exact List.mem_cons_self
    · cases Nat.beq (Nat.land w.h m) 0
      · exact List.mem_cons_of_mem _ (ih e)
      · exact ih e
lemma hi_pack (ha : a ∈ u) (g : hit (Nat.land m (sink a.h j)) i) :
    ⟨a.d,a.l,Nat.land m (sink a.h j)⟩ ∈ hiPack m j u := by
  induction u with
  | nil => simp at ha
  | cons w u ih =>
    change _ ∈ (bif Nat.beq (Nat.land m (sink w.h j)) 0 then hiPack m j u
      else (⟨w.d,w.l,Nat.land m (sink w.h j)⟩::hiPack m j u))
    rcases List.mem_cons.mp ha with rfl|e
    · rw [hit_ne g]
      exact List.mem_cons_self
    · cases Nat.beq (Nat.land m (sink w.h j)) 0
      · exact List.mem_cons_of_mem _ (ih e)
      · exact ih e
lemma keep_ok (ha : a ∈ u) (p : hit a.l i) (q : hit m i) : a ∈ keepL m u := by
  induction u with
  | nil => simp at ha
  | cons b u ih =>
    change _ ∈ (bif Nat.beq (Nat.land b.l m) 0 then keepL m u else b::keepL m u)
    rcases List.mem_cons.mp ha with rfl|e
    · rw [hit_ne (hit_and.mpr ⟨p,q⟩)]
      exact List.mem_cons_self
    · cases Nat.beq (Nat.land b.l m) 0
      · exact List.mem_cons_of_mem _ (ih e)
      · exact ih e
lemma row_ok {t : Bool} (k : checkRow trial a t v) :
    t = true ∧ ∀ b∈v, hit (Nat.land a.h b.h) z → trial a.d b.d (Nat.land a.h b.h) := by
  induction v with
  | nil => exact ⟨k,by simp⟩
  | cons b v ih =>
    change (bif Nat.beq (Nat.land a.h b.h) 0 then checkRow trial a t v
      else trial a.d b.d (Nat.land a.h b.h) && checkRow trial a t v) = true at k
    have e : checkRow trial a t v := by
      cases h : Nat.beq (Nat.land a.h b.h) 0 <;> rw [h] at k <;> first | exact k | exact (Bool.and_eq_true_iff.mp k).2
    obtain ⟨ht,hv⟩ := ih e
    refine ⟨ht,?_⟩
    intro w hw h
    rcases List.mem_cons.mp hw with rfl|hw
    · rw [hit_ne h] at k
      exact (Bool.and_eq_true_iff.mp k).1
    exact hv w hw h
lemma group_ok (g : checkGroup trial u v) (ha : a∈u) (hb : b∈v)
    (e : hit (Nat.land a.h b.h) z) : trial a.d b.d (Nat.land a.h b.h) := by
  induction u with
  | nil => simp at ha
  | cons w u ih =>
    obtain ⟨g',h⟩ := row_ok (z:=z)
      (show checkRow trial w (checkGroup trial u v) v from g)
    rcases List.mem_cons.mp ha with rfl|ha
    · exact h b hb e
    exact ih g' ha
lemma descend_ok {t : ℕ} (g : descend trial l h t i j u v)
    (ha : a∈u) (hb : b∈v) (pa : hit a.l x) (pb : hit b.l y)
    (e : hit (Nat.land a.h b.h) z)
    (hx : i ≤ x) (hy : x < j) (hs : l ≤ x+y+1) (ht : x+y < h) :
    trial a.d b.d (Nat.land a.h b.h) := by
  induction t generalizing i j u v with
  | zero => exact group_ok g ha hb e
  | succ t ih =>
    have u1 : u.isEmpty = false := by cases u <;> simp_all only [List.not_mem_nil,List.isEmpty_cons]
    have v1 : v.isEmpty = false := by cases v <;> simp_all only [List.not_mem_nil,List.isEmpty_cons]
    simp only [descend,u1,v1,Bool.or_self,cond_false,Bool.and_eq_true] at g
    by_cases q : x < Nat.div (Nat.add i j) 2
    · exact ih g.1 (keep_ok ha pa (hit_win hx q)) (keep_ok hb pb (hit_wish hx q hs ht)) hx q
    · have hq := Nat.le_of_not_gt q
      exact ih g.2 (keep_ok ha pa (hit_win hq hy)) (keep_ok hb pb (hit_wish hq hy hs ht)) hq hy
lemma dual_ok (R : Region n c r) {d f x' y' : ℕ}
    (T : dualTest c f d S u trial) (ha : a ∈ u) (hb : b ∈ u)
    (ta : Track c r a x x') (tb : Track c r b y y')
    (p : hit f (coord c r x')) (q : hit f (coord c r y'))
    (e : x+y+2*radius n=S*sz r) (g : y'=x'+d*sz r) (hx : coord c r x < 2*c.g) :
    ∃ z, hit z (coord c r x') ∧ trial a.d b.d z := by
  obtain ⟨l,h⟩ := csum R e
  have hr := cell R g
  have u1 := hit_and.mpr ⟨ta.dst,shrink q hr⟩
  have v1 := hit_and.mpr ⟨p,shrink tb.dst hr⟩
  have w := hit_and.mpr ⟨u1,v1⟩
  exact ⟨_,w,descend_ok T (lo_pack ha u1) (hi_pack hb v1) ta.src tb.src w
    (Nat.zero_le _) hx l h⟩
end Pen
namespace Pen
open OMA.S_oeis_a373421 PracticalPentagonal
structure Gift where
  n : ℕ
  k : ℕ
  a : ℕ
  b : ℕ
  p : ℕ
def sq (k : ℕ) := Nat.mul k k
def divisorSum (a b : ℕ) : ℕ :=
  Nat.div (Nat.mul (Nat.sub (Nat.mul 2 (Nat.pow 2 a)) 1)
    (Nat.sub (Nat.mul 3 (Nat.pow 3 b)) 1)) 2
def redeems (z : Gift) : Bool :=
  let m := Nat.mul (Nat.mul (Nat.pow 2 z.a) (Nat.pow 3 z.b)) z.p
  let h := divisorSum z.a z.b
  let q := Nat.sub z.n (polygonal z.k)
  Nat.ble 1 z.a && Nat.ble 1 z.p && Nat.ble z.p (Nat.add h 1) &&
   Nat.ble 1 q && Nat.beq (Nat.mod q m) 0 &&
   Nat.ble q (Nat.mul m (Nat.add (Nat.mul z.p h) 1))
def readGift (n z : ℕ) : Gift :=
  ⟨n,Nat.div z 16777216,Nat.mod (Nat.div z 65536) 256,Nat.mod (Nat.div z 256) 256,Nat.mod z 256⟩
def granted (n : ℕ) : List ℕ → Bool
  | [] => false
  | z::u => redeems (readGift n z) || granted n u
lemma divisorSum_eq (a b : ℕ) : divisorSum a b = sig (2^a*3^b) := by
  change (2*2^a-1)*(3*3^b-1)/2=_
  rw [← sigSmooth]
  omega
lemma extend {a b p : ℕ} (e : 1≤a) (f : 1≤p) (g : p ≤ divisorSum a b + 1) :
    IsPractical (2^a*3^b*p) ∧ p*divisorSum a b ≤ sig (2^a*3^b*p) := by
  rw [divisorSum_eq] at g ⊢
  have s := practical_smooth a b e
  refine ⟨practical_mul s f g,?_⟩
  rw [mul_comm _ p]
  exact sigma_mul_lower _ _ f s.1
lemma redeems_ok {z : Gift} (h : redeems z) : IsRepresentable z.n := by
  simp only [redeems,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,p⟩,u⟩,q⟩,t⟩ := h
  change z.p ≤ divisorSum z.a z.b + 1 at p
  let m := 2^z.a*3^z.b*z.p
  change 1 ≤ z.n-polygonal z.k at u
  change (z.n-polygonal z.k)%m=0 at q
  change z.n-polygonal z.k ≤ m*(z.p*divisorSum z.a z.b+1) at t
  obtain ⟨e,f⟩ := extend a b p
  have F : z.n-polygonal z.k ≤ m*(sig m+1) :=
    t.trans (Nat.mul_le_mul_left m (Nat.add_le_add_right f 1))
  have g : polygonal z.k < z.n := by omega
  exact fit (m:=m) e ((Nat.modEq_iff_dvd' g.le).mpr (Nat.dvd_of_mod_eq_zero q)) g (by omega)
lemma granted_ok {n : ℕ} {u : List ℕ} (h : granted n u) : IsRepresentable n := by
  induction u with
  | nil => simp [granted] at h
  | cons z u ih =>
    rw [granted,Bool.or_eq_true] at h
    rcases h with e|e
    · exact redeems_ok e
    exact ih e
def startN (c : Band) := Nat.div (sq (Nat.sub c.l 1)) 24
def keys (Q R I : ℕ) : Bool :=
  let M := Nat.mul Q R
  let J := Nat.sub (Nat.add M 1) I
  Nat.beq (Nat.mod I Q) (Nat.mod 1 Q) && Nat.beq (Nat.mod I R) 0 &&
   Nat.beq (Nat.mod J Q) 0 && Nat.beq (Nat.mod J R) (Nat.mod 1 R)
def fitsBand (c : Band) (M : ℕ) : Bool :=
  Nat.ble (sq c.h) (Nat.mul 24 (Nat.add (startN c) M)) &&
  Nat.ble (startN c) (Nat.mul 10 M)
def reconstruction (c : Band) (M I k t : ℕ) : ℕ :=
  let J := Nat.sub (Nat.add M 1) I
  let z := Nat.add (Nat.mul 10 M) (Nat.add (Nat.mul (polygonal k) I) (Nat.mul (polygonal t) J))
  Nat.add (startN c) (Nat.mod (Nat.sub z (startN c)) M)
def unitL : Level := ⟨0,0⟩
lemma sz_unit : sz unitL = 1 := rfl
variable {n Q R I t k M : ℕ} {c : Band}
lemma recover (g : Region n c unitL) (p : fitsBand c M) {z : ℕ}
    (h : z ≡ n [MOD M]) (hz : 10*M ≤ z) : startN c + (z-startN c)%M = n := by
  simp only [fitsBand,Bool.and_eq_true,Nat.ble_eq] at p
  change c.h*c.h ≤ 24*(startN c+M) ∧ startN c ≤ 10*M at p
  have a : c.l ≤ radius n := by simpa [sz_unit] using g.lo
  have b : radius n ≤ c.h := by simpa [sz_unit] using g.hi
  have l : startN c ≤ n := by
    change (c.l-1)*(c.l-1)/24≤n
    rw [← pow_two]
    have := (Nat.pow_le_pow_left (Nat.sub_le_sub_right a 1) 2).trans (le_rad n)
    omega
  have u : n < startN c+M := by
    have e := (rad_le n).trans (Nat.pow_le_pow_left b 2)
    rw [pow_two] at e
    omega
  have hz' : z-startN c ≡ n-startN c [MOD M] := by
    apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl (startN c))
    rwa [Nat.add_sub_of_le (p.2.trans hz),Nat.add_sub_of_le l]
  unfold Nat.ModEq at hz'
  rw [hz',Nat.mod_eq_of_lt (by omega)]
  omega
lemma crt (g : Region n c unitL) (co : Nat.Coprime Q R) (p : fitsBand c (Q*R))
    (h : keys Q R I) (q : polygonal k ≡ n [MOD Q]) (r : polygonal t ≡ n [MOD R]) :
    reconstruction c (Q*R) I k t = n := by
  let J := Q*R+1-I
  simp only [keys,Bool.and_eq_true,Nat.beq_eq] at h
  have iQ : I ≡ 1 [MOD Q] := h.1.1.1
  have iR : I ≡ 0 [MOD R] := by unfold Nat.ModEq;rw [Nat.zero_mod];exact h.1.1.2
  have jQ : J ≡ 0 [MOD Q] := by unfold Nat.ModEq;rw [Nat.zero_mod];exact h.1.2
  have jR : J ≡ 1 [MOD R] := h.2
  let z := polygonal k*I + polygonal t*J
  have hz : z ≡ n [MOD Q*R] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul co).mp
    constructor
    · simpa only [mul_one,mul_zero,add_zero] using
        (q.mul iQ).add (jQ.mul_left (polygonal t))
    · simpa only [mul_one,mul_zero,zero_add] using
        (iR.mul_left (polygonal k)).add (r.mul jR)
  have f : 10*(Q*R)+z ≡ n [MOD Q*R] :=
    ((Nat.modEq_mul_modulus_add_iff (b:=10)).mpr hz.symm).symm
  exact recover g p f (Nat.le_add_right _ _)
def newton (r h : ℕ) := Nat.div (Nat.add h (Nat.div r h)) 2
def estimate (c : Band) (n : ℕ) :=
  newton (Nat.mul 24 n) (newton (Nat.mul 24 n) c.h)
lemma newton_upper {h : ℕ} (e : radius n-1 ≤ h) :
    radius n-1 ≤ newton (24*n) h := by
  let w := radius n-1
  change w≤(h+24*n/h)/2
  have hw : w^2≤24*n := le_rad n
  by_cases z : h=0
  · have : w=0 := by unfold w;omega
    rw [this]; exact Nat.zero_le _
  suffices 2*w-h≤24*n/h by omega
  apply (Nat.le_div_iff_mul_le (by omega : 0<h)).mpr
  rw [Nat.sub_mul]
  have h1 : 2*w*h ≤ 24*n+h*h := by
    zify at hw ⊢
    nlinarith [sq_nonneg ((w:ℤ)-h)]
  omega
lemma estimate_ok (g : Region n c unitL) :
    24*n/(estimate c n+1)+1 ≤ radius n ∧ radius n ≤ estimate c n+1 := by
  have h : radius n ≤ c.h := by simpa [sz_unit] using g.hi
  have w : radius n-1 ≤ estimate c n :=
    newton_upper (newton_upper (by omega))
  refine ⟨?_,by omega⟩
  apply Nat.succ_le_of_lt
  rw [Nat.div_lt_iff_lt_mul (by omega : 0<estimate c n+1)]
  have l := rad_le n
  have b := Nat.mul_le_mul_left (radius n) (show radius n≤estimate c n+1 by omega)
  rw [pow_two] at l
  omega
def accept (c : Band) (gifts : List ℕ) (N a q : ℕ) : Bool :=
    let r := Nat.mul 24 N
    bif Nat.ble (sq c.h) r then true else
    let i := Nat.mod N 5
    bif Nat.beq i 0 || Nat.beq i 2 || Nat.ble N 98000 then true else
    let w := Nat.add (estimate c N) 1
    let v := Nat.div r w
    let g1 := dn c (Nat.sub a w)
    let g2 := up c (Nat.sub a v)
    let f := Nat.land q (win g1 g2)
    Nat.beq f 0 || granted N gifts
def trial (c : Band) (M I d S : ℕ) (gifts : List ℕ) (x y z : ℕ) : Bool :=
  let a := Nat.div (Nat.sub (Nat.add (Nat.add S x) y) (Nat.add d (Nat.mul 2 (padB c)))) 2
  let lo := dn c (Nat.sub a c.h)
  let hi := up c (Nat.add 1 (Nat.sub a c.l))
  let q := Nat.land z (win lo hi)
  bif Nat.beq q 0 then true else
    let m := Nat.sub (Nat.add a (padB c)) x
    let k := Nat.div (Nat.add m 1) 6
    let t := Nat.div (Nat.add a 1) 6
    let N := reconstruction c M I k t
    accept c gifts N a q
variable {S d x y z e a : ℕ} {gifts : List ℕ}
def relevant (n : ℕ) : Prop :=
  98000 < n ∧ (n%5=1 ∨ n%5=3 ∨ n%5=4)
lemma hit_aux (g : Region n c unitL) {l h : ℕ}
    (low : l ≤ e) (high : e < h) :
    hit (win (dn c l) (up c h)) (coord c unitL e) := by
  apply hit_win
  · by_contra! p
    have := ls_dn g _ _ p
    rw [sz_unit,mul_one] at this
    omega
  · by_contra! p
    have := up_le g _ _ p
    rw [sz_unit,mul_one] at this
    omega
lemma no_accept (g : Region n c unitL) (rel : relevant n)
    (ha : a=radius n+e) (hz : hit z (coord c unitL e)) :
    ¬ accept c gifts n a z := by
  have hh : radius n ≤ c.h := by simpa [sz_unit] using g.hi
  have rad := (rad_le n).trans (Nat.pow_le_pow_left hh 2)
  rw [pow_two] at rad
  have s : Nat.ble (sq c.h) (Nat.mul 24 n) = false := by
    exact Bool.eq_false_iff.mpr (fun k => by
      have k' : c.h*c.h≤24*n := Nat.ble_eq.mp k
      omega)
  have f : (Nat.beq (Nat.mod n 5) 0 || Nat.beq (Nat.mod n 5) 2 || Nat.ble n 98000) = false := by
    simp only [Bool.eq_false_iff,ne_eq,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq]
    change ¬ ((n%5=0 ∨ n%5=2) ∨ n≤98000)
    unfold relevant at rel
    omega
  obtain ⟨hl,hu⟩ := estimate_ok g
  have z' := hit_and.mpr ⟨hz,hit_aux g
    (l:=a-(estimate c n+1)) (h:=a-24*n/(estimate c n+1)) (by omega) (by omega)⟩
  simp only [accept,s,f,cond_false,Bool.or_eq_true]
  rintro (d'|w)
  · have := hit_ne z'
    exact Bool.false_ne_true (this.symm.trans d')
  · exact g.bad (granted_ok w)
lemma no_trial (g : Region n c unitL) (rel : relevant n)
    (co : Nat.Coprime Q R) (p : fitsBand c (Q*R))
    (h : keys Q R I) (q : polygonal k ≡ n [MOD Q]) (r : polygonal t ≡ n [MOD R])
    (hk : 0<k) (jump : 6*k+x=6*t+padB c) (link : 6*t=radius n+e+1)
    (sum : S+x+y=2*(radius n+e)+(d+2*padB c))
    (hz : hit z (coord c unitL e)) :
    ¬ trial c (Q*R) I d S gifts x y z := by
  let a := radius n+e
  have eq : Nat.div (Nat.sub (Nat.add (Nat.add S x) y) (Nat.add d (Nat.mul 2 (padB c)))) 2 = a := by
    change (S+x+y-(d+2*padB c))/2=a
    unfold a
    omega
  have jt : Nat.div (Nat.add a 1) 6 = t := by
    change (a+1)/6=t
    unfold a
    omega
  have jk : Nat.div (Nat.add (Nat.sub (Nat.add a (padB c)) x) 1) 6 = k := by
    change (a+padB c-x+1)/6=k
    unfold a
    omega
  have hl : c.l ≤ radius n := by simpa [sz_unit] using g.lo
  have hu : radius n ≤ c.h := by simpa [sz_unit] using g.hi
  have z' := hit_and.mpr ⟨hz,hit_aux g
    (l:=a-c.h) (h:=1+(a-c.l)) (by unfold a;omega) (by unfold a;omega)⟩
  simp only [trial,eq,jk,jt,crt g co p h q r]
  change ¬ (bif Nat.beq (Nat.land z (win (dn c (a-c.h)) (up c (1+(a-c.l))))) 0 then true
    else accept c gifts n a (Nat.land z (win (dn c (a-c.h)) (up c (1+(a-c.l))))))
  rw [hit_ne z']
  exact no_accept g rel rfl z'
end Pen
namespace Pen
open OMA.S_oeis_a373421
def s₁ (Q : ℕ) := Nat.mul (if Nat.beq (Nat.mod Q 3) 1 then 16 else 20) Q
def s₂ (Q l : ℕ) := if Nat.beq (Nat.mod Q 3) 2 && Nat.ble l (Nat.mul 4 Q) then Nat.mul 8 Q else 0
def choiceS (Q l S : ℕ) : Prop := S=s₁ Q ∨ (S=s₂ Q l ∧ s₂ Q l≠0)
variable {n k t p q A B x y l : ℕ}
lemma tipSum (K : rootAt n p A 0 k) (T : rootAt n q A 0 t) (pq : p≠q)
    (ek : 6*k=x+1+radius n) (et : 6*t=y+1+radius n)
    (hl : 3*2^A≤l) (hh : l≤radius n) :
    choiceS (2^A) l (x+y+2*radius n) := by
  let Q := 2^A
  have P : 0<Q := by unfold Q; positivity
  have rk : polygonal k ≡ n [MOD 2^A] := by simpa using K.2.2
  have rt : polygonal t ≡ n [MOD 2^A] := by simpa using T.2.2
  have kn : k<2*Q := by simpa [Q] using K.1
  have tn : t<2*Q := by simpa [Q] using T.1
  have kn' := K.2.1
  have tn' := T.2.1
  obtain ⟨j,hj⟩ := binarySum (rk.trans rt.symm) (by omega)
  have f : 3*((t:ℤ)+k)-1=2*(Q:ℤ)*j := by simpa [Q] using hj
  have hp : (0:ℤ)<2*Q := by omega
  have ja : 2≤j := by
    by_contra! e
    have := mul_le_mul_of_nonneg_left (show j≤1 by omega) hp.le
    omega
  have jb : j<6 := by
    by_contra! e
    have := mul_le_mul_of_nonneg_left e hp.le
    omega
  clear hj
  change choiceS Q l _
  unfold choiceS s₁ s₂
  simp only [Nat.beq_eq,Bool.and_eq_true,Nat.ble_eq]
  change x+y+2*radius n=(if Q%3=1 then 16 else 20)*Q ∨
    (x+y+2*radius n=(if Q%3=2 ∧ l ≤ 4*Q then 8*Q else 0) ∧
     (if Q%3=2 ∧ l ≤ 4*Q then 8*Q else 0)≠0)
  interval_cases j <;> split_ifs <;> omega
lemma tipGap (K : rootAt n p 1 B k) (T : rootAt n q 1 B t) (pq : p≠q)
    (ek : 6*k=x+1+radius n) (et : 6*t=y+1+radius n) (ord : k≤t) :
    y=x+6*3^B ∨ y=x+18*3^B := by
  have rk := K.2.2.of_dvd (dvd_mul_left (3^B) (2^1))
  have rt := T.2.2.of_dvd (dvd_mul_left (3^B) (2^1))
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' ord).mp (sameThree (rk.trans rt.symm))
  have ht := T.1
  have han := T.2.1
  have hbn := K.2.1
  have tj : j < 4 := by
    by_contra! lo
    have := Nat.mul_le_mul_left (3^B) lo
    omega
  interval_cases j <;> omega
def endMask (c : Band) (R f : ℕ) :=
  let d := dn c (Nat.mul 6 R)
  let d' := dn c (Nat.mul 18 R)
  Nat.lor (Nat.lor (sink f d) (rise f d)) (Nat.lor (sink f d') (rise f d'))
noncomputable def startMask (c : Band) (Q m : ℕ) :=
  let x := mirrors c (s₁ Q) m
  let u := s₂ Q c.l
  let y := bif Nat.beq u 0 then 0 else mirrors c u m
  Nat.land m (Nat.lor x y)
section
variable {c : Band} {r : Level} {m R S Q : ℕ}
lemma end_hit (g : Region n c r)
    (hx : hit m (coord c r x)) (hy : hit m (coord c r y))
    (e : y=x+6*R*sz r ∨ y=x+18*R*sz r) :
    hit (endMask c R m) (coord c r x) ∧ hit (endMask c R m) (coord c r y) := by
  simp only [endMask,hit_or]
  rcases e with e|e
  · have a := cell g e
    exact ⟨.inl (.inl (shrink hy a)),.inl (.inr (grow hx a))⟩
  · have a := cell g e
    exact ⟨.inr (.inl (shrink hy a)),.inr (.inr (grow hx a))⟩
lemma start_hit (g : Region n c r)
    (hx : hit m (coord c r x)) (hy : hit m (coord c r y))
    (e : x+y+2*radius n=S*sz r) (s : choiceS Q c.l S)
    (qy : coord c r y<64*(c.g/32)) :
    hit (startMask c Q m) (coord c r x) := by
  have t := echo_start g (x:=y) (y:=x) (by rw [add_comm y x];exact e) qy hy
  unfold startMask
  apply hit_and.mpr
  refine ⟨hx, hit_or.mpr ?_⟩
  rcases s with rfl|⟨rfl,z⟩
  · exact Or.inl t
  · have h : Nat.beq (s₂ Q c.l) 0 = false :=
      Bool.eq_false_iff.mpr (fun k => z (Nat.beq_eq.mp k))
    exact Or.inr (by rw [h];exact t)
end
structure Tile where
  A : ℕ
  c : Band
  u : List Level
  I : ℕ
  gifts : List ℕ
def Tile.Q (a : Tile) := Nat.pow 2 a.A
def Tile.v (a : Tile) : Level := ⟨a.A,0⟩
def Tile.w (a : Tile) := middle a.v a.u
def Tile.R (a : Tile) := Nat.pow 3 a.w.b
def Tile.M (a : Tile) := Nat.mul a.Q a.R
def Tile.rev (a : Tile) := (a.v::a.u).reverse.drop 1
def Tile.f (a : Tile) := back a.c a.w a.rev
def Tile.last (a : Tile) := endMask a.c a.R a.f
def Tile.road (a : Tile) := route a.c a.v a.u a.last
noncomputable def Tile.first (a : Tile) := startMask a.c a.Q a.road.start
noncomputable def Tile.run (a : Tile) := reduce a.c 7 (smooth a.c a.first a.road.gates)
def Tile.shape (a : Tile) : Bool :=
  !a.u.isEmpty && Nat.beq a.w.a 1 && pathOK a.c a.v a.u && pathOK a.c a.w a.rev &&
  roomy a.c a.v a.u && Nat.ble (Nat.mul 3 a.Q) a.c.l &&
  Nat.ble (up a.c (Nat.mul 12 a.Q)) (Nat.mul 2 a.c.g) &&
  Nat.ble (Nat.mul 2 a.c.g) (Nat.mul 64 (Nat.div a.c.g 32)) &&
  keys a.Q a.R a.I && fitsBand a.c a.M
noncomputable def Tile.pair (a : Tile) (d S : ℕ) :=
  dualTest a.c a.f d S a.run.marks (trial a.c a.M a.I d S a.gifts)
noncomputable def Tile.gap (a : Tile) (d : ℕ) :=
  a.pair d (s₁ a.Q) && (Nat.beq (s₂ a.Q a.c.l) 0 || a.pair d (s₂ a.Q a.c.l))
noncomputable def Tile.good (a : Tile) :=
  a.shape && a.run.tail.isEmpty && a.gap (Nat.mul 6 a.R) && a.gap (Nat.mul 18 a.R)
end Pen
namespace Pen
open OMA.S_oeis_a373421
structure Law (a : Tile) : Prop where
  ne : a.u≠[]
  last : a.w.a = 1
  prow : pathOK a.c a.v a.u
  bur : pathOK a.c a.w a.rev
  space : roomy a.c a.v a.u
  lo : 3*a.Q ≤ a.c.l
  cap : up a.c (12*a.Q) ≤ 2*a.c.g
  grid : 2*a.c.g ≤ 64*(a.c.g/32)
  ks : keys a.Q a.R a.I
  fit : fitsBand a.c a.M
  left : a.run.tail.isEmpty
  dp : ∀ d S, (d=6*a.R ∨ d=18*a.R) → choiceS a.Q a.c.l S → a.pair d S
variable {a : Tile} {n p q k t d S : ℕ}
lemma decode (h : a.good) : Law a := by
  simp only [Tile.good,Tile.shape,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ne,w⟩,s⟩,b⟩,r⟩,l⟩,f⟩,g⟩,k⟩,h⟩,tail⟩,u⟩,v⟩ := h
  refine ⟨?_,w,s,b,r,l,f,g,k,h,tail,?_⟩
  · intro e;rw [e] at ne;contradiction
  intro d S hd hS
  have t : a.gap d := by rcases hd with rfl|rfl;exact u;exact v
  simp only [Tile.gap,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at t
  rcases hS with rfl|⟨rfl,z⟩
  · exact t.1
  · exact t.2.resolve_left z
lemma at_first (K : At n p unitL a.v k) : rootAt n p a.A 0 k := K
lemma at_last (g : Law a) (K : At n p unitL a.w k) : rootAt n p 1 a.w.b k := by
  change rootAt n p a.w.a a.w.b k at K
  rwa [g.last] at K
lemma first_lim (h : Law a) (r : Region n a.c unitL) (K : At n p unitL a.v k) :
    6*k=excess n k+1+radius n ∧ coord a.c unitL (excess n k) < 2*a.c.g := by
  obtain ⟨e,lt⟩ := bound r (pathOK.start h.prow) K
  have s : sz a.v=a.Q := by
    change 2^a.A*3^0=2^a.A
    simp
  rw [sz_unit,mul_one,s] at lt
  refine ⟨by omega,lt_of_lt_of_le ?_ h.cap⟩
  by_contra! p
  have := up_le r _ _ p
  rw [sz_unit,mul_one] at this
  omega
lemma last_eq (h : Law a) (r : Region n a.c unitL) (K : At n p unitL a.w k) :
    6*k=excess n k+1+radius n := by
  have := (bound r (pathOK.start h.bur) K).1
  omega
lemma clash (h : Law a) (r : Region n a.c unitL) (rel : relevant n)
    {f f' : Level → ℕ} (F : ∀ w, At n p unitL w (f w)) (F' : ∀ w, At n q unitL w (f' w))
    (pq : p≠q) (ord : f a.w≤f' a.w) : False := by
  obtain ⟨ux,qx⟩ := first_lim h r (F a.v)
  obtain ⟨uy,qy⟩ := first_lim h r (F' a.v)
  have ex := last_eq h r (F a.w)
  have ey := last_eq h r (F' a.w)
  let x := excess n (f a.v)
  let y := excess n (f' a.v)
  let x' := excess n (f a.w)
  let y' := excess n (f' a.w)
  let S := x+y+2*radius n
  let d := y'-x'
  have cu : choiceS a.Q a.c.l S :=
    tipSum (at_first (a:=a) (F a.v)) (at_first (a:=a) (F' a.v)) pq ux uy h.lo
      (by simpa [sz_unit] using r.lo)
  have e : y'=x'+6*a.R ∨ y'=x'+18*a.R :=
    tipGap (at_last h (F a.w)) (at_last h (F' a.w)) pq ex ey ord
  have cd : d=6*a.R ∨ d=18*a.R := by unfold d;omega
  have d0 : y'=x'+d*sz unitL := by rw [sz_unit,mul_one];unfold d;omega
  have s0 : x+y+2*radius n=S*sz unitL := by rw [sz_unit,mul_one]
  have s1 : y+x+2*radius n=S*sz unitL := by rwa [add_comm y x]
  have mx := inBack r h.bur (F a.w)
  have my := inBack r h.bur (F' a.w)
  obtain ⟨Lx,Ly⟩ := end_hit (R:=a.R) r mx my (by simpa only [sz_unit,mul_one] using e)
  have sx := route_start r F h.prow Lx
  have sy := route_start r F' h.prow Ly
  have ix := start_hit r sx sy s0 cu (qy.trans_le h.grid)
  have iy := start_hit r sy sx s1 cu (qx.trans_le h.grid)
  obtain ⟨b,hb,bt⟩ := lift_marks r F h.prow h.space h.ne Lx ix h.left
  obtain ⟨c,hc,ct⟩ := lift_marks r F' h.prow h.space h.ne Ly iy h.left
  obtain ⟨z,hz,hz'⟩ := dual_ok r (h.dp d S cd cu) hb hc bt ct mx my s0 d0 qx
  have pk : polygonal (f a.v) ≡ n [MOD a.Q] := by
    change _ ≡ _ [MOD 2^a.A]
    simpa using (at_first (a:=a) (F a.v)).2.2
  have pt : polygonal (f a.w) ≡ n [MOD a.R] :=
    (at_last h (F a.w)).2.2.of_dvd (dvd_mul_left _ _)
  have bx : x+b.d=x'+padB a.c := by
    have H := bt.flight
    rw [sz_unit,mul_one,mul_one] at H
    exact H
  have cy : y+c.d=y'+padB a.c := by
    have H := ct.flight
    rw [sz_unit,mul_one,mul_one] at H
    exact H
  change 6*f a.v=x+1+radius n at ux
  change 6*f a.w=x'+1+radius n at ex
  have co : Nat.Coprime a.Q a.R := Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)
  apply no_trial r rel co h.fit h.ks pk pt (by omega) (x:=b.d) (y:=c.d) (d:=d) (S:=S)
    (by omega) (e:=x') (by omega) (by unfold S;rw [sz_unit,mul_one] at d0;omega) hz hz'
lemma finiteTile (h : Tile.good a) (r : Region n a.c unitL) (rel : relevant n) : False := by
  obtain ⟨f,hf⟩ := roots n 0 (by decide)
  obtain ⟨g,hg⟩ := roots n 1 (by decide)
  let F : Level → ℕ := fun w => f w.a w.b
  let G : Level → ℕ := fun w => g w.a w.b
  have u : ∀ w, At n 0 unitL w (F w) := fun w => hf _ _
  have v : ∀ w, At n 1 unitL w (G w) := fun w => hg _ _
  rcases le_total (F a.w) (G a.w) with q|q
  · exact clash (decode h) r rel u v (by decide) q
  exact clash (decode h) r rel v u (by decide) q
end Pen
namespace Pen
open OMA.S_oeis_a373421
def edge (A : ℕ) := Nat.div (Nat.mul 69 (Nat.pow 2 A)) 20
def readUpper (A w : ℕ) :=
  if Nat.ble w 32 then
    Nat.add (edge A) (Nat.div (Nat.mul (Nat.sub (edge (A+1)) (edge A)) w) 32)
  else w
def invStep (Q R : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 =>
      let y := invStep Q R t
      Nat.mod (Nat.mul y (Nat.sub (Nat.add 2 Q) (Nat.mod (Nat.mul R y) Q))) Q
def pack (A l h : ℕ) (gifts : List ℕ) : Tile :=
  let Q := Nat.pow 2 A
  let c := Band.mk l h (if Nat.ble A 64 then 4096 else 8192) (Nat.mul 6 Q)
  let v := Level.mk A 0
  let u := spine c A v
  let R := Nat.pow 3 (middle v u).b
  ⟨A,c,u,Nat.mul R (invStep Q R 8),gifts⟩
noncomputable def spans (A : ℕ) : ℕ → List (List ℕ) → Bool
  | l, [] => Nat.ble (edge (A+1)) l
  | _, []::_ => false
  | l, (h::ws)::ts =>
    let u := readUpper A h
    (pack A l u ws).good && spans A u ts
def Done (a b : ℕ) : Prop := ∀ n : ℕ, relevant n → ¬ IsRepresentable n →
  edge a ≤ radius n → radius n < edge b → False
lemma rows {A n l : ℕ} (u : List (List ℕ)) (h : spans A l u)
    (r : relevant n) (bad : ¬ IsRepresentable n) (hl : l ≤ radius n)
    (hu : radius n < edge (A+1)) : False := by
  induction u generalizing l with
  | nil =>
    have := Nat.ble_eq.mp h
    omega
  | cons w u ih =>
    cases w with
    | nil => simp [spans] at h
    | cons j ws =>
      simp only [spans,Bool.and_eq_true] at h
      by_cases q : readUpper A j ≤ radius n
      · exact ih h.2 q
      apply finiteTile h.1 _ r
      have hh := r.1
      refine ⟨by omega,bad,?_,?_,?_,?_⟩
      · change 0<(if Nat.ble A 64 then 4096 else 8192)
        split <;> decide
      · change 0<6*2^A
        positivity
      · simpa only [pack,sz_unit,mul_one] using hl
      · simpa only [pack,sz_unit,mul_one] using (Nat.lt_of_not_ge q).le
lemma sheet (A : ℕ) (u : List (List ℕ)) (h : spans A (edge A) u) : Done A (A+1) :=
  fun _ r b e f => rows u h r b e f
lemma Done.glue {a b d : ℕ} (x : Done a b) (y : Done b d) : Done a d := by
  intro n r bad e f
  rcases lt_or_ge (radius n) (edge b) with h|h
  · exact x n r bad e h
  exact y n r bad h f
end Pen
namespace Pen
open OMA.S_oeis_a373421 PracticalPentagonal
structure Tone where
  S : ℕ
  dp : ℕ
  dm : ℕ
  e : ℕ
  f : ℕ
def Tone.flip (z : Tone) : Tone := ⟨z.S,z.dm,z.dp,z.f,z.e⟩
structure Pulse (z : Tone) (n V U k t : ℕ) : Prop where
  pk : 0 < k
  pt : 0 < t
  total : 6*k+6*t = z.S*V+2
  diff : 6*t+z.dm*U = 6*k+z.dp*U
  one : 24*polygonal k = 24*n+z.e*V*U
  two : 24*polygonal t = 24*n+z.f*V*U
structure Wing where
  x : ℕ
  y : ℕ
structure Sector where
  low : Wing
  high : Wing
def Within (g : Sector) (V U : ℕ) :=
  g.low.x*U ≥ g.low.y*V ∧ g.high.x*U ≤ g.high.y*V
def checkLine (w : Wing) (a b c d : ℕ) :=
  Nat.blt (a*w.x+b*w.y) (c*w.x+d*w.y)
def line (g : Sector) (a b c d : ℕ) :=
  checkLine g.low a b c d && checkLine g.high a b c d
variable {z : Tone} {n V U k t a b c d p e f : ℕ} {g : Sector}
lemma Pulse.flip (h : Pulse z n V U k t) : Pulse z.flip n V U t k :=
  ⟨h.pt,h.pk,by rw [add_comm];exact h.total,h.diff.symm,h.two,h.one⟩
lemma line_ok (hv : 0<V) (s : Within g V U) (l : line g a b c d) :
    a*V+b*U < c*V+d*U := by
  obtain ⟨hl,hh⟩ := s
  simp only [line,checkLine,Bool.and_eq_true,Nat.blt_eq] at l
  obtain ⟨l,r⟩ := l
  zify at *
  rcases le_total (b:ℤ) d with p|p
  · have u := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr p)
    by_contra! h
    linarith only [mul_le_mul_of_nonneg_left h (Int.natCast_nonneg g.low.x),mul_lt_mul_of_pos_right l hv,u]
  · have u := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr p)
    by_contra! h
    linarith only [mul_le_mul_of_nonneg_left h (Int.natCast_nonneg g.high.x),mul_lt_mul_of_pos_right r hv,u]
structure Leap where
  a : ℕ
  b : ℕ
  p : ℕ
  j : ℕ
def Leap.m (l : Leap) := 2^l.a*3^l.b
def Leap.w (l : Leap) := l.m*l.j
def Leap.h (l : Leap) := divisorSum l.a l.b
def powerCheck (l : Leap) (z : Tone) : Bool :=
  Nat.ble 1 l.a && Nat.ble 1 l.p && Nat.ble l.p l.h &&
  Nat.beq (Nat.gcd l.p 24) 1 &&
  Nat.beq (z.e%(24*l.m)) 0 && Nat.beq (z.f%l.p) 0 &&
  Nat.beq (z.S%l.p) ((12*l.w)%l.p)
def swing (l : Leap) (z : Tone) (g : Sector) : Bool :=
  let w := 12*l.w
  powerCheck l z &&
  line g (24*l.w) z.dp z.S z.dm &&
  line g (w*w) (z.e+w*z.dp) (w*z.S) (w*z.dm) &&
  line g (w*z.S) (w*z.dm) (w*w+24*l.m*l.p*l.p*l.h) (z.e+w*z.dp)
lemma square_neg {x y : ℕ} (h : x+y ≡ 0 [MOD p]) :
    x^2 ≡ y^2 [MOD p] := by
  have g : (x+y)*x ≡ (x+y)*y [MOD p] := by
    refine (h.mul_right x).trans ?_
    simpa only [zero_mul] using (h.mul_right y).symm
  rw [add_mul,add_mul,mul_comm y x,add_comm (x*y),← pow_two,← pow_two] at g
  exact Nat.ModEq.add_right_cancel' _ g
lemma score_mod (h : 24*polygonal k = 24*n+e*V*U)
    (q : p ∣ e) (cp : Nat.Coprime p 24) : polygonal k ≡ n [MOD p] := by
  apply Nat.ModEq.cancel_left_of_coprime cp
  rw [h]
  simpa only [add_zero] using
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left q V) U)).add_left (24*n)
lemma first_mod (h : 24*polygonal k = 24*n+e*V*U)
    (q : 24*f ∣ e) : polygonal k ≡ n [MOD f*V] := by
  obtain ⟨j,rfl⟩ := q
  apply Nat.ModEq.mul_left_cancel' (by decide : 24≠0)
  rw [h,show 24*f*j*V*U=24*(f*V)*(j*U) by ring]
  exact ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ (j*U))).add_left (24*n)).trans
    (by rw [add_zero])
lemma turn_mod (h : Pulse z n V U k t) (cp : Nat.Coprime p 24)
    (q : p∣z.f) (m : z.S ≡ 12*f [MOD p])
    {u : ℕ} (e1 : 0<u) (e2 : k=u+2*f*V) : polygonal u ≡ n [MOD p] := by
  have ht := h.total
  have pt := h.pt
  rw [e2] at ht
  have hs : (6*u-1)+(6*t-1) ≡ 0 [MOD p] := by
    apply Nat.ModEq.add_right_cancel' (12*f*V)
    rw [zero_add,show 6*u-1+(6*t-1)+12*f*V=z.S*V by
      rw [mul_add] at ht
      rw [show 12*f*V=6*(2*f*V) by ring];omega]
    exact m.mul_right _
  have g := square_neg hs
  rw [← squareP u e1,← squareP t pt] at g
  exact (Nat.ModEq.cancel_left_of_coprime cp (Nat.ModEq.add_right_cancel' _ g)).trans
    (score_mod h.two q cp)
variable {l : Leap}
lemma scaled_practice (hv : ∃ v, V=2^v) (ha : 1≤l.a) (hp : 1≤l.p) (hi : l.p≤l.h) :
    IsPractical (l.m*V*l.p) ∧ l.p*l.h*V ≤ sig (l.m*V*l.p) := by
  obtain ⟨v,rfl⟩ := hv
  have E : l.m*2^v=2^(l.a+v)*3^l.b := by unfold Leap.m;rw [pow_add];ring
  have D : l.h*2^v ≤ divisorSum (l.a+v) l.b := by
    rw [divisorSum_eq,← E,mul_comm l.m,mul_comm l.h,Leap.h,divisorSum_eq]
    exact sigma_mul_lower _ _ (by positivity) (by positivity)
  have he : l.p≤divisorSum (l.a+v) l.b + 1 := by
    have H := Nat.le_mul_of_pos_right l.h (by positivity : 0<2^v)
    omega
  rw [E,mul_assoc l.p]
  obtain ⟨x,y⟩ := extend (by omega : 1≤l.a+v) hp he
  exact ⟨x,le_trans (Nat.mul_le_mul_left _ D) y⟩
lemma leap_mod (h : Pulse z n V U k t) (hv : ∃ v, V=2^v)
    (cp : Nat.Coprime l.p 24) (q : 24*l.m ∣ z.e) (r : l.p∣z.f)
    (m : z.S ≡ 12*l.w [MOD l.p])
    {u : ℕ} (e1 : 0<u) (e2 : k=u+2*l.w*V) : polygonal u ≡ n [MOD l.m*V*l.p] := by
  have cp1 : Nat.Coprime l.p 2 := cp.of_dvd_right (by decide)
  have cp2 : Nat.Coprime l.p 3 := cp.of_dvd_right (by decide)
  have co : Nat.Coprime (l.m*V) l.p := by
    obtain ⟨v,rfl⟩ := hv
    exact ((cp1.pow_right _ |>.mul_right (cp2.pow_right _)).mul_right (cp1.pow_right _)).symm
  have r1 : u ≡ k [MOD 2*(l.m*V)] := by
    apply (Nat.modEq_iff_dvd' (show u≤k by omega)).mpr
    rw [e2,Nat.add_sub_cancel_left]
    exact ⟨l.j,by unfold Leap.w;ring⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul co).mp
    ⟨(shiftP r1).trans (first_mod h.one q),turn_mod h cp r m e1 e2⟩
lemma jump_equation (h : Pulse z n V U k t)
    {w u : ℕ} (hu : k=u+2*w*V) :
    24*polygonal u + (12*w*z.S*V + 12*w*z.dm*U)*V =
      24*n + (12*w*(12*w)*V+(z.e+12*w*z.dp)*U)*V := by
  have av : 12*k+z.dp*U = z.S*V+z.dm*U+2 := by linarith only [h.total,h.diff]
  have eq := h.one
  subst k
  linarith only [twiceP (u+2*w*V), twiceP u, eq,congrArg (fun x : ℕ => x*(12*w*V)) av]
lemma swing_ok (h : Pulse z n V U k t) (hv : ∃ v, V=2^v)
    (s : Within g V U) (tst : swing l z g) : IsRepresentable n := by
  have pv : 0<V := by obtain ⟨v,rfl⟩ := hv;positivity
  simp only [swing,powerCheck,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at tst
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hp⟩,hs⟩,cop⟩,q⟩,r⟩,m⟩,lo⟩,mi⟩,hi⟩ := tst
  have low := line_ok pv s lo
  have cut : 2*l.w*V < k := by linarith only [h.total,h.diff,low]
  let u := k-2*l.w*V
  have pos : 0<u := by unfold u;omega
  have eq : k=u+2*l.w*V := by unfold u;omega
  have P := leap_mod h hv cop (Nat.dvd_of_mod_eq_zero q) (Nat.dvd_of_mod_eq_zero r) m pos eq
  have M := jump_equation h eq
  obtain ⟨x,y⟩ := scaled_practice hv ha hp hs
  apply fit x P
  · linarith only [M,Nat.mul_lt_mul_of_pos_right (line_ok pv s mi) pv]
  · linarith only [M,Nat.mul_lt_mul_of_pos_right (line_ok pv s hi) pv,Nat.mul_le_mul_left (l.m*V*l.p) (y.trans (Nat.le_succ _))]
end Pen
namespace Pen
open OMA.S_oeis_a373421
def unpack (j : ℕ) : Leap :=
  ⟨j/2%512,j/1024%512,j/524288%2^96,j/524288/2^96⟩
def takeOff (z : Tone) (g : Sector) (j : ℕ) : Bool :=
  if Nat.beq (j%2) 0 then swing (unpack j) z g else swing (unpack j) z.flip g
variable {z : Tone} {n V U k t i j x y a b : ℕ} {g : Sector}
lemma takeOff_ok (h : Pulse z n V U k t) (hv : ∃ v, V=2^v)
    (s : Within g V U) (tst : takeOff z g j) : IsRepresentable n := by
  unfold takeOff at tst
  split at tst
  · exact swing_ok h hv s tst
  · exact swing_ok h.flip hv s tst
def binary := 2^180
def ternary := 3^112
def wing (i : ℕ) : Wing := ⟨10000000000*ternary,i*binary⟩
def arc (a b : ℕ) : Sector := ⟨wing a,wing b⟩
def Tone.zoom (z : Tone) (x y : ℕ) : Tone :=
  ⟨z.S*x,z.dp*y,z.dm*y,z.e*x*y,z.f*x*y⟩
def Sector.zoom (g : Sector) (x y : ℕ) : Sector :=
  ⟨⟨g.low.x*y,g.low.y*x⟩,⟨g.high.x*y,g.high.y*x⟩⟩
lemma Pulse.zoom (h : Pulse z n (x*V) (y*U) k t) : Pulse (z.zoom x y) n V U k t := by
  refine ⟨h.pk,h.pt,?_,?_,?_,?_⟩
  · simpa only [Tone.zoom,mul_assoc] using h.total
  · simpa only [Tone.zoom,mul_assoc] using h.diff
  · dsimp only [Tone.zoom];rw [h.one];ring
  · dsimp only [Tone.zoom];rw [h.two];ring
lemma Within.zoom (h : Within g (x*V) (y*U)) : Within (g.zoom x y) V U := by
  simpa only [Within,Sector.zoom,mul_assoc] using h
def fan (z : Tone) (x y b : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => false
  | a, (m,j)::w => takeOff z ((arc a m).zoom x y) j && (Nat.beq m b || fan z x y b m w)
lemma fan_ok (h : Pulse z n V U k t) (hv : ∃ v, V=2^v)
    (s : Within ((arc a b).zoom x y) V U)
    {w : List (ℕ × ℕ)} (tst : fan z x y b a w) : IsRepresentable n := by
  induction w generalizing a with
  | nil => simp only [fan,Bool.false_eq_true] at tst
  | cons v w ih =>
    obtain ⟨m,j⟩ := v
    rw [fan,Bool.and_eq_true,Bool.or_eq_true] at tst
    by_cases q : (wing m).x*y*U ≤ (wing m).y*x*V
    · exact takeOff_ok h hv (g:= (arc a m).zoom x y) ⟨s.1,q⟩ tst.1
    rcases tst.2 with e|e
    · have eq := Nat.beq_eq.mp e
      subst m;exact (q s.2).elim
    exact ih ⟨(not_le.mp q).le,s.2⟩ e
def largeGift (n z : ℕ) : Gift :=
  ⟨n,z/134217728,z/262144%512,z/512%512,z%512⟩
noncomputable def purchase (n : ℕ) : List ℕ → Bool :=
  List.rec false (fun j _ r => redeems (largeGift n j) || r)
lemma purchase_ok {w : List ℕ} (h : purchase n w) : IsRepresentable n := by
  induction w with
  | nil => contradiction
  | cons j w ih =>
    change (redeems (largeGift n j) || purchase n w) = true at h
    rcases Bool.or_eq_true_iff.mp h with e|e
    · exact redeems_ok e
    · exact ih e
noncomputable def point (z : Tone) (g : Sector) (w : List ℕ) (V U : ℕ) : Bool :=
  bif Nat.blt (g.low.x*U) (g.low.y*V) || Nat.blt (g.high.y*V) (g.high.x*U) then true else
  let c := (z.S*V+z.dm*U-z.dp*U)/2
  let q := c*c-1-z.e*V*U
  !(Nat.beq (q%24) 0) || purchase (q/24) w
lemma point_ok (h : Pulse z n V U k t) (s : Within g V U)
    {w : List ℕ} (q : point z g w V U) : IsRepresentable n := by
  have lf : Nat.blt (g.low.x*U) (g.low.y*V) = false :=
    Bool.eq_false_iff.mpr (fun x => (Nat.not_lt.mpr s.1) (Nat.blt_eq.mp x))
  have hf : Nat.blt (g.high.y*V) (g.high.x*U) = false :=
    Bool.eq_false_iff.mpr (fun x => (Nat.not_lt.mpr s.2) (Nat.blt_eq.mp x))
  have e : (z.S*V+z.dm*U-z.dp*U)/2=6*k-1 := by
    have := h.total;have := h.diff; omega
  have r : (6*k-1)*(6*k-1)-1-z.e*V*U = 24*n := by
    rw [← pow_two,← squareP k h.pk,h.one]
    omega
  simp only [point,lf,hf,Bool.or_self,Bool.cond_false,e,r,Nat.mul_mod_right,Nat.beq_refl,Bool.not_true,Bool.false_or,Nat.mul_div_cancel_left _ (by decide : 0<24)] at q
  exact purchase_ok q
noncomputable def allTo (f : ℕ → Bool) : ℕ → Bool :=
  Nat.rec true (fun i r => f i && r)
lemma allTo_ok {f : ℕ → Bool} (h : allTo f j) (p : i<j) : f i := by
  induction j with
  | zero => omega
  | succ j ih =>
    change (f j && allTo f j) = true at h
    rcases (Nat.le_of_lt_succ p).eq_or_lt with e|e
    · rw [e];exact (Bool.and_eq_true_iff.mp h).1
    exact ih (Bool.and_eq_true_iff.mp h).2 e
noncomputable def grid (z : Tone) (g : Sector) (w : List ℕ) : Bool :=
  allTo (fun i => allTo (fun j => point z g w (2^i) (3^j)) 184) 286
def border (g : Sector) (A B C D : ℕ) : Bool :=
  Nat.blt (g.low.x*3^B) (g.low.y*2^C) &&
  Nat.blt (g.high.y*2^A) (g.high.x*3^D)
lemma border_ok {A B C D : ℕ} (ac : A≤C) (bd : B≤D) (s : Within g (2^x) (3^y)) (q : border g A B C D) :
    (x<C ∧ y<D) ∨ (A≤x ∧ B≤y) := by
  simp only [border,Bool.and_eq_true,Nat.blt_eq] at q
  have m : C ≤ x → B ≤ y := by
    intro h
    by_contra! p
    have u := Nat.mul_le_mul_left g.low.y (Nat.pow_le_pow_right (by decide : 0<2) h)
    have v := Nat.mul_le_mul_left g.low.x (Nat.pow_le_pow_right (by decide : 0<3) p.le)
    exact (not_lt.mpr (u.trans (s.1.trans v))) q.1
  have r : D ≤ y → A ≤ x := by
    intro h
    by_contra! p
    have u := Nat.mul_le_mul_left g.high.x (Nat.pow_le_pow_right (by decide : 0<3) h)
    have v := Nat.mul_le_mul_left g.high.y (Nat.pow_le_pow_right (by decide : 0<2) p.le)
    exact (not_lt.mpr (u.trans (s.2.trans v))) q.2
  omega
lemma handle (h : Pulse z n (2^x) (3^y) k t)
    (s : Within (arc a b) (2^x) (3^y))
    (w : List ℕ) (u : List (ℕ × ℕ)) (q : border (arc a b) 280 175 286 184)
    (d₀ : grid z (arc a b) w) (d₁ : fan (z.zoom (2^280) (3^175)) (2^280) (3^175) b a u) :
    IsRepresentable n := by
  rcases border_ok (by decide : 280≤286) (by decide : 175≤184) s q with ⟨l,r⟩|⟨l,r⟩
  · unfold grid at d₀
    have H := allTo_ok d₀ l
    have J := allTo_ok H r
    exact point_ok h s J
  have ex : 2^x = (2^280 : ℕ)*2^(x-280) := by rw [← pow_add,Nat.add_sub_of_le l]
  have ey : 3^y = (3^175 : ℕ)*3^(y-175) := by rw [← pow_add,Nat.add_sub_of_le r]
  rw [ex,ey] at h s
  exact fan_ok h.zoom ⟨_,rfl⟩ s.zoom d₁
end Pen
namespace Pen
open OMA.S_oeis_a373421
def model1 : Tone := ⟨10*binary,0,10*ternary/81,24*binary*ternary/18,24*binary*ternary/243⟩
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 10000 in
lemma model1_ok {n x y k t : ℕ} (h : Pulse model1 n (2^x) (3^y) k t)
    (s : Within (arc 9000000000 10500000000) (2^x) (3^y)) :
    IsRepresentable n := by
  apply handle h s
    [0x4e9db5649afee0a018d8731a822b0dc36ee7cd7a43cac808e601,0x9ff179d688770fe4ad3a7b299acfe57954ba35201e4c572ec0001,0xa07ce1514e33aec0bb192d93289e017cd6176b18276d212bb0c0001,0xa101348ad7e5b98b9c4390ed5a38a61429e2e55298174126e132c0001,0x1653b5838c41be3093290ac302d6a8816023a4ba92037bf508933280007,0x12fd355ecc8843228efab5738ef8e8b7dc68d54d92115c0113873634c0005,0x878e7e8d68cd48a3e496d21ddce1c3e48c8ad32421751a9ea640348091601,0x27e983b9cd5a95226f32de8874423e8ff2b7146cfbd05dad78d6910f3840001,0x280d52b40897a63a5a37f3e631058c0d4e0e730e1db17396545e565bd3ba40001,0x282f502b8ed29d740e4dc72e2b32ee9b4bc261e110da1b625cc036a3d4593c40001,0x2bfde78c68d89638c347836133f9e8e41fa75107cefb362b95c4c97e113970e3e80005,0x3968a7e063251412c94dc8f56654729a209ed8c04132363f4b80df68005124875400000b,0x4b368166fac2a14bfd12c6df94312492430e669dc7aceed296bb582bf8f8f30b840095001,0x9febbcd499a86d2728662e731bde19b55f57b05d17a2a01964b09f38255fddba97bc3c0001,0xa0776ee878858a46d603a8c1ee1e7d11d42ae713081a08a2c53e51ccf624aa22c8ad145c0001,0xa0fc08f155116cebe7d023dabfb19b62970f6401bb5b60dd2be4d250384f7829af26ef9c7c0001,0x1301ce5a2ead0dd65f845967f9ed6c34335b20269b147442e41f9f45d8afdf7133824c3e647c0005,0x1657f3cb105c66882e0009ccf86e4cf51deb2b260576404f2c20a67b5dfbb99236c5fc4b76d4980007,0x7991f1e4bcf4a4a396f8573e16657e3e9199d3cd0718fca397023c690fb645d9939f826ef9c0098001,0x27e80a626f700a980ba4fe64b900f61cb142b4487b53e20f08a598ea969024fec4980d035aa23cd40001,0x280bec861a7204b8fdb8482446469447e6ecfbcb77bb4a3eefdfdad157957dc87f46ff04d9b2a494f40001,0x282dfc2df5c4e52643809725195fa96aeadd9daccd517224685c275f60cd910ffb7b0ebc454f3cde1d140001,0x5bfe9d14e0811990cc7ff1f70bae66e56463768a76ca3e08da31f664edaae8467214663c8468ebdad5f0d300007,0x4bed59c57bc535ef1cc81d582ac1365668f51430196ca38d11c8178c7843e52588f407b61c5a428b63bde05540005,0x47cd7b3686f8598d420b7e9c26d727cca1491f860e23e481d07f421865faab08efcc8c1f8b6b326e313cd72809ba01,0x9fe5fcc0924ce6e8efc917fa756a0f767804f733c177917483c2497da33ea41301adecc9e673942ddd9392c158c0001,0xa071f9957589a9d9c6468c6d681e57581e976150cb4f29bc43bc166cec9f2068b542c26e506a605233fdbef7c9dac0001,0xa0f6da93893c56e461dfa1f6847f77934fb45c0a5ba6cf485ef633f40f45b66e0eb9093960ffa418b20486efdedb5cc0001,0x15d35859da7dc9b8b21b875c555325ded87801e707e387f43601527e3f341e14892f2bfdaf13a76f88ecd36919805d5bc0213,0xafd8dcd60454430599a892e05acbdb82330c0dc5e2db09ddb67695cd4ac321d2c72e3e8dd7b02bbcbb1ddfde775d2785f00005,0x6b8de935a8820da7e67b9fc2404e99479d28bc85d9b157db432f6d4d1fe9dd5b4d48c3a72137ac884c5f14f6bd6ace3a809ea01,0x280a8598810199c192deba477e582d488b155e8aebd9ab17e4afeb4d0a76ba5d05ec9531a13e1ab4ebd535dfab8bc3cd8cb1e440001,0x282ca77a6d1f2f9d6914157c87985da686aff368888a481258bda704cb995d90f74a3c48c6b89e0466860ccdfa805586c737136640001,0x4bff52fe7c8713ee4e9fc171bd048029d0a09863ca43554f5ee8e78d4b35378553a1379a8f0ff7cbb12cf7b46ffa4500442c72c106840005,0x5bee06723adee295df4c4f49a115f0525bb31b5163a894a501c1be75c90e2e5e390cb2726076d2e103d859caf0f53a29eb60db97dc6ea00007,0x4462a1d9c6b44e85464268d7054d6ccd7317d2f956b910d11a757f232a8191ea73d3395b4f73953692b2a2c2f06f1ec238674ebb86f600a2401,0x9fe03998cdbc90f45009c150a7843e9b1547904a5c497ccd04a884926e0e848bb94b32338c938f225ed16391f22bb2c68cd636b052c99edc0001,0xa06c8156b5f4a84292a3ed2a39ad3217dfdd98a140446c214616a081a922727b4b8d0b51991abb884aab6c2e338a255d225a0094094004b6fc0001,0xa0f1a96ff961e661dbdc44c9bf6a1137542a028bbaab9d4e40322505be365d55b3618c691eff0aad098b625a8596cc22124619372f726f1c7f1c0001,0xb022bb5bae6399139efec3f92eff00fb8b53093c11aa222ea68e75d76fac162a75c3cbaf893b34a9554c4357bf85d7d780633c7b9ffa4c2aa87200005]
    [(9041290131,0x8000000000000000000000009ea08),(9083581240,0x800000000000000000000000b90b8),(9126104889,0x80000000000000000000000087332),(9164142753,0x800000000000000000000000a19e2),(9207005684,0x800000000000000000000000bc092),(9250105087,0x8000000000000000000000008a30c),(9288657587,0x800000000000000000000000a49bc),(9332099996,0x800000000000000000000000bf06c),(9385499412,0x8000000000000000000000008d2e6),(9439238324,0x800000000000000000000000b4cee),(9493247744,0x80000000000000000000000082f68),(9542763340,0x800000000000000000000000aa970),(9587388080,0x800000000000000000000000c5020),(9642240890,0x8000000000000000000000009329a),(9697444210,0x800000000000000000000000baca2),(9752923461,0x80000000000000000000000088f1c),(9793655075,0x800000000000000000000000b0924),(9829171936,0x800000000000000000000000bdc7c),(9885400883,0x8000000000000000000000008bef6),(9926685166,0x800000000000000000000000b38fe),(9962680806,0x800000000000000000000000c0c56),(10019669476,0x8000000000000000000000008eed0),(10077025017,0x800000000000000000000000b68d8),(10134664266,0x80000000000000000000000084b52),(10176988376,0x800000000000000000000000ac55a),(10213884592,0x800000000000000000000000b98b2),(10272302416,0x80000000000000000000000087b2c),(10315200672,0x800000000000000000000000af534),(10352594013,0x800000000000000000000000bc88c),(10411800816,0x8000000000000000000000008ab06),(10455280958,0x800000000000000000000000b250e),(10500000000,0x800000000000000000000000bf866)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
def model2 : Tone := ⟨10*binary,10*ternary/27,0,24*binary*ternary/81,24*binary*ternary/6⟩
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 10000 in
lemma model2_ok {n x y k t : ℕ} (h : Pulse model2 n (2^x) (3^y) k t)
    (s : Within (arc 3300000000 4000000000) (2^x) (3^y)) :
    IsRepresentable n := by
  apply handle h s
    [0x9ff179d688770fe4ad3a7b299acfe57954ba35201e4c572ec0001,0x10a37c0116aeceedea4327d7c60a4842bae66658e7000e59014e801,0xb0646beceead985e416c8107e3d1c9d4723d7e6d147d480243100005,0x1653b5838c41be3093290ac302d6a8816023a4ba92037bf508933280007,0x279c0c4a98fa5a5fd71c0b85c43697370beb7539ccca0647f7d53440001,0x27c3ca5579e04e73a3da499aa3ea7c33eafb2af0880e6ea0fae9c5b640001,0x27e983b9cd5a95226f32de8874423e8ff2b7146cfbd05dad78d6910f3840001,0x4173d4038812cee44a7a32b78fc9d927b0b132afbc085784a44eb84d10151801,0x280d52b40897a63a5a37f3e631058c0d4e0e730e1db17396545e565bd3ba40001,0x4c232c2565d55d29d7eb31792f178be32ec289f2b9f6d9a61b359a1703c3a40005,0x5c100d922a543219629eeaa0b25e0473500d539c112ffb43567e8bee8338abc00007,0x9e1a30872db4e7c633146b04655c829cda32ba2e0ffad54ca037bf480dacd3dc0001,0x2bfde78c68d89638c347836133f9e8e41fa75107cefb362b95c4c97e113970e3e80005,0x9ebd86bafb0d62abcd270c3fd6e17aa58dc8d16463d5c32266bf953c0fa5b2dbfc0001,0x9f58918e26f85f53be66bb4b43a2b215d040496cf56e92e452328552ad84f36c741c0001,0x9febbcd499a86d2728662e731bde19b55f57b05d17a2a01964b09f38255fddba97bc3c0001,0x109e1e40ae5c5f24490bd2811c86f71bada07831b8f825959d0709295f37b76af5be18155201,0xe4edd90d6e75c872830cb997c09bd104b202cca55f394f86399db8adf51f4a5e3b8c03458000b,0x1301ce5a2ead0dd65f845967f9ed6c34335b20269b147442e41f9f45d8afdf7133824c3e647c0005,0x279a697f06952e214f038602e151dcd4dc76894f36f29450a58e11360c7bcfafdb15fc795c940001,0x27c23cce3dea457448ab02df668b5f48b7ef2f00dbd2ed7337d08500f88430ce97a08951d7f4b40001,0x27e80a626f700a980ba4fe64b900f61cb142b4487b53e20f08a598ea969024fec4980d035aa23cd40001,0x415dc60b8140af940c18fc3a8795d9eb2d53edc0c65b5ddecf3ed113e4443a9b6e9a86f9a6c5c98158201,0x280bec861a7204b8fdb8482446469447e6ecfbcb77bb4a3eefdfdad157957dc87f46ff04d9b2a494f40001,0x59315fb6198acd52b962533f12325e131c8ff84d1e04046e119895c06beec16b72429a1d651f273b4f00007,0x2c10ccd0d06be9c524b255a5cc64db5e868e01f9772cda762ff6d48504370911ad357260c3ae186dbe5180005,0x9e13775356df72bc6065a7d67b1ef457efac98e57a16fc82fafd31fd84bb590b93c9a543c98bcecefdd2c0001,0x5bfe9d14e0811990cc7ff1f70bae66e56463768a76ca3e08da31f664edaae8467214663c8468ebdad5f0d300007,0x9eb724eec620c4937a2b28fb41890c9a232b7fcc7d8e7c5afee9011e4fa88030a7f3128a02fa5ff9253754c0001,0x9f5282b950bbc542a7a1a29129dfc1a0fa0cf4f9c5d8eab50aa1d6ba70479c58da166543ab7e53c428fdcbd6c0001,0x9fe5fcc0924ce6e8efc917fa756a0f767804f733c177917483c2497da33ea41301adecc9e673942ddd9392c158c0001,0x1098bda126ae2e9a7fb41ee3e277a653a74db5d6ddc9e1b0a04827cac1ed0bb3a4098380465ff36ff546788113015bc01,0x1306a8e46988d3b202b22fbad20199989197583ed384e2330c490de0d6591286fc4b51d4c9d6ed47c6d6bef3f4965ac0005,0x15d35859da7dc9b8b21b875c555325ded87801e707e387f43601527e3f341e14892f2bfdaf13a76f88ecd36919805d5bc0213,0x2798c5d35916c228eda26ce9aa96ff8046e2bbc9f1aa724090b6911ae37fb9637d533695d25b8d967afe195c902def5e40001,0x27c0ae72483b44f7843bd80c7797ff316df3e2eb5b0f751df407f667309ce7a41aa0a77ae15792108169dcbd87864473e040001,0x27e69041253aed219d2f78be802ff1e696092b10121a56d6194e398e9dcf9a8b6ff129a44e90ca5055822732924f1da4396240001,0x4147ac463485f38b375a8fb36f11a4819c60a564b987f78e1ee6b4aa2a50230a98cca9bb82344a9643afaec28b040960a4b015ec01,0x280a8598810199c192deba477e582d488b155e8aebd9ab17e4afeb4d0a76ba5d05ec9531a13e1ab4ebd535dfab8bc3cd8cb1e440001,0x2c24bf84e219c42dc80d61e273991131dc6ea57c86003a6d3a07b64f54c7e1d6575596bebff7bba4e602bc5cda2c0c870b86e6480005,0x5943c8df880c357335c5f6c0b6f05f58566da39577787334fc95589d5d30ef4c35c46c939a72838d245611de8792dac67ab9a556600007,0x9e0cba8673188bb78ea05771191e04c5b4856aebdde6b7878beac832f16314588e927bdb18b14aa0f1b14b7d6ed45ba4fb317a767c0001,0x4bff52fe7c8713ee4e9fc171bd048029d0a09863ca43554f5ee8e78d4b35378553a1379a8f0ff7cbb12cf7b46ffa4500442c72c106840005,0x9eb0bfb849eaf749e70cddab0582293255054f288e4caae0547a86b305cbb6fab9ffb63ba31af4817015f552bade3da8451aa1e1be9c0001,0x9f4c70a698d4b365d0fbe11400e537c5715eb4ce29bd70dd9adaf886992b095aa93864a5467d40c1880f8288320b9f316442f253eb16bc0001,0x9fe03998cdbc90f45009c150a7843e9b1547904a5c497ccd04a884926e0e848bb94b32338c938f225ed16391f22bb2c68cd636b052c99edc0001,0x10935a20f643349f231d63a57db889367e5dca3367c4fd2cca6c41d799fca49e2158630345ed751e9bbc7a615955880cbdf897025b492ef8162601,0x1706da1e9e4510c05382e7542ea393e7d3cbe04cff6842dd7f33df061bb874a45502b544cc48ba12e00aa3dd0adacf5a647580a576576a808ef80007,0xb022bb5bae6399139efec3f92eff00fb8b53093c11aa222ea68e75d76fac162a75c3cbaf893b34a9554c4357bf85d7d780633c7b9ffa4c2aa87200005,0x279721471892a48fa13b5c6e803b3a1d2c4bf578e0baf7706cfa88617bd9de32c86c8817ed795d0b6aafc4c94eef61417272d8a520addfd2ac3f340001]
    [(3308895055,0x800000000000000000000000b38ff),(3320893602,0x800000000000000000000000c0c57),(3339889825,0x8000000000000000000000008eed1),(3359008339,0x800000000000000000000000b68d9),(3378221422,0x80000000000000000000000084b53),(3392329458,0x800000000000000000000000ac55b),(3404628197,0x800000000000000000000000b98b3),(3424100805,0x80000000000000000000000087b2d),(3438400224,0x800000000000000000000000af535),(3450864671,0x800000000000000000000000bc88d),(3470600272,0x8000000000000000000000008ab07),(3485093652,0x800000000000000000000000b250f),(3497726010,0x800000000000000000000000bf867),(3517728117,0x8000000000000000000000008dae1),(3537860341,0x800000000000000000000000b54e9),(3558090664,0x80000000000000000000000083763),(3576642149,0x800000000000000000000000ab16b),(3597076545,0x800000000000000000000000c581b),(3617677600,0x800000000000000000000000a0ded),(3638344763,0x800000000000000000000000bb49d),(3662966523,0x80000000000000000000000096a6f),(3687738545,0x800000000000000000000000be477),(3712693034,0x80000000000000000000000099a49),(3737799390,0x800000000000000000000000c1451),(3763091057,0x8000000000000000000000009ca23),(3788536207,0x800000000000000000000000c442b),(3810230360,0x8000000000000000000000009f9fd),(3831989221,0x800000000000000000000000ba0ad),(3857915174,0x8000000000000000000000009567f),(3883997613,0x800000000000000000000000bd087),(3910273730,0x80000000000000000000000098659),(3936707973,0x800000000000000000000000c0061),(3963338931,0x8000000000000000000000009b633),(3990129664,0x800000000000000000000000c303b),(4000000000,0x8000000000000000000000009e60d)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
end Pen
namespace Pen
open OMA.S_oeis_a373421
variable {X Y S H D E B U V p d m : ℕ}
lemma dyadic (hv : 0<V) (cu : Nat.Coprime p U)
    (pin : (X+H*V)^2 ≡ B [MOD p*V])
    (score : X^2=B+E*V*U) (total : 2*X+d*U=S*V+m*U)
    (even : p∣H*(S+H)) :
    E+H*m ≡ H*d [MOD p] := by
  have F : (X+H*V)^2+H*d*U*V =
      B+((E+H*m)*U*V+H*(S+H)*V*V) := by
    linarith only [score,congrArg (fun a : ℕ => a*(H*V)) total]
  have z := pin.add_right (H*d*U*V)
  rw [F] at z
  have c := Nat.ModEq.add_left_cancel' B z
  have l : H*(S+H)*V*V ≡ 0 [MOD p*V] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul_right (dvd_mul_of_dvd_left even V) V)
  have f : (E+H*m)*U*V ≡ H*d*U*V [MOD p*V] := by
    have q := (l.add_left ((E+H*m)*U*V)).symm.trans c
    rwa [add_zero] at q
  exact Nat.ModEq.cancel_right_of_coprime cu (Nat.ModEq.mul_right_cancel' hv.ne' f)
lemma triadic (hu : 0<U) (cv : Nat.Coprime p V)
    (pin : X ≡ Y+m*U [MOD p*U]) (tip : Y^2 ≡ B [MOD p*U])
    (score : X^2=B+E*V*U) (total : 2*X+d*U=S*V+m*U)
    (odd : p∣m*d) :
    E ≡ m*S [MOD p] := by
  have z : X^2+(m*U)^2 ≡ B+2*X*(m*U) [MOD p*U] := by
    calc
      _ ≡ (Y+m*U)^2+(m*U)^2 [MOD p*U] := (pin.pow 2).add_right _
      _ = Y^2+2*(Y+m*U)*(m*U) := by ring
      _ ≡ B+2*X*(m*U) [MOD p*U] := tip.add ((pin.symm.mul_left 2).mul_right _)
  have h : m*d*U*U ≡ 0 [MOD p*U] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul_right (dvd_mul_of_dvd_left odd U) U)
  have F : B+2*X*(m*U)+m*d*U*U = B+m*S*V*U+(m*U)^2 := by
    linarith only [congrArg (fun a : ℕ => a*(m*U)) total]
  have k := z.add h.symm
  rw [F,add_zero,score] at k
  exact Nat.ModEq.cancel_right_of_coprime cv
    (Nat.ModEq.mul_right_cancel' hu.ne' (Nat.ModEq.add_left_cancel' B
      (Nat.ModEq.add_right_cancel' _ k)))
def dyMod := 8*binary
def trMod := 3*ternary
def area := dyMod*trMod
def projectL : ℕ := 0x469d305647b3569abbf6fe54f84ae68e9bb5056bd0120000000000000000000000000000000000000000000001
def projectR : ℕ := area+1-projectL
lemma coprime_proj : Nat.Coprime dyMod trMod := by decide +kernel
lemma validProj : keys dyMod trMod projectL := by decide +kernel
lemma dual_area : area = 24*binary*ternary := by rfl
structure Crest where
  S : ℕ
  H : ℕ
  k : ℕ
  h : ℕ
structure Dip where
  K : ℕ
  T : ℕ
  d : ℕ
  m : ℕ
  r : ℕ
  s : ℕ
  t : ℕ
def Crest.proj (a : Crest) := (a.H*projectL)%area
def Crest.pr (a : Crest) := (a.S*projectR)%area
def Dip.adjust (b : Dip) := 3*dyMod+b.d-b.m
def commonE (a : Crest) (b : Dip) := (a.proj*b.adjust+a.pr*b.m)%area
def commonF (a : Crest) (b : Dip) (e : ℕ) := e+a.S*b.d-a.S*b.m
def sound (a : Crest) (b : Dip) (e f : ℕ) : Tone := ⟨a.S,b.d,b.m,e,f⟩
variable {a : Crest} {b : Dip} {e f k t n : ℕ}
lemma blended (lo : e+a.H*b.m ≡ a.H*b.d [MOD dyMod])
    (hi : e ≡ b.m*a.S [MOD trMod])
    (ok : b.m≤3*dyMod) (hh : e<area) : commonE a b=e := by
  have tag := validProj
  simp only [keys,Bool.and_eq_true,Nat.beq_eq] at tag
  have iq : projectL ≡ 1 [MOD dyMod] := tag.1.1.1
  have ir : projectL ≡ 0 [MOD trMod] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero tag.1.1.2)
  have jq : projectR ≡ 0 [MOD dyMod] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero tag.1.2)
  have jr : projectR ≡ 1 [MOD trMod] := tag.2
  have aux1 : a.proj ≡ a.H*projectL [MOD area] := Nat.mod_mod _ _
  have aux2 : a.pr ≡ a.S*projectR [MOD area] := Nat.mod_mod _ _
  have D : e ≡ a.H*b.adjust [MOD dyMod] := by
    apply Nat.ModEq.add_right_cancel' (a.H*b.m)
    rw [← mul_add,Dip.adjust,Nat.sub_add_cancel (ok.trans (Nat.le_add_right _ _))]
    apply lo.trans
    exact (Nat.modEq_mul_modulus_add_iff (b:=3)).mpr (Nat.ModEq.refl b.d) |>.mul_left a.H
  have R : a.H*projectL*b.adjust+a.S*projectR*b.m ≡ e [MOD area] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul coprime_proj).mp
    constructor
    · apply Nat.ModEq.trans _ D.symm
      simpa only [mul_one,mul_zero,zero_mul,add_zero] using
        ((iq.mul_left a.H).mul_right b.adjust).add ((jq.mul_left a.S).mul_right b.m)
    · apply Nat.ModEq.trans _ hi.symm
      rw [mul_comm b.m a.S]
      simpa only [mul_one,mul_zero,zero_mul,zero_add] using
        ((ir.mul_left a.H).mul_right b.adjust).add ((jr.mul_left a.S).mul_right b.m)
  have G := ((aux1.mul_right b.adjust).add (aux2.mul_right b.m)).trans R
  exact Eq.trans G (Nat.mod_eq_of_lt hh)
def height (n k : ℕ) := radius n+excess n k
def lifted (n k : ℕ) := 6*k=radius n+1+excess n k
lemma lift_pos (e : lifted n k) : 0<k := by unfold lifted at e;omega
lemma height_eq (e : lifted n k) : height n k = 6*k-1 := by
  unfold height
  unfold lifted at e
  omega
lemma height_sq (l : lifted n k) : (height n k)^2 = 24*polygonal k+1 := by
  rw [height_eq l,← squareP k (lift_pos l)]
lemma overscore (l : lifted n k) {M : ℕ} (h : excess n k < M) (t : ℕ) :
    24*polygonal k ≤ 24*n+M*(height n k + height n t) := by
  have g : radius n-1+(excess n k+1)=height n k := by
    unfold height radius;omega
  have r : (height n k)^2=(radius n-1)^2+(excess n k+1)*(height n k+(radius n-1)) := by
    rw [← g];ring
  have Z := Nat.mul_le_mul (Nat.succ_le_of_lt h)
    (show height n k+(radius n-1)≤height n k+height n t by unfold height;omega)
  change (excess n k+1)*(height n k+(radius n-1)) ≤ M*(height n k+height n t) at Z
  rw [height_sq l] at r
  have z := le_rad n
  omega
lemma hasScore (l : lifted n k) (v : polygonal k ≡ n [MOD V])
    (u : polygonal k ≡ n [MOD U]) (co : Nat.Coprime V U) :
    ∃ e, 24*polygonal k = 24*n+e*V*U := by
  have x := (rad_le n).trans (Nat.pow_le_pow_left (Nat.le_add_right (radius n)
    (excess n k)) 2)
  change 24*n+1≤(height n k)^2 at x
  rw [height_sq l] at x
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (show n ≤ polygonal k by omega)).mp
    ((Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨v,u⟩).symm
  have q : polygonal k=n+V*U*j := by omega
  exact ⟨24*j,by rw [q];ring⟩
lemma Pulse.balance (h : Pulse (sound a b e f) n V U k t) (l : lifted n k) :
    2*height n k+b.d*U=a.S*V+b.m*U := by
  have r := h.total
  have q := h.diff
  simp only [sound] at r q
  rw [height_eq l];have := h.pk;omega
lemma scoreDiff (h : Pulse (sound a b e f) n V U k t) (l : lifted n k)
    (r : lifted n t) (hv : 0<V) (hu : 0<U) : f+a.S*b.m=e+a.S*b.d := by
  have d : height n t+b.m*U=height n k+b.d*U := by
    have q := h.diff
    simp only [sound] at q
    rw [height_eq r,height_eq l]
    have := h.pk;have := h.pt;omega
  have g : height n k+height n t=a.S*V := by
    have q := h.total
    simp only [sound] at q
    rw [height_eq r,height_eq l]
    have := h.pk;have := h.pt;omega
  have u := h.one;have v := h.two
  simp only [sound] at u v
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hv hu)
  have p := congrArg (fun x : ℕ => x*(height n k+height n t)) d
  have q := congrArg (fun x : ℕ => x*(b.d*U)) g
  have w := congrArg (fun x : ℕ => x*(b.m*U)) g
  linarith only [p,q,w,height_sq l,height_sq r,u,v]
end Pen
namespace Pen
open OMA.S_oeis_a373421
def crestOK (a : Crest) :=
  Nat.ble a.S (15*binary) && Nat.beq (a.H*(a.S+a.H)%dyMod) 0
def dipOK (b : Dip) :=
  Nat.ble b.s ternary && Nat.ble b.m (3*dyMod) && Nat.beq (b.m*b.d%trMod) 0
structure East (a : Crest) (n V k t : ℕ) : Prop where
  ok : crestOK a
  total : height n k + height n t = a.S*V
  first : excess n k < a.k*V
  second : excess n t < a.h*V
  ck : polygonal k ≡ n [MOD V]
  ct : polygonal t ≡ n [MOD V]
  sq : (height n k+a.H*V)^2 ≡ 24*n+1 [MOD dyMod*V]
structure West (b : Dip) (n U k t : ℕ) : Prop where
  ok : dipOK b
  low : b.K*U ≤ radius n
  high : radius n ≤ b.T*U
  diff : height n t + b.m*U = height n k + b.d*U
  left : b.r*U ≤ excess n k
  first : excess n k < b.s*U
  second : excess n t < b.t*U
  ck : polygonal k ≡ n [MOD U]
  ct : polygonal t ≡ n [MOD U]
  sq : ∃ Y, height n k ≡ Y+b.m*U [MOD trMod*U] ∧ Y^2 ≡ 24*n+1 [MOD trMod*U]
variable {n V U k t e f x y : ℕ} {a : Crest} {b : Dip} {z : Tone}
lemma scoreCap {M S : ℕ} (u : 0<U) (v : 0<V)
    (l : lifted n k) (p : 24*polygonal k=24*n+e*V*U)
    (h : excess n k < M*U) (w : height n k+height n t ≤ S*V) : e ≤ M*S := by
  have g := overscore l h t
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos v u)
  linarith only [p,g,Nat.mul_le_mul_left (M*U) w]
def feasible (a : Crest) (b : Dip) (e f : ℕ) :=
  Nat.ble e (a.S*b.s) && Nat.ble (a.S*b.m) (e+a.S*b.d) &&
  Nat.ble f (a.S*b.t) && Nat.ble e (a.k*(2*b.T+b.s+b.t)) &&
  Nat.ble f (a.h*(2*b.T+b.s+b.t))
lemma signs (l : lifted n k) (r : lifted n t)
    (g : East a n V k t) (w : West b n U k t)
    (h : Pulse (sound a b e f) n V U k t) (v : 0<V) (u : 0<U) :
    feasible a b e f ∧ e < area := by
  have z : height n k + height n t ≤ (2*b.T+b.s+b.t)*U := by
    unfold height
    linarith only [w.high,w.first,w.second]
  have x := h.one;have y := h.two
  simp only [sound] at x y
  have q := scoreCap u v l x w.first g.total.le
  have p := scoreCap u v r y w.second (by rw [add_comm];exact g.total.le)
  have x' := scoreCap v u l (e:=e) (by rwa [mul_right_comm e]) g.first z
  have y' := scoreCap v u r (e:=f) (by rwa [mul_right_comm f]) g.second
    (by rw [add_comm];exact z)
  have R := scoreDiff h l r v u
  constructor
  · simp only [feasible,Bool.and_eq_true,Nat.ble_eq]
    rw [mul_comm b.s] at q
    rw [mul_comm b.t] at p
    exact ⟨⟨⟨⟨q,by omega⟩,p⟩,x'⟩,y'⟩
  have g0 := g.ok;have w0 := w.ok
  simp only [crestOK,dipOK,Bool.and_eq_true,Nat.ble_eq] at g0 w0
  exact lt_of_le_of_lt (q.trans (Nat.mul_le_mul w0.1.1 g0.1)) (by decide +kernel)
lemma exactE (l : lifted n k) (g : East a n (2^x) k t) (w : West b n (3^y) k t)
    (h : Pulse (sound a b e f) n (2^x) (3^y) k t) (e0 : e<area) :
    commonE a b=e := by
  have g0 := g.ok;have w0 := w.ok
  simp only [crestOK,dipOK,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at g0 w0
  have score : height n k^2=24*n+1+e*2^x*3^y := by
    rw [height_sq l,h.one];dsimp only [sound];omega
  obtain ⟨Y,p,t⟩ := w.sq
  have c1 : Nat.Coprime dyMod (3^y) :=
    Nat.Coprime.pow_right _ (by decide +kernel : Nat.Coprime dyMod 3)
  have c2 : Nat.Coprime trMod (2^x) :=
    Nat.Coprime.pow_right _ (by decide +kernel : Nat.Coprime trMod 2)
  exact blended (dyadic (by positivity) c1 g.sq score (h.balance l)
    (Nat.dvd_of_mod_eq_zero g0.2)) (triadic (by positivity) c2 p t score (h.balance l)
    (Nat.dvd_of_mod_eq_zero w0.2)) w0.1.2 e0
lemma decodePulse (l : lifted n k) (r : lifted n t)
    (g : East a n (2^x) k t) (w : West b n (3^y) k t) :
    let e := commonE a b
    let f := commonF a b e
    Pulse (sound a b e f) n (2^x) (3^y) k t ∧ feasible a b e f := by
  have co : Nat.Coprime (2^x) (3^y) := Nat.Coprime.pow x y (by decide)
  obtain ⟨e,he⟩ := hasScore l g.ck w.ck co
  obtain ⟨f,hf⟩ := hasScore r g.ct w.ct co
  have u := lift_pos l;have v := lift_pos r
  have y1 := g.total;have y2 := w.diff
  rw [height_eq l,height_eq r] at y1 y2
  have h : Pulse (sound a b e f) n (2^x) (3^y) k t :=
    ⟨u,v,by dsimp only [sound];omega,by dsimp only [sound];omega,he,hf⟩
  obtain ⟨a1,a2⟩ := signs l r g w h (by positivity) (by positivity)
  have ae := exactE l g w h a2
  have af : commonF a b e=f := by
    unfold commonF
    rw [← scoreDiff h l r (by positivity) (by positivity),Nat.add_sub_cancel]
  dsimp only
  rw [ae,af]
  exact ⟨h,a1⟩
def atlas : List (List ℕ) :=
  [[0x8000000000000000000000028214c,0x280000000000000000000000681d4a,0x280000000000000000000000681d4b],[0x80000000000000000000000281d4d,0x8000000000000000000000038214a,0x1180000000000000000000003882140,0x1e8000000000000000000000608b4c8,0x708000000000000000000001778213d,0xf78000000000000000000001dc81d3d,0x20c5cb1ff7d80000000000004910e41948281cfb],[0x80000000000000000000000281d4e,0x10000000000000000000000038a8dc,0x180000000000000000000003886d02,0x380000000000000000000001282144,0x580000000000000000000001e82541,0x680000000000000000000004b8253d,0x2f80000000000000000000006081d42,0x438000000000000000000002ca81d3e,0xc93bf15980000000000000063b6468a681d0b],[0x80000000000000000000000281d4c,0x8000000000000000000000038214b,0x800000000000000000000003894ec,0x280000000000000000000000881d48,0x580000000000000000000000982144,0x47d2d580000000000000000089012a81d20],[0x80000000000000000000000381d4d,0x280000000000000000000000884d22,0x480000000000000000000003886904],[0x8000000000000000000000028214a,0x280000000000000000000000881d48,0x280000000000000000000000882543],[0x80000000000000000000000281d4f,0x80000000000000000000000382146,0x380000000000000000000001282145,0x680000000000000000000001281d47,0xd800000000000000000000038884ee,0x2f80000000000000000000006084124,0x438000000000000000000002ca81d3f],[0x180000000000000000000000682545,0x780000000000000000000008381d40],[0x80000000000000000000000381d4b,0x8000000000000000000000038214b,0x100000000000000000000000381d4a,0x180000000000000000000000682545,0x280000000000000000000000681d4a,0x380000000000000000000000b82d3a,0xc38000000000000000000004528a0d4,0x139c38000000000000000000263d081d2c,0x2e3e6fda8000000000000000f5af74258210c],[0x80000000000000000000000281d4d,0x80000000000000000000000b82144,0x580000000000000000000000982145,0x980000000000000000000004582140,0x418000000000000000000000e68213a,0x47d2d580000000000000000089012a81d21],[0x8000000000000000000000028214b,0x80000000000000000000000381d4a,0x2000000000000000000000006890ee,0x780000000000000000000000f81d47,0x4e500000000000000000000164988cdc,0x3d0280000000000000000000b40e8212e],[0x80000000000000000000000f81d48,0x1000000000000000000000003890ee,0x580000000000000000000001482142,0x1280000000000000000000004581d42,0x1280000000000000000000010e81d3e,0x220000000000000000000000608a0d8,0x338800000000000000000000cd481d36,0xe5516d80000000000000000633217282116,0x3fd1a75b7f1a755ce5e48000d845b030a6f80bc18e1b820ad],[0x480000000000000000000003886904,0x980000000000000000000001781d46,0x980000000000000000000012082538,0x1180000000000000000000006081d42],[0x80000000000000000000000281d4c,0x180000000000000000000000682542,0x1300000000000000000000003889cde,0x3d48000000000000000000012d881d36],[0x800000000000000000000003894ea,0x380000000000000000000001e81d49,0x480000000000000000000001582541,0xc8000000000000000000000698253a,0x3380000000000000000000006381d40,0x293b9a980000000000000000855d35681d18],[0x8000000000000000000000028214c,0x1380000000000000000000004581d44],[0x80000000000000000000000381d4b,0x80000000000000000000000381d4d,0x80000000000000000000000581d4a,0x80000000000000000000000681d4b,0x180000000000000000000000682542,0x980000000000000000000002481d44,0x1580000000000000000000004584522,0x158000000000000000000000788253d],[0x180000000000000000000000381d4b,0x680000000000000000000002982140,0x980000000000000000000002981d42,0x980000000000000000000003884128,0xa80000000000000000000004581d42,0x4ee80000000000000000000119982135],[0x8000000000000000000000028214b,0x80000000000000000000000384d24,0x100000000000000000000000381d4a,0x180000000000000000000000281d4c,0x180000000000000000000000382545,0x480000000000000000000000f82145,0x780000000000000000000001581d44,0x2f80000000000000000000006084124],[0x1800000000000000000000003890ee,0x28000000000000000000000388253a,0x500000000000000000000004582d34],[0x280000000000000000000002781d4a,0x2280000000000000000000009981d42],[0x80000000000000000000000281d4e,0x180000000000000000000000581d48,0x328000000000000000000000838253b,0x1f3548000000000000000000959fd82d1e],[0x180000000000000000000000581d49,0x280000000000000000000000581d4b,0x280000000000000000000000b82540,0x380000000000000000000000582941,0x1380000000000000000000004582142,0x2a8000000000000000000000998213d],[0x8000000000000000000000028214b,0x480000000000000000000000f84d20,0x480000000000000000000001581d49,0x480000000000000000000006081d46,0x88000000000000000000000568253d,0x2880000000000000000000013b81d43],[0x80000000000000000000000381d4c,0x180000000000000000000000382148,0x180000000000000000000000581d4a,0x280000000000000000000000681d4b,0x280000000000000000000000b82540,0x108000000000000000000000458a8d4,0x2e3e6fda8000000000000000f5af74258210d],[0x80000000000000000000000281d4d,0x80000000000000000000000381d4d,0x3d80000000000000000000025181d3c],[0x80000000000000000000000281d4c,0x80000000000000000000000281d4e,0x280000000000000000000000b82146,0x580000000000000000000002481d46,0x1180000000000000000000003f82141,0xde80000000000000000000067182136],[0x180000000000000000000000682544,0x480000000000000000000000b82541,0x418000000000000000000000e68213b,0x6880000000000000000000035c82536,0x415f8000000000000000000263d08212a,0x3c880c6a80000000000000041d5ca61281d0b],[0x80000000000000000000000281d4c,0x80000000000000000000000281d4e,0x80000000000000000000000581d4b,0x380000000000000000000000881d4a,0x380000000000000000000000981d4a,0x1480000000000000000000006084124,0x3380000000000000000000006381d42,0x708000000000000000000001778213c,0xf78000000000000000000001dc81d3c,0x20c5cb1ff7d80000000000004910e41948281cfa,0x2327531817c744800000000087b906e2e866bb81ce0],[0x80000000000000000000000381d4c,0x3a8000000000000000000001288213c,0x4a7511fa99c3db57c895b2827f8fc576cd9a47a8b12c4f8487c],[0x80000000000000000000000381d4b,0x180000000000000000000000682544,0x3d0280000000000000000000b40e8212f,0x116bd80000000000000000001d03d81d2d],[0x80000000000000000000000281d4e,0x8000000000000000000000028214a,0x8000000000000000000000028214b,0x780000000000000000000000f81d46,0x138000000000000000000000388b0cc,0x3b80000000000000000000008381d41,0x161f8000000000000000000263d081d30,0x2a4d08000000000000000000959fd884d6,0xb5df380000000000000000016c1f381d27],[0x1080000000000000000000002c82143,0x1300000000000000000000003889cde,0x28b1a028000000000000000067674ae81d19],[0x80000000000000000000000381d4a,0x80000000000000000000000381d4c,0x100000000000000000000001481d4c,0x280000000000000000000000f82147,0x580000000000000000000001482143,0x980000000000000000000000f82541,0xe80000000000000000000004581d44,0x158000000000000000000000788253c,0x6680000000000000000000010e8213d,0x338800000000000000000000cd481d37,0xe5516d80000000000000000633217282117],[0x80000000000000000000001581d4c,0x180000000000000000000000581d48,0x780000000000000000000001481d47,0x98000000000000000000000388412a,0xf80000000000000000000004581d42,0xa9d18000000000000000000263d082922],[0x80000000000000000000000381d4c,0x80000000000000000000000582146,0x180000000000000000000000281d4c,0x180000000000000000000000381d4d,0x180000000000000000000000581d48,0x180000000000000000000000882542,0x280000000000000000000000581d4a,0x380000000000000000000000b85d14,0x880000000000000000000003881d46,0x2a8000000000000000000000998213c],[0x80000000000000000000000281d4b,0x80000000000000000000000281d4c,0x80000000000000000000000381d4c,0x980000000000000000000001781d47,0x2880000000000000000000012082d33],[0x80000000000000000000000382148,0x80000000000000000000000581d4a,0x1e80000000000000000000004a81d42,0xc68000000000000000000002e581d3b,0x1bc8000000000000000000004fb82534,0x33d800000000000000000000a588292f,0xa66780000000000000000007735481d2c,0xdf389447f21bd3c831ad80028185725c801baf932a52820a8],[0x80000000000000000000000281d4d,0x8000000000000000000000028214a,0x800000000000000000000003894ec,0xa800000000000000000000045884ee,0x138000000000000000000000388b0cc,0x42bf680000000000000000012408b81d27,0xb5df380000000000000000016c1f381d26],[0x80000000000000000000000281d4d,0x180000000000000000000000682543,0x98000000000000000000000388412a,0xf80000000000000000000004581d42,0x1aa83a38ec800000000000005e902c89a582cf6],[0x8000000000000000000000028214b,0xc68000000000000000000002e581d3a],[0x180000000000000000000000682545,0x180000000000000000000000881d4c,0x19e80000000000000000000067182136,0x17277848000000000000000040f1f7b81d1b],[0x118000000000000000000000388213e,0x2b80000000000000000000006982939,0x293b9a980000000000000000855d35681d19],[0x80000000000000000000000381d4a,0x180000000000000000000000b81d48,0x3c8000000000000000000000f58253a,0x5e80000000000000000000011d8213a,0x88bda0800000000000000000f4005f81d1e],[0x180000000000000000000000582145,0xb8000000000000000000000448253a,0x4d8000000000000000000000d78213d,0xfc800000000000000000000bcf82134,0x1f5800000000000000000000ce781d37],[0x8000000000000000000000028214a,0x80000000000000000000000382146,0x1800000000000000000000003890ee,0x15b800000000000000000000b1e82134],[0x80000000000000000000000381d4b,0x3c8000000000000000000000f58253b,0x53d780000000000000000000cd5b81d2e,0xadf9f800000000000000000486ba082120,0x88bda0800000000000000000f4005f81d1f],[0x80000000000000000000000381d4a,0x100000000000000000000001e81d4b,0x280000000000000000000000882146,0x228000000000000000000000608213e,0x9c5800000000000000000001fa082d28],[0x80000000000000000000000381d4a,0x80000000000000000000000381d4e,0x8000000000000000000000038214a,0x80000000000000000000000581d4b,0x180000000000000000000000682543,0x200000000000000000000000684d24,0x580000000000000000000003881d44,0x980000000000000000000002481d45,0x980000000000000000000003882140],[0x80000000000000000000000281d4e,0x8000000000000000000000028214a,0x1e80000000000000000000004482939,0x7280000000000000000000014a8213a,0x540800000000000000000000bcf82531,0x8b8dbc88000000000000000226d333781d14],[0x80000000000000000000000b82144,0xd0000000000000000000000388511c,0x1e8000000000000000000000608213e],[0x800000000000000000000002880fc,0x80000000000000000000000581d4a,0x680000000000000000000002982141,0x980000000000000000000002981d43,0xa80000000000000000000001a81d46,0x1280000000000000000000006f81d42],[0x80000000000000000000000281d4e,0x8000000000000000000000028214a,0x80000000000000000000000381d4a,0x80000000000000000000000382148,0x80000000000000000000000581d48,0x80000000000000000000000582146,0x180000000000000000000000882146,0x1e00000000000000000000006084124,0xde80000000000000000000067182138,0x10e80000000000000000000067182136,0x15b800000000000000000000b1e82135],[0x80000000000000000000000281d4e,0x100000000000000000000000881d4e,0x180000000000000000000000981d4a,0x280000000000000000000000884d22,0x280000000000000000000000886112,0xd80000000000000000000003381d45,0x1352b06063930b3a5d648000503a10742ab3e5310e1b81cb3],[0x80000000000000000000000281d4c,0x8000000000000000000000028214b,0x180000000000000000000000281d4c,0x180000000000000000000000682544,0x500000000000000000000008c81d46,0x1080000000000000000000004581d42],[0x3d8000000000000000000001208a0d8,0x53d780000000000000000000cd5b81d2f],[0x580000000000000000000001e82540,0x680000000000000000000004b8253c,0x7f28000000000000000000016498292e,0x3486ba0800000000000000023d942e1848f0,0x73b14e180000000000000000fcb251e81d17,0xc93bf15980000000000000063b6468a681d0a],[0x280000000000000000000000882542,0x1480000000000000000000003882938],[0x80000000000000000000000381d4a,0x80000000000000000000000381d4b,0x80000000000000000000000382148,0x180000000000000000000000282148,0x180000000000000000000000682544,0x280000000000000000000000882147,0x26080000000000000000000073e82532],[0x80000000000000000000000381d4a,0x80000000000000000000000e81d4b,0x100000000000000000000000384d24,0x280000000000000000000000881d48,0x380000000000000000000000981d4a,0x880000000000000000000003881d44,0x1580000000000000000000006382141,0x3fd1a75b7f1a755ce5e48000d845b030a6f80bc18e1b820ac],[0x80000000000000000000000881d4c,0x280000000000000000000002781d4b,0x380000000000000000000001e81d48,0x480000000000000000000001582540,0x2280000000000000000000009981d43],[0x8000000000000000000000038214b,0x1000000000000000000000003890ee,0x480000000000000000000000f81d46,0x580000000000000000000003881d44,0x980000000000000000000003882141,0x980000000000000000000003884128,0x15800000000000000000000060880f4,0x4ee80000000000000000000119982134],[0x8000000000000000000000028214a,0x80000000000000000000000381d4b,0x80000000000000000000000381d4d,0x138000000000000000000000388b0ce,0x1b8000000000000000000000a88213e,0x2c8000000000000000000000a582539,0x3ae80000000000000000000067181d3a],[0x80000000000000000000000281d4f,0x8000000000000000000000028214a,0x180000000000000000000000581d49,0x480000000000000000000001581d48,0x88000000000000000000000568253c,0x2880000000000000000000013b81d42,0x3b00000000000000000000006084124,0x57168000000000000000000176828212c],[0x80000000000000000000000281d4f,0x80000000000000000000003681d45,0x680000000000000000000003881d46,0x1180000000000000000000003f82140,0x1300000000000000000000003889ce0,0x8b8dbc88000000000000000226d333781d15],[0x80000000000000000000000281d4f,0x280000000000000000000000681d4b],[0x80000000000000000000000281d4c,0x8000000000000000000000028214a,0x800000000000000000000003894ec,0x80000000000000000000000981d4c,0x180000000000000000000000881d48,0x280000000000000000000002c81d44,0x28b1a028000000000000000067674ae81d18],[0x80000000000000000000000281d4e,0x180000000000000000000000381d4c,0x880000000000000000000003881d46,0x1ce80000000000000000000067182136],[0x80000000000000000000000281d4c,0x80000000000000000000000881d4e,0x180000000000000000000000283936,0x200000000000000000000000681d4a,0x42bf680000000000000000012408b81d26,0x14b64cc0751c678000000000337c6d3c6e896b81ce3],[0x80000000000000000000000582148,0x180000000000000000000000682544,0x580000000000000000000006081d40,0x17277848000000000000000040f1f7b81d1a],[0x80000000000000000000000581d4b,0x80000000000000000000000582544,0xa80000000000000000000001a81d47,0x1280000000000000000000006f81d43,0x4d8000000000000000000000d78213c,0x1f5800000000000000000000ce781d36],[0x80000000000000000000000382146,0x100000000000000000000000384d24,0x100000000000000000000001e81d4a,0x68000000000000000000000458b8c6,0x6f80000000000000000000019a8451e,0xa68000000000000000000004a482138,0x19d80000000000000000000089381d37],[0x80000000000000000000000285124,0x800000000000000000000003890ee,0x80000000000000000000000881d49,0x180000000000000000000000581d4b,0xa80000000000000000000001a81d45,0x2c80000000000000000000006089cdc],[0x8000000000000000000000028214b,0x280000000000000000000000582543,0x280000000000000000000000582d3d,0x480000000000000000000002181d48,0xa80000000000000000000001e82144,0xd80000000000000000000003381d44,0x138000000000000000000000608213c,0x21e8800000000000000000003c4581d32,0x1352b06063930b3a5d648000503a10742ab3e5310e1b81cb2],[0x5800000000000000000000038888ee,0x6080000000000000000000015582934,0x73b14e180000000000000000fcb251e81d16],[0x8000000000000000000000028214a,0x8000000000000000000000038214b,0x80000000000000000000000e81d4a,0x880000000000000000000003881d44,0x1580000000000000000000006382140,0x3d80000000000000000000025181d3d,0x92680000000000000000000236a82132],[0x80000000000000000000000281d4f,0x800000000000000000000002894ee,0x80000000000000000000000381d4a,0x80000000000000000000000381d4c,0x80000000000000000000000b81d4c,0x10000000000000000000000388acd0,0x1180000000000000000000006082140,0x2c8000000000000000000000a582538],[0x80000000000000000000000281d4e,0x280000000000000000000000681d4a,0x280000000000000000000000982144,0x580000000000000000000001581d47,0x2f3480000000000000000000accb81d31,0x1fb548000000000000000000959fd82d1e],[0x80000000000000000000000582940,0x80000000000000000000000681d4f,0x80000000000000000000000881d4f,0x8000000000000000000000088a8da,0x280000000000000000000000b82147,0x580000000000000000000002481d47,0xba878000000000000000000263d082524,0x14b64cc0751c678000000000337c6d3c6e896b81ce2],[0x80000000000000000000000281d4e,0x180000000000000000000000682545,0x480000000000000000000004581d44,0x1e78890da8000000000000005a0ad772682108],[0x80000000000000000000000281d4c,0x80000000000000000000000381d4e,0x5800000000000000000000038888ee,0x780000000000000000000001781d45,0x64280800000000000000000125ec481d27],[0x8000000000000000000000028214a,0x180000000000000000000000682545,0x580000000000000000000001581d46,0x6880000000000000000000035c82537],[0x780000000000000000000001781d44,0x7780000000000000000000045e82136,0x8380000000000000000000036c82534,0x64280800000000000000000125ec481d26,0x10e99c9608000000000000001e2a359ed81d0c]]
def sameTone (z z' : Tone) :=
  Nat.beq z.S z'.S && Nat.beq (z.dp+z'.dm) (z'.dp+z.dm) &&
  Nat.beq z.e z'.e && Nat.beq z.f z'.f
lemma Pulse.transport {z' : Tone} (h : Pulse z n V U k t) (eq : sameTone z z') :
    Pulse z' n V U k t := by
  simp only [sameTone,Bool.and_eq_true,Nat.beq_eq] at eq
  refine ⟨h.pk,h.pt,?_,?_,?_,?_⟩
  · rw [← eq.1.1.1];exact h.total
  · linarith only [h.diff,congrArg (fun x : ℕ => x*U) eq.1.1.2]
  · rw [← eq.1.2];exact h.one
  · rw [← eq.2];exact h.two
def squeeze (a : Crest) (b : Dip) (i j : ℕ) :=
  Nat.ble 1 a.S &&
  Nat.ble ((wing i).y*(2*(b.T+b.s)+b.d)) ((wing i).x*a.S+(wing i).y*b.m) &&
  Nat.ble ((wing j).x*a.S+(wing j).y*b.m) ((wing j).y*(2*(b.K+b.r)+b.d))
lemma squeezed {i j : ℕ} (g : East a n V k t) (w : West b n U k t)
    (z : squeeze a b i j) : Within (arc i j) V U := by
  simp only [squeeze,Bool.and_eq_true,Nat.ble_eq] at z
  have bal : a.S*V+b.m*U = 2*height n k+b.d*U := by linarith only [g.total,w.diff]
  have hi : a.S*V+b.m*U ≤ (2*(b.T+b.s)+b.d)*U := by
    unfold height at bal
    linarith only [bal,w.high,w.first]
  have lo : (2*(b.K+b.r)+b.d)*U ≤ a.S*V+b.m*U := by
    unfold height at bal
    linarith only [bal,w.low,w.left]
  dsimp only [Within,arc]
  constructor
  · apply Nat.le_of_mul_le_mul_left _ z.1.1
    linarith only [Nat.mul_le_mul_right U z.1.2,Nat.mul_le_mul_left (wing i).y hi]
  · apply Nat.le_of_mul_le_mul_left _ z.1.1
    linarith only [Nat.mul_le_mul_right U z.2,Nat.mul_le_mul_left (wing j).y lo]
def wide := arc 2390000000 14380000000
noncomputable def seek (z : Tone) : List ℕ → Bool :=
  List.rec false (fun j _ r => takeOff z wide j || r)
lemma seek_ok {u : List ℕ} (h : Pulse z n (2^x) U k t) (s : Within wide (2^x) U)
    (r : seek z u) : IsRepresentable n := by
  induction u with
  | nil => contradiction
  | cons j u ih =>
    change (takeOff z wide j || seek z u)=true at r
    rcases Bool.or_eq_true_iff.mp r with q|q
    · exact takeOff_ok h ⟨_,rfl⟩ s q
    · exact ih q
def answers (z : Tone) := atlas.getD ((z.e+z.f)%83) []
noncomputable def resolve (a : Crest) (b : Dip) (z : Tone) :=
  (sameTone z model1 && squeeze a b 9000000000 10500000000) ||
  (sameTone z model2 && squeeze a b 3300000000 4000000000) ||
  seek z (answers z)
noncomputable def bridge (a : Crest) (b : Dip) :=
  let e := commonE a b
  let f := commonF a b e
  bif feasible a b e f then resolve a b (sound a b e f) else true
lemma bridge_ok (g : East a n (2^x) k t) (w : West b n (3^y) k t) (l : lifted n k)
    (r : lifted n t) (s : Within wide (2^x) (3^y)) (q : bridge a b) :
    IsRepresentable n := by
  obtain ⟨h,u⟩ := decodePulse l r g w
  simp only [bridge,u,Bool.cond_true,resolve,Bool.or_eq_true,Bool.and_eq_true] at q
  rcases q with (⟨q1,q2⟩|⟨q1,q2⟩)|q
  · exact model1_ok (h.transport q1) (squeezed g w q2)
  · exact model2_ok (h.transport q1) (squeezed g w q2)
  · exact seek_ok h s q
end Pen
namespace Pen
open OMA.S_oeis_a373421
def width : ℕ → ℕ → ℕ
  | 0, m => bif Nat.beq m 0 then 0 else 1
  | t+1,m =>
    let w := Nat.shiftLeft 1 t
    let u := Nat.shiftRight m w
    bif Nat.beq u 0 then width t m else Nat.add w (width t u)
structure Stripe where
  d : ℕ
  mask : ℕ
  lo : ℕ
  hi : ℕ
def crop (c : Band) (d m : ℕ) : Stripe :=
  let first := Nat.sub (width 16 (Nat.xor m (Nat.sub m 1))) 1
  let lim := width 16 m
  ⟨d,m,first*c.d/c.g,(lim*c.d+c.g-1)/c.g⟩
def encloses (c : Band) (m l h : ℕ) :=
  Nat.beq (Nat.land m (ones (up c l))) 0 && Nat.ble m (ones (dn c h))
def stripeOK (c : Band) (a : Stripe) :=
  Nat.ble a.hi c.l && Nat.ble a.d (Nat.mul 2 (padB c)) && encloses c a.mask a.lo a.hi
noncomputable def mark (c : Band) : List Rail → List Stripe :=
  List.rec [] fun a _ t =>
    bif Nat.beq a.l 0 || Nat.beq a.h 0 then t else crop c a.d a.h :: t
noncomputable def confirm {α : Type} (f : α → Bool) : List α → Bool :=
  List.rec true fun a _ r => f a && r
structure Frame where
  c : Band
  v : Level
  u : List Level
  extra : List Level
def Frame.w (a : Frame) : Level := middle a.v a.u
def Frame.z (a : Frame) := back a.c a.w a.extra
def Frame.path (a : Frame) := route a.c a.v a.u a.z
def Frame.seed (a : Frame) := a.path.start
noncomputable def Frame.walk (a : Frame) (m : ℕ) :=
  reduce a.c 7 (smooth a.c m a.path.gates)
noncomputable def Frame.lines (a : Frame) (m : ℕ) :=
  mark a.c (a.walk m).marks
noncomputable def Frame.checked (a : Frame) (m : ℕ) :=
  !a.u.isEmpty && pathOK a.c a.v a.u && pathOK a.c a.w a.extra &&
  roomy a.c a.v a.u && (a.walk m).tail.isEmpty && confirm (stripeOK a.c) (a.lines m)
def uplink (c : Band) (v : Level) : Level :=
  let w := Level.mk (Nat.add v.a 1) (Nat.sub v.b 1)
  if OK c w then w else Level.mk (Nat.add v.a 2) (Nat.sub v.b 1)
def climb (c : Band) : ℕ → Level → List Level
  | 0, _ => []
  | t+1, v =>
    let w := uplink c v
    w::climb c t w
def pEdge (i : ℕ) := (69*binary/20)*(32+i)/32
def uEdge (i : ℕ) := (24*ternary/5)*(20+2*i)/20
def front (i : ℕ) : Frame :=
  let c : Band := ⟨pEdge i,pEdge (i+1),16384,6*binary⟩
  let v : Level := ⟨180,0⟩
  let u := spine c 54 v
  ⟨c,v,u,spine c 56 (middle v u)⟩
def rear (i : ℕ) : Frame :=
  let c : Band := ⟨uEdge i,uEdge (i+1),16384,6*ternary⟩
  let v : Level := ⟨1,112⟩
  let u := climb c 41 v
  ⟨c,v,u,climb c 56 (middle v u)⟩
noncomputable def masksP (a : Frame) :=
  let x := a.seed
  Nat.land x (Nat.lor (mirrors a.c (8*binary) x)
    (Nat.lor (mirrors a.c (16*binary) x) (mirrors a.c (20*binary) x)))
def masksU (a : Frame) := Nat.land a.seed (endMask a.c ternary a.seed)
def crestAt (c : Band) (a b : Stripe) (S : ℕ) : List Crest :=
  let t := S+a.d+b.d-96*binary
  bif Nat.ble (2*c.l+a.lo+b.lo) t && Nat.ble t (2*c.h+a.hi+b.hi) then
    [⟨t,96*binary-a.d,a.hi,b.hi⟩] else []
def steeps (c : Band) (a b : Stripe) :=
  crestAt c a b (8*binary) ++ crestAt c a b (16*binary) ++ crestAt c a b (20*binary)
structure Basin where
  data : Dip
  mask : ℕ
def dipAt (c : Band) (a b : Stripe) (d : ℕ) : List Basin :=
  let p := d+b.d
  let m := Nat.land a.mask (move c a.d p b.mask)
  bif Nat.beq m 0 then [] else
    let q := crop c 0 m
    [⟨⟨c.l,c.h,p,a.d,q.lo,q.hi,b.hi⟩,m⟩]
def pools (c : Band) (a b : Stripe) :=
  dipAt c a b (6*ternary) ++ dipAt c a b (18*ternary)
noncomputable def ridges (a : Frame) :=
  let u := a.lines (masksP a)
  u.flatMap (fun x => u.flatMap (steeps a.c x))
noncomputable def lakes (a : Frame) :=
  let u := a.lines (masksU a)
  u.flatMap (fun x => u.flatMap (pools a.c x))
def basinOK (c : Band) (x : Basin) := dipOK x.data && encloses c x.mask x.data.r x.data.s
noncomputable def eastOK (i : ℕ) :=
  let a := front i
  a.checked (masksP a) && Nat.beq a.w.b 54 &&
  Nat.ble (3*binary) a.c.l && confirm crestOK (ridges a)
noncomputable def westOK (i : ℕ) :=
  let a := rear i
  a.checked (masksU a) && Nat.ble 54 a.w.b &&
  Nat.ble (4*(2^64*3^a.w.b)) a.c.l &&
  confirm (basinOK a.c) (lakes a)
end Pen
namespace Pen
open OMA.S_oeis_a373421
lemma confirm_ok {α : Type} {f : α → Bool} {u : List α} {x : α}
    (h : confirm f u) (p : x∈u) : f x := by
  induction u with
  | nil => contradiction
  | cons y u ih =>
    change (f y && confirm f u)=true at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp p with rfl|e
    · exact h.1
    exact ih h.2 e
variable {c : Band} {r : Level} {n p x y i j k t m s : ℕ}
lemma enclosed {l h : ℕ} (R : Region n c r)
    (q : encloses c m l h) (e : hit m (coord c r x)) :
    l*sz r ≤ x ∧ x < h*sz r := by
  simp only [encloses,Bool.and_eq_true,Nat.ble_eq] at q
  refine ⟨up_le R _ _ ?_,ls_dn R _ _ (below e q.2)⟩
  by_contra! h
  have g := hit_ne (hit_and.mpr ⟨e,hit_ones h⟩)
  rw [g] at q
  exact Bool.false_ne_true q.1
lemma mark_mem {a : Rail} {u : List Rail} (ha : a∈u) (e : Track c r a x y) :
    crop c a.d a.h ∈ mark c u := by
  induction u with
  | nil => contradiction
  | cons b u ih =>
    change _ ∈ (bif Nat.beq b.l 0 || Nat.beq b.h 0 then mark c u
      else crop c b.d b.h :: mark c u)
    rcases List.mem_cons.mp ha with rfl|t
    · rw [hit_ne e.src,hit_ne e.dst]
      exact List.mem_cons_self
    · cases (Nat.beq b.l 0 || Nat.beq b.h 0)
      · exact List.mem_cons_of_mem _ (ih t)
      · exact ih t
structure Rule (a : Frame) (m : ℕ) : Prop where
  ne : a.u ≠ []
  path : pathOK a.c a.v a.u
  extra : pathOK a.c a.w a.extra
  space : roomy a.c a.v a.u
  done : (a.walk m).tail.isEmpty
  bounds : confirm (stripeOK a.c) (a.lines m)
variable {a : Frame} {f : Level → ℕ}
lemma rule (h : a.checked m) : Rule a m := by
  simp only [Frame.checked,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨l,p⟩,q⟩,s⟩,d⟩,b⟩ := h
  refine ⟨?_,p,q,s,d,b⟩
  intro u;rw [u] at l;contradiction
structure Land (a : Frame) (r : Level) (n m k t : ℕ) (u : Stripe) : Prop where
  entry : u∈a.lines m
  left : lifted n k
  right : lifted n t
  small : excess n t < radius n
  lo : u.lo*sz r ≤ excess n t
  hi : excess n t < u.hi*sz r
  dist : u.d ≤ 2*padB a.c
  eq : height n k+u.d*sz r = height n t+padB a.c*sz r
  alive : hit u.mask (coord a.c r (excess n t))
lemma seed_hit (R : Region n a.c r) (q : Rule a m)
    (F : ∀ v, At n p r v (f v)) :
    hit a.seed (coord a.c r (excess n (f a.v))) :=
  route_start R F q.path (inBack R q.extra (F a.w))
lemma land (R : Region n a.c r) (q : Rule a m) (F : ∀ v, At n p r v (f v))
    (h : hit m (coord a.c r (excess n (f a.v)))) :
    ∃ u, Land a r n m (f a.v) (f a.w) u := by
  obtain ⟨b,hb,e⟩ := lift_marks R F q.path q.space q.ne
    (inBack R q.extra (F a.w)) h q.done
  let u := crop a.c b.d b.h
  have hi : u∈a.lines m := mark_mem hb e
  have g := confirm_ok q.bounds hi
  simp only [stripeOK,Bool.and_eq_true,Nat.ble_eq] at g
  have live : hit u.mask (coord a.c r (excess n (f a.w))) := e.dst
  obtain ⟨l₁,l₂⟩ := enclosed R g.2 live
  have sm := l₂.trans_le ((Nat.mul_le_mul_right (sz r) g.1.1).trans R.lo)
  refine ⟨u,hi,(bound R (pathOK.start q.path) (F a.v)).1,(bound R (pathOK.start q.extra) (F a.w)).1,sm,l₁,l₂,g.1.2,?_,live⟩
  unfold height
  rw [add_assoc,add_assoc]
  exact congrArg (radius n+·) e.flight
def red (x : ℕ) : Level := ⟨x,0⟩
def blue (y : ℕ) : Level := ⟨0,y⟩
lemma sz_red (x : ℕ) : sz (red x) = 2^x := by
  change 2^x*3^0=2^x
  simp
lemma sz_blue (y : ℕ) : sz (blue y) = 3^y := by
  change 2^0*3^y=3^y
  simp
lemma endRoot {v : Level} (K : At n p r v k) :
    polygonal k ≡ n [MOD sz r] := by
  have hh := K.2.2
  rw [scaled] at hh
  exact hh.of_dvd (dvd_mul_left _ _)
lemma choices {Q l : ℕ} (u : choiceS Q l s) :
    s=8*Q ∨ s=16*Q ∨ s=20*Q := by
  rcases u with h|⟨h,z⟩
  · rw [h];unfold s₁
    split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rw [h];unfold s₂ at *
    split
    · exact Or.inl rfl
    · rename_i e;rw [if_neg e] at z;contradiction
def validS (s : ℕ) := s=8*binary ∨ s=16*binary ∨ s=20*binary
lemma frontRoots {q : ℕ} (r1 : At n p (red x) (front i).v k)
    (r2 : At n q (red x) (front i).v t) (pq : p≠q)
    (l : lifted n k) (h : lifted n t) (lo : 3*binary*sz (red x) ≤ radius n) :
    ∃ S, validS S ∧ height n k + height n t = S*sz (red x) := by
  change rootAt n p (180+x) 0 k at r1
  change rootAt n q (180+x) 0 t at r2
  have e : 2^(180+x) = binary * sz (red x) := by rw [pow_add,sz_red];rfl
  have u := tipSum r1 r2 pq (x:=excess n k) (y:=excess n t)
    (by unfold lifted at l;omega) (by unfold lifted at h;omega)
    (l:=radius n) (by rw [e,← mul_assoc];exact lo) le_rfl
  have w := choices u
  rw [e,← mul_assoc,← mul_assoc,← mul_assoc] at w
  unfold height
  rcases w with w|w|w
  · exact ⟨8*binary,Or.inl rfl,by omega⟩
  · exact ⟨16*binary,Or.inr (Or.inl rfl),by omega⟩
  · exact ⟨20*binary,Or.inr (Or.inr rfl),by omega⟩
lemma frontBound (R : Region n a.c r) (h : Rule a m)
    (K : At n p r a.v k)
    (w : up a.c (12*sz a.v) ≤ 64*(a.c.g/32)) :
    coord a.c r (excess n k) < 64*(a.c.g/32) := by
  obtain ⟨e,g⟩ := bound R (pathOK.start h.path) K
  refine lt_of_lt_of_le ?_ w
  by_contra! p
  have := up_le R _ _ p
  omega
lemma front_hit (R : Region n (front i).c r)
    (qx : hit (front i).seed (coord (front i).c r (excess n k)))
    (qy : hit (front i).seed (coord (front i).c r (excess n t)))
    (l : coord (front i).c r (excess n t)<64*((front i).c.g/32))
    (v : validS s) (h : height n k+height n t=s*sz r) :
    hit (masksP (front i)) (coord (front i).c r (excess n k)) := by
  have y := echo_start R (x:=excess n t) (y:=excess n k) (S:=s)
    (by unfold height at h;omega) l qy
  unfold masksP
  simp only [hit_and,hit_or]
  refine ⟨qx,?_⟩
  rcases v with rfl|rfl|rfl
  · exact Or.inl y
  · exact Or.inr (Or.inl y)
  · exact Or.inr (Or.inr y)
def alignFront (i : ℕ) := Nat.ble (up (front i).c (12*sz (front i).v)) (64*((front i).c.g/32))
lemma alignedFront : allTo alignFront 32 := by decide +kernel
end Pen
namespace Pen
open OMA.S_oeis_a373421
variable {i j n k t p q x y s k₀ t₀ : ℕ} {m d : ℕ} {r : Level}
  {a b : Stripe} {f g : Level → ℕ}
lemma squareTip (l : lifted n k) (h : polygonal k ≡ n [MOD m]) (e : d∣24) :
    height n k^2 ≡ 24*n+1 [MOD d*m] := by
  rw [height_sq l]
  exact ((h.mul_left' 24).add_right 1).of_dvd (Nat.mul_dvd_mul_right e m)
lemma zeroShift (k : ℕ) (e : d∣m) (v : ℕ) :
    k+m*v ≡ k [MOD d*v] := by
  simpa only [add_zero] using
    (Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul_right e v)).add_left k
lemma shifted {B V z : ℕ} (l : lifted n k₀)
    (h : polygonal k₀ ≡ n [MOD B*V]) (d' : z≤2*(48*B))
    (f : height n k₀+z*V=height n k+48*B*V) :
    (height n k + (96*B-z)*V)^2 ≡ 24*n+1 [MOD 8*B*V] := by
  have e := squareTip l h (by decide : 8∣24)
  rw [← mul_assoc] at e
  have d0 : z≤96*B := by omega
  have Y := congrArg (fun x : ℕ => x*V) (Nat.sub_add_cancel d0)
  have g : height n k+(96*B-z)*V=height n k₀+48*B*V := by
    linarith only [Y,f]
  rw [g]
  have dv : 8*B ∣ 48*B := Nat.mul_dvd_mul_right (by decide : 8∣48) B
  exact ((zeroShift _ dv _).pow 2).trans e
def edgesP (i : ℕ) := Nat.beq (sz (front i).v) binary &&
  Nat.beq (padB (front i).c) (48*binary)
lemma edgesP_ok : allTo edgesP 32 := by decide +kernel
lemma easternTip {A : Frame} (v : sz A.v=binary) (pad : padB A.c=48*binary)
    (K : At n p r A.v k₀)
    (h : Land A r n m k₀ k a) :
    (height n k + (96*binary-a.d)*sz r)^2 ≡ 24*n+1 [MOD dyMod*sz r] := by
  have H := K.2.2
  rw [scaled,v] at H
  have f := h.eq
  have d' := h.dist
  rw [pad] at f d'
  exact shifted h.left H d' f
def cr (s : ℕ) (a b : Stripe) : Crest :=
  ⟨s+a.d+b.d-96*binary,96*binary-a.d,a.hi,b.hi⟩
lemma crestTotal (pad : padB (front i).c=48*binary) (A : Land (front i) r n m k₀ k a)
    (B : Land (front i) r n m t₀ t b) (T : height n k₀+height n t₀=s*sz r) :
    height n k+height n t=(cr s a b).S*sz r := by
  have e := A.eq;have f := B.eq
  rw [pad] at e f
  have h : height n k+height n t+96*binary*sz r = (s+a.d+b.d)*sz r := by
    linarith only [e,f,T]
  dsimp only [cr]
  rw [Nat.sub_mul,← h,Nat.add_sub_cancel]
lemma cr_mem (R : Region n (front i).c r)
    (A : Land (front i) r n (masksP (front i)) k₀ k a)
    (B : Land (front i) r n (masksP (front i)) t₀ t b)
    (v : validS s) (T : height n k+height n t=(cr s a b).S*sz r) :
    cr s a b ∈ ridges (front i) := by
  let c := (front i).c
  have LL : c.l * sz r ≤ radius n := R.lo
  have HH : radius n ≤ c.h * sz r := R.hi
  have z : 2*c.l+a.lo+b.lo≤(cr s a b).S := by
    apply Nat.le_of_mul_le_mul_right _ (szPos r)
    rw [← T];unfold height
    linarith only [A.lo,B.lo,LL]
  have u : (cr s a b).S≤2*c.h+a.hi+b.hi := by
    apply Nat.le_of_mul_le_mul_right _ (szPos r)
    rw [← T];unfold height
    linarith only [A.hi,B.hi,HH]
  have h : cr s a b ∈ crestAt c a b s := by
    change _ ∈ (bif Nat.ble (2*c.l+a.lo+b.lo) (cr s a b).S &&
      Nat.ble (cr s a b).S (2*c.h+a.hi+b.hi) then [cr s a b] else [])
    rw [Nat.ble_eq.mpr z,Nat.ble_eq.mpr u]
    exact List.mem_cons_self
  refine List.mem_flatMap.mpr ⟨a,A.entry,List.mem_flatMap.mpr ⟨b,B.entry,?_⟩⟩
  simp only [steeps,List.mem_append]
  rcases v with rfl|rfl|rfl
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h
structure Centered (n k t : ℕ) : Prop where
  left : lifted n k
  right : lifted n t
  lo : excess n k < radius n
  hi : excess n t < radius n
lemma eastern (e : i<32) (R : Region n (front i).c (red x)) (ok : eastOK i)
    (F : ∀ v, At n p (red x) v (f v)) (G : ∀ v, At n q (red x) v (g v))
    (pq : p≠q) :
    let u := (front i).w
    Centered n (f u) (g u) ∧ ∃ a ∈ ridges (front i), East a n (2^x) (f u) (g u) := by
  simp only [eastOK,Bool.and_eq_true,Nat.ble_eq] at ok
  have h := rule ok.1.1.1
  obtain ⟨s,v,T⟩ := frontRoots (i:=i) (F _) (G _) pq
    (bound R (pathOK.start h.path) (F _)).1 (bound R (pathOK.start h.path) (G _)).1
    ((Nat.mul_le_mul_right _ ok.1.2).trans R.lo)
  have limit := allTo_ok alignedFront e
  rw [alignFront,Nat.ble_eq] at limit
  have A := seed_hit R h F;have B := seed_hit R h G
  obtain ⟨a,ha⟩ := land R h F (front_hit R A B (frontBound R h (G _) limit) v T)
  obtain ⟨b,hb⟩ := land R h G (front_hit R B A (frontBound R h (F _) limit) v ((add_comm _ _).trans T))
  have fw := allTo_ok edgesP_ok e
  simp only [edgesP,Bool.and_eq_true,Nat.beq_eq] at fw
  have E := crestTotal fw.2 ha hb T
  have y := cr_mem R ha hb v E
  refine ⟨⟨ha.right,hb.right,ha.small,hb.small⟩,cr s a b,y,?_⟩
  rw [← sz_red x]
  exact ⟨confirm_ok ok.2 y,E,ha.hi,hb.hi,endRoot (F _),endRoot (G _),easternTip fw.1 fw.2 (F _) ha⟩
end Pen
namespace Pen
open OMA.S_oeis_a373421
variable {i n k t p q x y d k₀ t₀ : ℕ} {m : ℕ} {r : Level}
  {a b : Stripe} {f g : Level → ℕ}
def edgesU (i : ℕ) := Nat.beq (sz (rear i).v) (2*ternary) &&
  Nat.beq (padB (rear i).c) (48*ternary)
lemma edgesU_ok : allTo edgesU 20 := by decide +kernel
lemma westernTip (e : i<20) (K : At n p r (rear i).v k₀)
    (h : Land (rear i) r n m k₀ k a) :
    ∃ Y, height n k ≡ Y+a.d*sz r [MOD trMod*sz r] ∧ Y^2 ≡ 24*n+1 [MOD trMod*sz r] := by
  have H := K.2.2
  have G := allTo_ok edgesU_ok e
  simp only [edgesU,Bool.and_eq_true,Nat.beq_eq] at G
  rw [scaled,G.1,mul_assoc] at H
  have e := squareTip h.left (H.of_dvd (dvd_mul_left _ _)) (by decide : 3∣24)
  rw [← mul_assoc] at e
  have f := h.eq
  rw [G.2] at f
  refine ⟨height n k₀,?_,e⟩
  rw [f]
  exact (zeroShift _ (by decide +kernel : trMod∣48*ternary) _).symm
lemma rearRoots (r1 : At n p (blue y) (rear i).v k)
    (r2 : At n q (blue y) (rear i).v t) (pq : p≠q)
    (l : lifted n k) (h : lifted n t) (ord : k≤t) :
    excess n t=excess n k+6*ternary*sz (blue y) ∨
    excess n t=excess n k+18*ternary*sz (blue y) := by
  change rootAt n p 1 (112+y) k at r1
  change rootAt n q 1 (112+y) t at r2
  have u := tipGap r1 r2 pq (x:=excess n k) (y:=excess n t)
    (by unfold lifted at l;omega) (by unfold lifted at h;omega) ord
  rw [pow_add,← mul_assoc,← mul_assoc] at u
  rw [sz_blue];exact u
def overlap (c : Band) (a b : Stripe) (d : ℕ) :=
  Nat.land a.mask (move c a.d (d+b.d) b.mask)
def pool (c : Band) (a b : Stripe) (d : ℕ) : Basin :=
  let m := overlap c a b d
  let v := crop c 0 m
  ⟨⟨c.l,c.h,d+b.d,a.d,v.lo,v.hi,b.hi⟩,m⟩
lemma pool_mem (A : Land (rear i) r n (masksU (rear i)) k₀ k a)
    (B : Land (rear i) r n (masksU (rear i)) t₀ t b)
    (v : d=6*ternary ∨ d=18*ternary)
    (h : hit (overlap (rear i).c a b d) (coord (rear i).c r (excess n k))) :
    pool (rear i).c a b d ∈ lakes (rear i) := by
  have e : pool (rear i).c a b d ∈ dipAt (rear i).c a b d := by
    change _ ∈ (bif Nat.beq (overlap (rear i).c a b d) 0 then []
        else [pool (rear i).c a b d])
    rw [hit_ne h];exact List.mem_cons_self
  refine List.mem_flatMap.mpr ⟨a,A.entry,List.mem_flatMap.mpr ⟨b,B.entry,?_⟩⟩
  apply List.mem_append.mpr
  rcases v with rfl|rfl
  · exact Or.inl e
  · exact Or.inr e
lemma buildWest (idx : i<20) (R : Region n (rear i).c r)
    (ok : confirm (basinOK (rear i).c) (lakes (rear i)))
    (F : ∀ v, At n p r v (f v)) (G : ∀ v, At n q r v (g v))
    (A : Land (rear i) r n (masksU (rear i)) (f (rear i).v) (f (rear i).w) a)
    (B : Land (rear i) r n (masksU (rear i)) (g (rear i).v) (g (rear i).w) b)
    (v : d=6*ternary ∨ d=18*ternary)
    (h : excess n (g (rear i).v)=excess n (f (rear i).v)+d*sz r) :
    ∃ z∈lakes (rear i), West z.data n (sz r) (f (rear i).w) (g (rear i).w) := by
  let k := f (rear i).w
  let t := g (rear i).w
  have e : height n t+a.d*sz r = height n k+(d+b.d)*sz r := by
    dsimp only [k,t]
    have e₁ := A.eq;have e₂ := B.eq
    unfold height at *
    linarith only [e₁,e₂,h]
  have u : excess n t+a.d*sz r = excess n k+(d+b.d)*sz r := by
    unfold height at e;omega
  have hit₁ : hit (overlap (rear i).c a b d) (coord (rear i).c r (excess n k)) :=
    hit_and.mpr ⟨A.alive,move_keeps R u B.alive⟩
  have mem := pool_mem A B v hit₁
  have good := confirm_ok ok mem
  rw [basinOK,Bool.and_eq_true] at good
  have w := enclosed R good.2 hit₁
  exact ⟨_,mem,good.1,R.lo,R.hi,e,w.1,w.2,B.hi,endRoot (F _),endRoot (G _),westernTip idx (F _) A⟩
lemma western (idx : i<20) (R : Region n (rear i).c (blue y)) (ok : westOK i)
    (F : ∀ v, At n p (blue y) v (f v)) (G : ∀ v, At n q (blue y) v (g v))
    (pq : p≠q) (ord : f (rear i).v ≤ g (rear i).v) :
    let u := (rear i).w
    Centered n (f u) (g u) ∧ ∃ z∈lakes (rear i), West z.data n (3^y) (f u) (g u) := by
  simp only [westOK,Bool.and_eq_true] at ok
  have h := rule ok.1.1.1
  have T := rearRoots (i:=i) (F _) (G _) pq
    (bound R (pathOK.start h.path) (F _)).1 (bound R (pathOK.start h.path) (G _)).1 ord
  have A := seed_hit R h F;have B := seed_hit R h G
  have z := end_hit R A B (R:=ternary) T
  obtain ⟨a,ha⟩ := land R h F (hit_and.mpr ⟨A,z.1⟩)
  obtain ⟨b,hb⟩ := land R h G (hit_and.mpr ⟨B,z.2⟩)
  refine ⟨⟨ha.right,hb.right,ha.small,hb.small⟩,?_⟩
  rw [← sz_blue y]
  rcases T with T|T
  · exact buildWest idx R ok.2 F G ha hb (Or.inl rfl) T
  · exact buildWest idx R ok.2 F G ha hb (Or.inr rfl) T
end Pen
namespace Pen
open OMA.S_oeis_a373421
lemma growth (B C W : ℕ) (hb : 2≤B) (hc : 0<C) (lo : C≤W) :
    ∃ i : ℕ, C*B^i ≤ W ∧ W ≤ C*B*B^i := by
  induction W,lo using Nat.le_induction with
  | base =>
    refine ⟨0,?_⟩
    simp only [pow_zero,mul_one,le_refl,true_and]
    exact Nat.le_mul_of_pos_right C (by omega)
  | succ W p ih =>
    obtain ⟨i,f,g⟩ := ih
    rcases g.eq_or_lt with h|h
    · have e : C*B^(i+1)=W := by rw [pow_succ',← mul_assoc];exact h.symm
      refine ⟨i+1,by omega,?_⟩
      rw [mul_right_comm C B,e]
      have := Nat.mul_le_mul_left W hb
      omega
    · exact ⟨i,by omega,h⟩
lemma tiles (f : ℕ → ℕ) (N V W : ℕ)
    (a : f 0*V≤W) (b : W≤f (N+1)*V) :
    ∃ i, i<N+1 ∧ f i*V≤W ∧ W≤f (i+1)*V := by
  induction N with
  | zero => exact ⟨0,by decide,a,b⟩
  | succ N ih =>
    rcases le_total W (f (N+1)*V) with w|w
    · obtain ⟨i,hi,l,h⟩ := ih w
      exact ⟨i,by omega,l,h⟩
    exact ⟨N+1,by omega,w,b⟩
lemma ratio {x y z a U V : ℕ}
    (p : 0<z) (w : z*V≤a*U) (h : x*a ≤ y*z) : x*V≤y*U := by
  apply Nat.le_of_mul_le_mul_left _ p
  linarith only [Nat.mul_le_mul_left x w,Nat.mul_le_mul_right U h]
lemma scales {n : ℕ} (rel : relevant n) (bad : ¬ IsRepresentable n)
    (big : edge 181 ≤ radius n) :
    ∃ x y i j : ℕ, i<32 ∧ j<20 ∧ Region n (front i).c (red x) ∧
      Region n (rear j).c (blue y) ∧ Within wide (2^x) (3^y) := by
  have pn : 0<n := by unfold relevant at rel;omega
  have p : 0<pEdge 0 := by decide +kernel
  have q : 0<uEdge 0 := by decide +kernel
  obtain ⟨x,ax,bx⟩ := growth 2 _ _ (by decide) p
    ((by decide +kernel : pEdge 0 ≤ edge 181).trans big)
  obtain ⟨y,ay,by'⟩ := growth 3 _ _ (by decide) q
    ((by decide +kernel : uEdge 0 ≤ edge 181).trans big)
  have w : Within wide (2^x) (3^y) :=
    ⟨ratio p (ax.trans by') (by decide +kernel), ratio q (ay.trans bx) (by decide +kernel)⟩
  rw [show pEdge 0*2=pEdge 32 by decide +kernel] at bx
  rw [show uEdge 0*3=uEdge 20 by decide +kernel] at by'
  obtain ⟨i,hi,pi,qi⟩ := tiles pEdge 31 _ _ ax bx
  obtain ⟨j,hj,pj,qj⟩ := tiles uEdge 19 _ _ ay by'
  rw [← sz_red x] at pi qi
  rw [← sz_blue y] at pj qj
  refine ⟨x,y,i,j,hi,hj,⟨pn,bad,?_,?_,pi,qi⟩,⟨pn,bad,?_,?_,pj,qj⟩,w⟩
  · exact (by decide : 0<16384)
  · exact (by decide +kernel : 0<6*binary)
  · exact (by decide : 0<16384)
  · exact (by decide +kernel : 0<6*ternary)
end Pen
namespace Pen
open OMA.S_oeis_a373421
def wider (a b : Dip) :=
  Nat.beq a.m b.m && Nat.beq a.d b.d && Nat.ble b.K a.K &&
  Nat.ble a.T b.T && Nat.ble b.r a.r && Nat.ble a.s b.s &&
  Nat.ble a.t b.t && dipOK b
noncomputable def covers (a : Dip) : List Dip → Bool :=
  List.rec false fun b _ r => wider a b || r
lemma wider_ok {a b : Dip} {n U k t : ℕ}
    (h : West a n U k t) (q : wider a b) : West b n U k t := by
  simp only [wider,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at q
  obtain ⟨⟨⟨⟨⟨⟨⟨m,d⟩,l⟩,u⟩,r⟩,s⟩,v⟩,ok⟩ := q
  refine ⟨ok,(Nat.mul_le_mul_right U l).trans h.low,h.high.trans (Nat.mul_le_mul_right U u),?_,(Nat.mul_le_mul_right U r).trans h.left,h.first.trans_le (Nat.mul_le_mul_right U s),h.second.trans_le (Nat.mul_le_mul_right U v),h.ck,h.ct,?_⟩
  · rw [← m,← d]
    exact h.diff
  · rw [← m]
    exact h.sq
lemma covers_ok {a : Dip} {u : List Dip} {n U k t : ℕ}
    (h : West a n U k t) (q : covers a u) : ∃ b∈u, West b n U k t := by
  induction u with
  | nil => contradiction
  | cons b u ih =>
    change (wider a b || covers a u)=true at q
    rcases Bool.or_eq_true_iff.mp q with q|q
    · exact ⟨b,List.mem_cons_self,wider_ok h q⟩
    obtain ⟨c,hc,z⟩ := ih q
    exact ⟨c,List.mem_cons_of_mem _ hc,z⟩
def reservoirs : List Dip :=
  [⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x6a1f388e5bf3510449415cc08dbb2db324f837c919b0de,0x6ac1e61dc64604daec2f5bc64e3255d468a3dc24bf66d0,0xa275a3c1062768d125fd36167cff2b783c615b2634fb,0xbba8d68056871488d32b3f5295747adf5ff008f89873,0x19bc753052157374c6a6d868f2d9d94334a7807fb749⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x6a27fab1109908238b53f58610be58f5d17373557088a6,0x6ac1e61dc64604daec2f5bc64e3255d468a3dc24bf66d0,0xa275a3c1062768d125fd36167cff2b783c615b2634fb,0xa78d9af29666525597f8e64097ba4922decd2c94d142,0xd677d092ac081777ccc3b6153d1767dab6c92ed2f76⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x6a4894166f056a5e8e115b91342f63ea30700eb1edc8a6,0x6ac1e61dc64604daec2f5bc64e3255d468a3dc24bf66d0,0x792ca7c3827a54f07ca6e598ccc1b44717e9fd03fef6,0xa78d9af29666525597f8e64097ba4922decd2c94d142,0x2e1c51f6931119868e9599115dc64fedbe56c63a2863⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x6a50c7b80ba97e9e01ab6045030891b176895337b088a6,0x6ac1e61dc64604daec2f5bc64e3255d468a3dc24bf66d0,0x78a3655280c48d33632e166bf25d2a6b06d12a56ab25,0x7f5723d71624cdef2194341c9c45e5a9dc8773cd42e1,0xe3560b2ad512d13230172249b684547c511cef12d31⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x6a6785b1a7a64b9c91ab236dc6d3b1502699d62ab8ac66,0x6ac1e61dc64604daec2f5bc64e3255d468a3dc24bf66d0,0x5a583b61a025f7f744045d05bf2cbd5940d6ab15ab67,0xbba8d68056871488d32b3f5295747adf5ff008f89873,0x621e7ec838f1c82d355c19101dde8c5038be99e6eac6⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x6a6f4eb40f560ad4cc6655e4742bd7c44e23d235b088a6,0x6ac1e61dc64604daec2f5bc64e3255d468a3dc24bf66d0,0x59cef8f09e70303a2a8b8dd8e4c8337d2fbdd8685795,0xa78d9af29666525597f8e64097ba4922decd2c94d142,0x54b701bf0e3146b5b88fddaeca0d15d28d5206f9bb50⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x6a8c48d546d2d3ecced5cd0acc90534830cb78c0ca88a6,0x6ac1e61dc64604daec2f5bc64e3255d468a3dc24bf66d0,0x355952ec2a2721ff667485eee2139508a525e25e13ee,0xa748f9ba158b6e770b3c7eaa2a880434d640c33e275a,0x71ab05956a896899180b9124db422a3e288e77896982⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x6a93932c0af2e5ec52095f71bd515f878b8c9937b088a6,0x6ac1e61dc64604daec2f5bc64e3255d468a3dc24bf66d0,0x3514b1b3a94c3e20d9b81e5874e1501a9c9979076a06,0x7f5723d71624cdef2194341c9c45e5a9dc8773cd42e1,0x50f630a80238d08a06423374d14d50ce15a4443c7095⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x6a9ac4640768563ee6cf14d0962d40ceb3a6c937b088a6,0x6ac1e61dc64604daec2f5bc64e3255d468a3dc24bf66d0,0x3514b1b3a94c3e20d9b81e5874e1501a9c9979076a06,0x36b07906ae6d955826228bdf040eedaecfe3f10f657b,0xf8c86cd3197a06be2af7814bd639dedefcfdda27ebc⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x6aa7ca42ce7e46ce99259b243277b48660f09bd6d436a6,0x6ac1e61dc64604daec2f5bc64e3255d468a3dc24bf66d0,0x1a011668d2f0575353633fff600c1e313d33e9d66131,0xbba8d68056871488d32b3f5295747adf5ff008f89873,0xa275a3c1062768d125fd36167cff2b783c615b2634fc⟩,⟨0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x10789cebb9a75421c6d12e57a5aa24a5e4423dc260d26b,0x6aa7ca42ce7e46ce99259b243277b48660f09bd6d436a6,0x6ac1e61dc64604daec2f5bc64e3255d468a3dc24bf66d0,0x1a011668d2f0575353633fff600c1e313d33e9d66131,0x2723f2397cd5f4ec437313ca46ab4fc0e014136ce6bf,0xdac1e41ab9b65560988a2f7c103bb6bb3f8fc43d95f⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x6aaeb5d32aa8b7e422af8f1be8fef3268415eda7b088a6,0x6ac1e61dc64604daec2f5bc64e3255d468a3dc24bf66d0,0x1977d3f7d13a8f9639ea70d285a794552c1b17290d60,0xa748f9ba158b6e770b3c7eaa2a880434d640c33e275a,0x93fba1d5d7fb57df763f5c5b7464a1426ec322de5de3⟩,⟨0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x10789cebb9a75421c6d12e57a5aa24a5e4423dc260d26b,0x6aaeb5d32aa8b7e422af8f1be8fef3268415eda7b088a6,0x6ac1e61dc64604daec2f5bc64e3255d468a3dc24bf66d0,0x1977d3f7d13a8f9639ea70d285a794552c1b17290d60,0x2475a60474490e3ac41707ea02b49e748a97f60a43a8,0x11284e2036b8f7a32f19e59b4c913b82231a55aa7a31⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0x10789cebb9a75421c6d12e57a5aa24a5e4423dc260d26b,0x6ab5898b4f4c318285e73a44f0d7a9fd0f26c937b088a6,0x6ac1e61dc64604daec2f5bc64e3255d468a3dc24bf66d0,0x19bc753052157374c6a6d868f2d9d94334a7807fb748,0x36f51a3f2f487936b2def3757141329cd8705a660f64,0x2a5b80df8718a35adc47eed765068ae946a9037cdda8⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x6ac877b7cdc24e325dbd4e5a7074b6466a0048ce0088a6,0x6ac1e61dc64604daec2f5bc64e3255d468a3dc24bf66d0,0,0xa704588194b08a987e801713bd55bf46cdb459e77d71,0xad7375cda935e775b029cd2dfa0c35979ade3a076b43⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x6acef2af98897aa3b5eb25d262e76bd410014937b088a6,0x6ac1e61dc64604daec2f5bc64e3255d468a3dc24bf66d0,0,0x7f9bc50f96ffb1cdae509bb309782a97e513dd23ecc9,0x8c79ffa7c00a6b8811a407e782e517397f679d63c86e⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x6ad55753239c892601458e26b1e3c24c33a6c937b088a6,0x6ac1e61dc64604daec2f5bc64e3255d468a3dc24bf66d0,0x355952ec2a2721ff667485eee2139508a525e25e13ee,0x36f51a3f2f487936b2def3757141329cd8705a660f64,0x4a4272236cd88fce47dc15c42764958f3fedfac5d8db⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x6ae0eac3d49397de9fcb5ae2cb097e7db13dbd535e78a6,0x6ac1e61dc64604daec2f5bc64e3255d468a3dc24bf66d0,0,0x6fca9d09e48d2d833ee4bc07dee247bbecb7962ac425,0x8e9f096bc6e18a7c7787449aec773ea9c3cae81917b4⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x6ae7117d0a0ea70e367ede69a62c60d325d0b0b7b088a6,0x6ac1e61dc64604daec2f5bc64e3255d468a3dc24bf66d0,0,0x384c4059b38eec8f728cf965933c8b43032e691760f0,0x5d4b28cf298dc287501cd07c7055b3939edf31cef868⟩,⟨0x175588f89c57b72fd9a856fc2ab1094058b32cd35e7f6d,0x18b4eb61967afe32aa39c583787f36f8d6635ca3913ba0,0x7146dab72efec8161e63b08f897d893ca3a139722a94fe,0x726208d6c22672ea8f57500b53c8376394af907083ee28,0x11d3e12d78dc314f8ef0e8935d8ee7d538795d0322f66,0x1214385271a966f032e189b063ee0874607cffc46240b,0x6f85fbd163b249a4b228547171b002cde42b2cd41a4⟩,⟨0x175588f89c57b72fd9a856fc2ab1094058b32cd35e7f6d,0x18b4eb61967afe32aa39c583787f36f8d6635ca3913ba0,0x71513c0fb93e71b66cb29e831b48672cd859342b750ffe,0x726208d6c22672ea8f57500b53c8376394af907083ee28,0x11d3e12d78dc314f8ef0e8935d8ee7d538795d0322f66,0x1214385271a966f032e189b063ee0874607cffc46240b,0x116cef58b793db81bbd64d31b9c380702ba6bf01241a⟩,⟨0x175588f89c57b72fd9a856fc2ab1094058b32cd35e7f6d,0x18b4eb61967afe32aa39c583787f36f8d6635ca3913ba0,0x715b79a3f033a82401861f40a70d796ea8f27d83750ffe,0x726208d6c22672ea8f57500b53c8376394af907083ee28,0x11d3e12d78dc314f8ef0e8935d8ee7d538795d0322f66,0x11d82b4100e9df8d77bcaf0cc4620c24190223988d950,0x17dc0ca4cc19385eed80034bf679f6c0f8d09f2111ec⟩,⟨0x15f6268fa234702d0916e874dce2db87db02fd032bc339,0x175588f89c57b72fd9a856fc2ab1094058b32cd35e7f6d,0x7177dee6ade4d32bc5473d60e6790bdcb138bce4ed0ffe,0x726208d6c22672ea8f57500b53c8376394af907083ee28,0xea09c9af6a7311edee7d3ffa606d0fbb26d338896abd,0x102f85b3639f7d9c70eeee1a00bb01a3441d57d05244d,0x18a9f04e4ea9e3fa93b53a0f3e10c58b1275db250fa6⟩,⟨0x15f6268fa234702d0916e874dce2db87db02fd032bc339,0x175588f89c57b72fd9a856fc2ab1094058b32cd35e7f6d,0x7181975a5e0f95d5c98c0094d2251c312a3a3d83750ffe,0x726208d6c22672ea8f57500b53c8376394af907083ee28,0xe9c52876e9982e0f61c0d863f33acacd1e46cf32c0d5,0xf90d0e0b9a54ea9cb7b3e8e2436c23cd058a437e95a9,0x18654f15cdcf001c06f8d278d0de809d09e971ce65bd⟩,⟨0x10789cebb9a75421c6d12e57a5aa24a5e4423dc260d26b,0x1496c426a811292a388579ed8f14adcf5d52cd32f90706,0x795f7e0053b42d238f91454a98e6f0d17d0fa060a2bf8e,0x7a022b8fbe06e0fa327f4450595e18f2c0bb44bc487580,0xa275a3c1062768d125fd36167cff2b783c615b2634fb,0x10117f2aab3fb9eb135c80c830f5037b205fe9ba67ef0,0x5ee6f0222eaf19be9c873e02ff835127d229a9d6f3dd⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x80ffa0b94f949b3332b9398f9e7cd260a91b54ac6746e6,0x81a24e48b9e74f09d5a738955ef3fa81ecc6f9080cfcd8,0xa275a3c1062768d125fd36167cff2b783c615b2634fb,0xbba8d68056871488d32b3f5295747adf5ff008f89873,0x19bc753052157374c6a6d868f2d9d94334a7807fb749⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x810862dc043a525274cbd255217ffda355969038be1eae,0x81a24e48b9e74f09d5a738955ef3fa81ecc6f9080cfcd8,0xa275a3c1062768d125fd36167cff2b783c615b2634fb,0xa78d9af29666525597f8e64097ba4922decd2c94d142,0xd677d092ac081777ccc3b6153d1767dab6c92ed2f76⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x8128fc4162a6b48d7789386044f10897b4932b953b5eae,0x81a24e48b9e74f09d5a738955ef3fa81ecc6f9080cfcd8,0x792ca7c3827a54f07ca6e598ccc1b44717e9fd03fef6,0xa78d9af29666525597f8e64097ba4922decd2c94d142,0x2e1c51f6931119868e9599115dc64fedbe56c63a2863⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x81312fe2ff4ac8cceb233d1413ca365efaac701afe1eae,0x81a24e48b9e74f09d5a738955ef3fa81ecc6f9080cfcd8,0x78a3655280c48d33632e166bf25d2a6b06d12a56ab25,0x7f5723d71624cdef2194341c9c45e5a9dc8773cd42e1,0xe3560b2ad512d13230172249b684547c511cef12d31⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x8147eddc9b4795cb7b23003cd79555fdaabcf30e06426e,0x81a24e48b9e74f09d5a738955ef3fa81ecc6f9080cfcd8,0x5a583b61a025f7f744045d05bf2cbd5940d6ab15ab67,0xbba8d68056871488d32b3f5295747adf5ff008f89873,0x621e7ec838f1c82d355c19101dde8c5038be99e6eac6⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x814fb6df02f75503b5de32b384ed7c71d246ef18fe1eae,0x81a24e48b9e74f09d5a738955ef3fa81ecc6f9080cfcd8,0x59cef8f09e70303a2a8b8dd8e4c8337d2fbdd8685795,0xa78d9af29666525597f8e64097ba4922decd2c94d142,0x54b701bf0e3146b5b88fddaeca0d15d28d5206f9bb50⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x816cb1003a741e1bb84da9d9dd51f7f5b4ee95a4181eae,0x81a24e48b9e74f09d5a738955ef3fa81ecc6f9080cfcd8,0x355952ec2a2721ff667485eee2139508a525e25e13ee,0xa748f9ba158b6e770b3c7eaa2a880434d640c33e275a,0x71ab05956a896899180b9124db422a3e288e77896982⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x8173fb56fe94301b3b813c40ce1304350fafb61afe1eae,0x81a24e48b9e74f09d5a738955ef3fa81ecc6f9080cfcd8,0x3514b1b3a94c3e20d9b81e5874e1501a9c9979076a06,0x7f5723d71624cdef2194341c9c45e5a9dc8773cd42e1,0x50f630a80238d08a06423374d14d50ce15a4443c7095⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x817b2c8efb09a06dd046f19fa6eee57c37c9e61afe1eae,0x81a24e48b9e74f09d5a738955ef3fa81ecc6f9080cfcd8,0x3514b1b3a94c3e20d9b81e5874e1501a9c9979076a06,0x36b07906ae6d955826228bdf040eedaecfe3f10f657b,0xf8c86cd3197a06be2af7814bd639dedefcfdda27ebc⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0x10789cebb9a75421c6d12e57a5aa24a5e4423dc260d26b,0x8188326dc21f90fd829d77f343395933e513b8ba21ccae,0x81a24e48b9e74f09d5a738955ef3fa81ecc6f9080cfcd8,0x1a011668d2f0575353633fff600c1e313d33e9d66131,0xbba8d68056871488d32b3f5295747adf5ff008f89873,0xa275a3c1062768d125fd36167cff2b783c615b2634fc⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x818f1dfe1e4a02130c276beaf9c097d408390a8afe1eae,0x81a24e48b9e74f09d5a738955ef3fa81ecc6f9080cfcd8,0x1977d3f7d13a8f9639ea70d285a794552c1b17290d60,0xa748f9ba158b6e770b3c7eaa2a880434d640c33e275a,0x93fba1d5d7fb57df763f5c5b7464a1426ec322de5de3⟩,⟨0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x10789cebb9a75421c6d12e57a5aa24a5e4423dc260d26b,0x818f1dfe1e4a02130c276beaf9c097d408390a8afe1eae,0x81a24e48b9e74f09d5a738955ef3fa81ecc6f9080cfcd8,0x1977d3f7d13a8f9639ea70d285a794552c1b17290d60,0x2475a60474490e3ac41707ea02b49e748a97f60a43a8,0x11284e2036b8f7a32f19e59b4c913b82231a55aa7a31⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0x10789cebb9a75421c6d12e57a5aa24a5e4423dc260d26b,0x8195f1b642ed7bb16f5f171401994eaa9349e61afe1eae,0x81a24e48b9e74f09d5a738955ef3fa81ecc6f9080cfcd8,0x19bc753052157374c6a6d868f2d9d94334a7807fb748,0x36f51a3f2f487936b2def3757141329cd8705a660f64,0x2a5b80df8718a35adc47eed765068ae946a9037cdda8⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x81a8dfe2c163986147352b2981365af3ee2365b14e1eae,0x81a24e48b9e74f09d5a738955ef3fa81ecc6f9080cfcd8,0,0xa704588194b08a987e801713bd55bf46cdb459e77d71,0xad7375cda935e775b029cd2dfa0c35979ade3a076b43⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x81af5ada8c2ac4d29f6302a173a910819424661afe1eae,0x81a24e48b9e74f09d5a738955ef3fa81ecc6f9080cfcd8,0,0x7f9bc50f96ffb1cdae509bb309782a97e513dd23ecc9,0x8c79ffa7c00a6b8811a407e782e517397f679d63c86e⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x81b5bf7e173dd354eabd6af5c2a566f9b7c9e61afe1eae,0x81a24e48b9e74f09d5a738955ef3fa81ecc6f9080cfcd8,0x355952ec2a2721ff667485eee2139508a525e25e13ee,0x36f51a3f2f487936b2def3757141329cd8705a660f64,0x4a4272236cd88fce47dc15c42764958f3fedfac5d8db⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x81c152eec834e20d894337b1dbcb232b3560da36ac0eae,0x81a24e48b9e74f09d5a738955ef3fa81ecc6f9080cfcd8,0,0x6fca9d09e48d2d833ee4bc07dee247bbecb7962ac425,0x8e9f096bc6e18a7c7787449aec773ea9c3cae81917b4⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x81c779a7fdaff13d1ff6bb38b6ee0580a9f3cd9afe1eae,0x81a24e48b9e74f09d5a738955ef3fa81ecc6f9080cfcd8,0,0x384c4059b38eec8f728cf965933c8b43032e691760f0,0x5d4b28cf298dc287501cd07c7055b3939edf31cef868⟩,⟨0x266ec37b5bdbc44ecfe816cc828d002dbf453ac58c95a4,0x292d884d50225254710af3db1e295b9ebaa59a65f20e0c,0x838a56f6f8df6a8dbe7135a6a05972e5b7c9e61afe1eae,0x821e60e0f31d9b18a417350752509d270f2e7dc2894430,0,0x3890e1923469d06dff4960fc006ed0310bbad26e0ad8,0x1a4a01b4dbd8e96fc8eb6e0f3411876e264919c275b8e⟩,⟨0x266ec37b5bdbc44ecfe816cc828d002dbf453ac58c95a4,0x292d884d50225254710af3db1e295b9ebaa59a65f20e0c,0x838a56f6f8df6a8dbe7135a6a05972e5b7c9e61afe1eae,0x8236fbc5c909d7d6fee54322bedc267ce17a4b53d18430,0x1820addd4cf41c3d7a3c6ae263ac3baf015d0877bbd4,0x22509c406d71ef465e33cb36992277044634ab54f462,0x1a4a01b4dbd8e96fc8eb6e0f3411876e264919c275b8e⟩,⟨0x23affea9679536492ec539bde6f0a4bcc3e4db25271d3d,0x292d884d50225254710af3db1e295b9ebaa59a65f20e0c,0x838a56f6f8df6a8dbe7135a6a05972e5b7c9e61afe1eae,0x827b35b29d003ed2aee48c9d0a3d8558f1abd42ce9ef70,0,0x9552c7f05c41cb3835ed624b965ff9e89981318faf6f,0x1a4a01b4dbd8e96fc8eb6e0f3411876e264919c275b8e⟩,⟨0x23affea9679536492ec539bde6f0a4bcc3e4db25271d3d,0x292d884d50225254710af3db1e295b9ebaa59a65f20e0c,0x838a56f6f8df6a8dbe7135a6a05972e5b7c9e61afe1eae,0x829290b9d40f7c7b5f1624011245f8b56849c84dd18430,0x170e28fb49888cc3474acc88aee327f6df2b631d1431,0x7dfffdbc91de5a9661e62e2c7a4a8d03b1c9651bf155,0x1a4a01b4dbd8e96fc8eb6e0f3411876e264919c275b8e⟩,⟨0x22509c406d71ef465e33cb36992277044634ab54f4610a,0x292d884d50225254710af3db1e295b9ebaa59a65f20e0c,0x838a56f6f8df6a8dbe7135a6a05972e5b7c9e61afe1eae,0x82e97f1d7a85d7c3666489741b736b411040bbef1f8430,0,0x103819da73bada1842867b0cce614a41052ee4fb2781e,0x1a4a01b4dbd8e96fc8eb6e0f3411876e264919c275b8e⟩,⟨0x22509c406d71ef465e33cb36992277044634ab54f4610a,0x292d884d50225254710af3db1e295b9ebaa59a65f20e0c,0x838a56f6f8df6a8dbe7135a6a05972e5b7c9e61afe1eae,0x82ff5e21c6e60dc1efff40a8edb68fff20841d53d18430,0x15b702e0c542196a879cc6988ce7cf50b46d546bc2a5,0xead7ad58ed03bd8994b276bda803de854078748d6879,0x1a4a01b4dbd8e96fc8eb6e0f3411876e264919c275b8e⟩,⟨0x20f139d7734ea8438da25caf4b54494bc8847b84c1a4d6,0x292d884d50225254710af3db1e295b9ebaa59a65f20e0c,0x838a56f6f8df6a8dbe7135a6a05972e5b7c9e61afe1eae,0x833c036611883068c553f3c04d298efba0b025313c8e30,0,0x1561395a24307c9457b1451c8468f92729bdd0bf6e428,0x1a4a01b4dbd8e96fc8eb6e0f3411876e264919c275b8e⟩,⟨0x1f91d76e792b6140bd10ee27fd861b934ad44bb48ee8a2,0x292d884d50225254710af3db1e295b9ebaa59a65f20e0c,0x838a56f6f8df6a8dbe7135a6a05972e5b7c9e61afe1eae,0x8350c617260783a961f1cfa770bf4adc0a201aa3d18430,0x145fdcc640fba611c7eec0a86aec76aa89af45ba7119,0x13c572071f0f255d0b46d795f53b5b92f67358b772cdf,0x1a4a01b4dbd8e96fc8eb6e0f3411876e264919c275b8e⟩,⟨0x1e3275057f081a3dec7f7fa0afb7eddacd241be45c2c6f,0x292d884d50225254710af3db1e295b9ebaa59a65f20e0c,0x838a56f6f8df6a8dbe7135a6a05972e5b7c9e61afe1eae,0x839e0bc50f544694131b0d630720943bbbdf2c16c18430,0x1391f91cbe6afa7621b989e52355a7e0700a09b6735f,0x1b832146a7bf99172b0706ad8646e1ec2d49ba5ddceed,0x1a4a01b4dbd8e96fc8eb6e0f3411876e264919c275b8e⟩,⟨0x20f139d7734ea8438da25caf4b54494bc8847b84c1a4d6,0x292d884d50225254710af3db1e295b9ebaa59a65f20e0c,0x838a56f6f8df6a8dbe7135a6a05972e5b7c9e61afe1eae,0x83b17cac6fa9cbe81ba493cade78b4e4ade22d53d18430,0x2723f2397cd5f4ec437313ca46ab4fc0e014136ce6be,0x19cd9d7e724c2c6c69d5f24e8e266a7eb6ca9ad561c30,0x1a4a01b4dbd8e96fc8eb6e0f3411876e264919c275b8e⟩,⟨0x1cd3129c84e4d33b1bee111961e9c0224f73ec1429703b,0x292d884d50225254710af3db1e295b9ebaa59a65f20e0c,0x838a56f6f8df6a8dbe7135a6a05972e5b7c9e61afe1eae,0x83e764e923c82398d94532fc16deece1919789a6db5430,0x5d068796a8b2dea8c36068e603236ea59652c8784e7f,0x2016201abe56691c6c55ae242d709a099f257fb490024,0x1a4a01b4dbd8e96fc8eb6e0f3411876e264919c275b8e⟩,⟨0x1e3275057f081a3dec7f7fa0afb7eddacd241be45c2c6f,0x292d884d50225254710af3db1e295b9ebaa59a65f20e0c,0x838a56f6f8df6a8dbe7135a6a05972e5b7c9e61afe1eae,0x83f9d914c43951279d5fbd90a84793e1ef5063d3d18430,0x6f415a98e2d765c6256becdb047dbddfdb9ec37d7052,0x1e17b1067ffa6a55359c6bb5614ab95f3f913040004f2,0x1a4a01b4dbd8e96fc8eb6e0f3411876e264919c275b8e⟩,⟨0x1b73b0338ac18c384b5ca292141b9269d1c3bc43f6b408,0x292d884d50225254710af3db1e295b9ebaa59a65f20e0c,0x838a56f6f8df6a8dbe7135a6a05972e5b7c9e61afe1eae,0x842d048663321e64615f34ac60d09b06fb758a76a3d4a0,0xa275a3c1062768d125fd36167cff2b783c615b2634fb,0x1e71c4a0a919b5694e53b3aad09cb3d7aac97a81bf50a,0x1a4a01b4dbd8e96fc8eb6e0f3411876e264919c275b8e⟩,⟨0x1cd3129c84e4d33b1bee111961e9c0224f73ec1429703b,0x27ce25e455ff0b51a0798553d05b2de63cf56a95bf51d8,0x838a56f6f8df6a8dbe7135a6a05972e5b7c9e61afe1eae,0x843e88cbcc7d8ca2e584663766d6f18c546c018f518430,0xb42734523e9628316e8feadea3f4f0d67094837e02fd,0x1c915c15231d7a53752cde8dd43cd1556ef2992319f35,0x1a236705135dc94299c173ca96a540a8417a1e81b625f⟩,⟨0x20f139d7734ea8438da25caf4b54494bc8847b84c1a4d6,0x22509c406d71ef465e33cb36992277044634ab54f4610a,0x838a56f6f8df6a8dbe7135a6a05972e5b7c9e61afe1eae,0x844fd0b5e93b587bd0a94f7742b3805b646ead53d18430,0x166295ee07655316e773c9909de57ba3c9cc5bc46b6b4,0x169a58ebf0172c3bb9ccddbad69e53a530be715ad5787,0x1786431e2b079b88bd9481cfedfb20976e211b74bd889⟩,⟨0x22509c406d71ef465e33cb36992277044634ab54f4610a,0x23affea9679536492ec539bde6f0a4bcc3e4db25271d3d,0x838a56f6f8df6a8dbe7135a6a05972e5b7c9e61afe1eae,0x844fd0b5e93b587bd0a94f7742b3805b646ead53d18430,0x166295ee07655316e773c9909de57ba3c9cc5bc46b6b4,0x16d21be9d8c905608c25f1e50f572ba697b086f13f859,0x1966aba9b103d69e96bb56ecea5b0319a9f7fcd362e5e⟩,⟨0x23affea9679536492ec539bde6f0a4bcc3e4db25271d3d,0x250f611261b87d4bff56a84534bed27541950af559d971,0x838a56f6f8df6a8dbe7135a6a05972e5b7c9e61afe1eae,0x844fd0b5e93b587bd0a94f7742b3805b646ead53d18430,0x166295ee07655316e773c9909de57ba3c9cc5bc46b6b4,0x17014ac0b15f82098ce7791c7a69bb0a3d910f5cd4559,0x19cd9d7e724c2c6c69d5f24e8e266a7eb6ca9ad561c30⟩,⟨0x250f611261b87d4bff56a84534bed27541950af559d971,0x266ec37b5bdbc44ecfe816cc828d002dbf453ac58c95a4,0x838a56f6f8df6a8dbe7135a6a05972e5b7c9e61afe1eae,0x844fd0b5e93b587bd0a94f7742b3805b646ead53d18430,0x166295ee07655316e773c9909de57ba3c9cc5bc46b6b4,0x172c2f8401e85074a4dd39da7ea9261f02e8d132fe871,0x19f88241c2d4fad781cbb30c9265d5937c225cab8bf48⟩,⟨0x266ec37b5bdbc44ecfe816cc828d002dbf453ac58c95a4,0x27ce25e455ff0b51a0798553d05b2de63cf56a95bf51d8,0x838a56f6f8df6a8dbe7135a6a05972e5b7c9e61afe1eae,0x844fd0b5e93b587bd0a94f7742b3805b646ead53d18430,0xc54f8272754f1fd49da9d079f0862c5893aed9287d2e,0xc662075478baaf4ed09b6ed3a54f4010b5e07e8324d2,0x1a236705135dc94299c173ca96a540a8417a1e81b625f⟩,⟨0x1b73b0338ac18c384b5ca292141b9269d1c3bc43f6b408,0x266ec37b5bdbc44ecfe816cc828d002dbf453ac58c95a4,0x838a56f6f8df6a8dbe7135a6a05972e5b7c9e61afe1eae,0x847fbb9689565118eaff324dadb90775126538484c0430,0xf54c3cf48e5c747105663ea84aac5ec88ddc80c14aed,0x1b6daee4ff7b31e19f0c264e84272c61ca9dd972c7d62,0x19f88241c2d4fad781cbb30c9265d5937c225cab8bf48⟩,⟨0x1e3275057f081a3dec7f7fa0afb7eddacd241be45c2c6f,0x250f611261b87d4bff56a84534bed27541950af559d971,0x838a56f6f8df6a8dbe7135a6a05972e5b7c9e61afe1eae,0x849022d9c29e7997d2333bb54b6b63039e97c153d18430,0x153ee8bde3c30aa5115311514dcfd6b025779c14194e1,0x1ac21bd7bd57f8353f3523567329800eb53ed21a1f103,0x19cd9d7e724c2c6c69d5f24e8e266a7eb6ca9ad561c30⟩,⟨0x1a144dca909e45357acb340ac64d64b154138c73c3f7d4,0x23affea9679536492ec539bde6f0a4bcc3e4db25271d3d,0x838a56f6f8df6a8dbe7135a6a05972e5b7c9e61afe1eae,0x84bd9eccfa981394f232c206d301a240feb8c739e1cbb0,0x13339b6f0d3e012420367b764d3089192448f8df49bf4,0x1b1c2f71e677434957ec6b4be27b7a8720771c5bde11b,0x1966aba9b103d69e96bb56ecea5b0319a9f7fcd362e5e⟩,⟨0x1cd3129c84e4d33b1bee111961e9c0224f73ec1429703b,0x23affea9679536492ec539bde6f0a4bcc3e4db25271d3d,0x838a56f6f8df6a8dbe7135a6a05972e5b7c9e61afe1eae,0x84cd30d1c9f7920567a926f42db1ef294dccbf4fd18430,0x142c63dbe0577b2ade6172f79906c2f80345f6b971ab0,0x1962619628f62860adef90738387decac96f363df8475,0x1966aba9b103d69e96bb56ecea5b0319a9f7fcd362e5e⟩,⟨0x1e3275057f081a3dec7f7fa0afb7eddacd241be45c2c6f,0x20f139d7734ea8438da25caf4b54494bc8847b84c1a4d6,0x838a56f6f8df6a8dbe7135a6a05972e5b7c9e61afe1eae,0x8507251438f124356c881540de7ae631131c0c66058430,0x180b3b7ba4afb507ee418a83618c86249eb1278ca6bb7,0x181c63c9c4e66dff9170a468fcd9176020d441e25135c,0x12eefa368c631d45937a13dfdffe442b1bbc8f889fd69⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x875a685376cfa19590052fc9232463ad4dcfc040e0625a,0x86b7bac40c7cedbeed1730c362ad3b8c0a241be53aac68,0,0x193332bf505fabb7ad2e093c18754f67238eadd26378,0xbba8d68056871488d32b3f5295747adf5ff008f89873⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x875a685376cfa19590052fc9232463ad4dcfc040e0625a,0x86c07ce6c122a4de2f29c988e5b066ceb69f5771918430,0x89427101b5c7bd1978cf2cda6489dc1118d2ad53d18,0xd677d092ac081777ccc3b6153d1767dab6c92ed2f76,0xbba8d68056871488d32b3f5295747adf5ff008f89873⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x875a685376cfa19590052fc9232463ad4dcfc040e0625a,0x86e1164c1f8f071931e72f94092171c3159bf2ce0ec430,0,0x2e1c51f6931119868e9599115dc64fedbe56c63a2863,0xbba8d68056871488d32b3f5295747adf5ff008f89873⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x875a685376cfa19590052fc9232463ad4dcfc040e0625a,0x86e949edbc331b58a5813447d7fa9f8a5bb53753d18430,0x7c6436698cbd035f157bc0a5eb1cef6f7e7eed13f5d,0xe3560b2ad512d13230172249b684547c511cef12d31,0xbba8d68056871488d32b3f5295747adf5ff008f89873⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x875a685376cfa19590052fc9232463ad4dcfc040e0625a,0x870007e7582fe8573580f7709bc5bf290bc5ba46d9a7f0,0,0x61509b1eb6611c918f26e24cd647bd861f195de2ed0c,0xbba8d68056871488d32b3f5295747adf5ff008f89873⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x875a685376cfa19590052fc9232463ad4dcfc040e0625a,0x8707d0e9bfdfa78f703c29e7491de59d334fb651d18430,0x73d00f597160878d7deecdd844d451ae6cf1c23eb8c,0x54b701bf0e3146b5b88fddaeca0d15d28d5206f9bb50,0xbba8d68056871488d32b3f5295747adf5ff008f89873⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x875a685376cfa19590052fc9232463ad4dcfc040e0625a,0x8724cb0af75c70a772aba10da182612115f75cdceb8430,0,0x71ab05956a896899180b9124db422a3e288e77896982,0xbba8d68056871488d32b3f5295747adf5ff008f89873⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x875a685376cfa19590052fc9232463ad4dcfc040e0625a,0x872c1561bb7c82a6f5df337492436d6070b87d53d18430,0x6f85fbd163b249a4b228547171b002cde42b2cd41a3,0x50f630a80238d08a06423374d14d50ce15a4443c7095,0xbba8d68056871488d32b3f5295747adf5ff008f89873⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x875a685376cfa19590052fc9232463ad4dcfc040e0625a,0x87334699b7f1f2f98aa4e8d36b1f4ea798d2ad53d18430,0xe3560b2ad512d13230172249b684547c511cef12d30,0xf8c86cd3197a06be2af7814bd639dedefcfdda27ebc,0xbba8d68056871488d32b3f5295747adf5ff008f89873⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0x10789cebb9a75421c6d12e57a5aa24a5e4423dc260d26b,0x875a685376cfa19590052fc9232463ad4dcfc040e0625a,0x87404c787f07e3893cfb6f270769c25f461c7ff2f53230,0,0xa1a7c0178396bd357fc7ff5335685cae22bc1f223742,0xbba8d68056871488d32b3f5295747adf5ff008f89873⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0x10789cebb9a75421c6d12e57a5aa24a5e4423dc260d26b,0x875a685376cfa19590052fc9232463ad4dcfc040e0625a,0x87473808db32549ec685631ebdf100ff6941d1c3d18430,0x66f1d4c14855cdd31a9b61a3cb67650cd29e01fedd2,0x93fba1d5d7fb57df763f5c5b7464a1426ec322de5de3,0xbba8d68056871488d32b3f5295747adf5ff008f89873⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0x10789cebb9a75421c6d12e57a5aa24a5e4423dc260d26b,0x875a685376cfa19590052fc9232463ad4dcfc040e0625a,0x874e0bc0ffd5ce3d29bd0e47c5c9b7d5f452ad53d18430,0xd677d092ac081777ccc3b6153d1767dab6c92ed2f75,0x2a5b80df8718a35adc47eed765068ae946a9037cdda8,0xbba8d68056871488d32b3f5295747adf5ff008f89873⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x875a685376cfa19590052fc9232463ad4dcfc040e0625a,0x8760f9ed7e4beaed0193225d4566c41f4f2c2cea218430,0x66f1d4c14855cdd31a9b61a3cb67650cd29e01fedd2,0xad7375cda935e775b029cd2dfa0c35979ade3a076b43,0xbba8d68056871488d32b3f5295747adf5ff008f89873⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x875a685376cfa19590052fc9232463ad4dcfc040e0625a,0x876774e54913175e59c0f9d537d979acf52d2d53d18430,0xcde3a98290ab9ba63536c34796ceca19a53c03fdba4,0x8c79ffa7c00a6b8811a407e782e517397f679d63c86e,0xbba8d68056871488d32b3f5295747adf5ff008f89873⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x875a685376cfa19590052fc9232463ad4dcfc040e0625a,0x876dd988d42625e0a51b622986d5d02518d2ad53d18430,0x48eb4c08e8921c75882e0fd405693ce9152fec14874e,0x4a4272236cd88fce47dc15c42764958f3fedfac5d8db,0xbba8d68056871488d32b3f5295747adf5ff008f89873⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x875a685376cfa19590052fc9232463ad4dcfc040e0625a,0x87796cf9851d349943a12ee59ffb8c569669a16f7f7430,0x1ed46c61e2545cf938a288930d94f6edd71351ee538f,0x8e9f096bc6e18a7c7787449aec773ea9c3cae81917b4,0xbba8d68056871488d32b3f5295747adf5ff008f89873⟩,⟨0xdb9d819c560c61c25ae51490a0dc934e8e1de21fb5a04,0xf193a82bf840d1ef63fbfd057dbf6ed66920df22e1637,0x875a685376cfa19590052fc9232463ad4dcfc040e0625a,0x877f93b2ba9843c8da54b26c7b1e6eac0afc94d3d18430,0x24fee87575fed5f7dd8fd716dd1928509bb0c8b79778,0x5d4b28cf298dc287501cd07c7055b3939edf31cef868,0xbba8d68056871488d32b3f5295747adf5ff008f89873⟩,⟨0x175588f89c57b72fd9a856fc2ab1094058b32cd35e7f6d,0x18b4eb61967afe32aa39c583787f36f8d6635ca3913ba0,0x882742e222a0124507db8d5e9a3f2dea27c45655782b06,0x89427101b5c7bd1978cf2cda6489dc1118d2ad53d18430,0x11d3e12d78dc314f8ef0e8935d8ee7d538795d0322f66,0x1214385271a966f032e189b063ee0874607cffc46240b,0x6b3be84956040bbbe661db0a9e8bb3ed5b6497697bb⟩,⟨0x175588f89c57b72fd9a856fc2ab1094058b32cd35e7f6d,0x18b4eb61967afe32aa39c583787f36f8d6635ca3913ba0,0x8831a43aacdfbbe5562a7b522c0a0bda5c7c510ec2a606,0x89427101b5c7bd1978cf2cda6489dc1118d2ad53d18430,0x11d3e12d78dc314f8ef0e8935d8ee7d538795d0322f66,0x1214385271a966f032e189b063ee0874607cffc46240b,0x11284e2036b8f7a32f19e59b4c913b82231a55aa7a31⟩,⟨0x175588f89c57b72fd9a856fc2ab1094058b32cd35e7f6d,0x18b4eb61967afe32aa39c583787f36f8d6635ca3913ba0,0x883be1cee3d4f252eafdfc0fb7cf1e1c2d159a66c2a606,0x89427101b5c7bd1978cf2cda6489dc1118d2ad53d18430,0x11d3e12d78dc314f8ef0e8935d8ee7d538795d0322f66,0x11d82b4100e9df8d77bcaf0cc4620c24190223988d950,0x17976b6c4b3e548060c39bb58947b1d2f04435ca6803⟩,⟨0x15f6268fa234702d0916e874dce2db87db02fd032bc339,0x175588f89c57b72fd9a856fc2ab1094058b32cd35e7f6d,0x88584711a1861d5aaebf1a2ff73ab08a355bd9c83aa606,0x89427101b5c7bd1978cf2cda6489dc1118d2ad53d18430,0xea09c9af6a7311edee7d3ffa606d0fbb26d338896abd,0x102b3b9fdb91cf5e882327a099e7dd546394913ae7a64,0x18a9f04e4ea9e3fa93b53a0f3e10c58b1275db250fa6⟩,⟨0x15f6268fa234702d0916e874dce2db87db02fd032bc339,0x175588f89c57b72fd9a856fc2ab1094058b32cd35e7f6d,0x8861ff8551b0e004b303dd63e2e6c0deae5d5a66c2a606,0x89427101b5c7bd1978cf2cda6489dc1118d2ad53d18430,0xe9c52876e9982e0f61c0d863f33acacd1e46cf32c0d5,0xf90d0e0b9a54ea9cb7b3e8e2436c23cd058a437e95a9,0x18654f15cdcf001c06f8d278d0de809d09e971ce65bd⟩]
noncomputable def archiveScan (i : ℕ) :=
  confirm (fun a => confirm (bridge a) reservoirs) (ridges (front i))
end Pen
namespace Pen
noncomputable def vetted (i : ℕ) := eastOK i && archiveScan i
noncomputable def ware (j : ℕ) :=
  westOK j && confirm (fun u => covers u.data reservoirs) (lakes (rear j))
def SoundRows (f : ℕ → Bool) (a b : ℕ) : Prop := ∀ i : ℕ, a ≤ i → i < b → f i = true
lemma chartRows (f : ℕ → Bool) (a b : ℕ)
    (h : allTo (fun i => f (a+i)) (b-a)) : SoundRows f a b := by
  intro i hi ht
  have r := allTo_ok h (i:=i-a) (by omega)
  rwa [Nat.add_sub_of_le hi] at r
lemma SoundRows.join {f : ℕ → Bool} {a b c : ℕ} (h : SoundRows f a b) (g : SoundRows f b c) :
    SoundRows f a c := by
  intro i lo hi
  rcases le_or_gt b i with q|q
  · exact g i q hi
  · exact h i lo q
end Pen
namespace Pen
open OMA.S_oeis_a373421
variable {p q n i j x y k t : ℕ} {f g u v : Level → ℕ}
lemma unison (W : Region n (rear j).c (blue y)) (ep : eastOK i) (wp : westOK j)
    (A : At n p (red x) (front i).w k) (B : At n p (blue y) (rear j).w t)
    (l : lifted n k) (r : lifted n t) (h : excess n k<radius n) (z : excess n t<radius n) :
    k=t := by
  simp only [eastOK,westOK,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at ep wp
  have b0 : 54 ≤ (front i).w.b+(red x).b :=
    ep.1.1.2.ge.trans (Nat.le_add_right _ _)
  have bb : (front i).w.b+(red x).b≤(rear j).w.b+(blue y).b := by
    change (front i).w.b+0 ≤ (rear j).w.b+y
    rw [ep.1.1.2,add_zero]
    exact wp.1.1.2.trans (Nat.le_add_right _ _)
  have room : 4*(2^64*3^((rear j).w.b+(blue y).b))≤radius n := by
    change 4*(2^64*3^((rear j).w.b+y))≤radius n
    rw [pow_add,← mul_assoc (2^64),← mul_assoc 4,← sz_blue y]
    exact (Nat.mul_le_mul_right _ wp.1.2).trans W.lo
  exact stationary W.pos W.bad b0 bb room A B l r h z
set_option maxHeartbeats 2400000 in
lemma combine (hi : i<32) (hj : j<20) (E : Region n (front i).c (red x))
    (W : Region n (rear j).c (blue y)) (ep : eastOK i) (supply : ware j) (crs : archiveScan i)
    (s : Within wide (2^x) (3^y))
    (F : ∀ a, At n p (red x) a (f a)) (G : ∀ a, At n q (red x) a (g a))
    (U : ∀ a, At n p (blue y) a (u a)) (V : ∀ a, At n q (blue y) a (v a))
    (pq : p≠q) (ord : u (rear j).v ≤ v (rear j).v) : False := by
  rw [ware,Bool.and_eq_true] at supply
  have wp := supply.1
  obtain ⟨e,c,hc,ce⟩ := eastern hi E ep F G pq
  obtain ⟨w,d,hd,dw⟩ := western hj W wp U V pq ord
  have a := unison W ep wp (F _) (U _) e.left w.left e.lo w.lo
  have b := unison W ep wp (G _) (V _) e.right w.right e.hi w.hi
  rw [← a,← b] at dw
  have qq : covers d.data reservoirs := confirm_ok (f:=fun u : Basin => covers u.data reservoirs)
    (x:=d) supply.2 hd
  obtain ⟨b',yy,dw'⟩ := covers_ok (u:=reservoirs) dw qq
  unfold archiveScan at crs
  have hh : confirm (bridge c) reservoirs :=
    confirm_ok (f:=fun a => confirm (bridge a) reservoirs) (x:=c) crs hc
  have bb := confirm_ok hh yy
  exact E.bad (bridge_ok ce dw' e.left e.right s bb)
lemma bands (rel : relevant n) (bad : ¬ IsRepresentable n) (big : edge 181≤radius n)
    (east : SoundRows vetted 0 32) (west : SoundRows ware 0 20) : False := by
  obtain ⟨x,y,i,j,hi,hj,E,W,s⟩ := scales rel bad big
  have ep := east i (by omega) hi
  rw [vetted,Bool.and_eq_true] at ep
  have wp := west j (by omega) hj
  obtain ⟨f,F⟩ := roots n 0 (by decide)
  obtain ⟨g,G⟩ := roots n 1 (by decide)
  let f1 := fun a : Level => f (a.a+x) a.b
  let g1 := fun a : Level => g (a.a+x) a.b
  let f2 := fun a : Level => f a.a (a.b+y)
  let g2 := fun a : Level => g a.a (a.b+y)
  have F1 : ∀ a, At n 0 (red x) a (f1 a) := fun _ => F _ _
  have G1 : ∀ a, At n 1 (red x) a (g1 a) := fun _ => G _ _
  have F2 : ∀ a, At n 0 (blue y) a (f2 a) := fun _ => F _ _
  have G2 : ∀ a, At n 1 (blue y) a (g2 a) := fun _ => G _ _
  rcases le_total (f2 (rear j).v) (g2 (rear j).v) with ord|ord
  · exact combine hi hj E W ep.1 wp ep.2 s F1 G1 F2 G2 (by decide) ord
  · exact combine hi hj E W ep.1 wp ep.2 s G1 F1 G2 F2 (by decide) ord
lemma terminal (finite : Done 8 181) (east : SoundRows vetted 0 32) (west : SoundRows ware 0 20) :
    OMA.R_oeis_a373421_R1_H2_R1_H2_R1.H2 := by
  intro n lo z
  have rel : relevant n := ⟨lo,z⟩
  by_contra bad
  rcases lt_or_ge (radius n) (edge 181) with c|c
  · refine finite n rel bad ?_ c
    have x : 24*98000 < edge 8 ^ 2 → False := by decide +kernel
    by_contra! r
    have y := (rad_le n).trans_lt
      (Nat.pow_lt_pow_left r (by decide : 2≠0))
    exact x (lt_trans (by omega) y)
  exact bands rel bad c east west
end Pen
namespace Pen
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 30000 in
theorem assembled :
    SoundRows ware 0 20 ∧ SoundRows vetted 0 32 ∧ Done 8 181 := by
  refine ⟨?_,?_,?_⟩
  · refine (SoundRows.join (b:=10) (SoundRows.join (b:=5) (SoundRows.join (b:=2) (SoundRows.join (b:=1) ?_ ?_)
          (SoundRows.join (b:=3) ?_ (SoundRows.join (b:=4) ?_ ?_)))
         (SoundRows.join (b:=7) (SoundRows.join (b:=6) ?_ ?_)
          (SoundRows.join (b:=8) ?_ (SoundRows.join (b:=9) ?_ ?_))))
        (SoundRows.join (b:=15) (SoundRows.join (b:=12) (SoundRows.join (b:=11) ?_ ?_)
          (SoundRows.join (b:=13) ?_ (SoundRows.join (b:=14) ?_ ?_)))
         (SoundRows.join (b:=17) (SoundRows.join (b:=16) ?_ ?_)
          (SoundRows.join (b:=18) ?_ (SoundRows.join (b:=19) ?_ ?_)))))
    · exact chartRows ware 0 1 (by decide +kernel)
    · exact chartRows ware 1 2 (by decide +kernel)
    · exact chartRows ware 2 3 (by decide +kernel)
    · exact chartRows ware 3 4 (by decide +kernel)
    · exact chartRows ware 4 5 (by decide +kernel)
    · exact chartRows ware 5 6 (by decide +kernel)
    · exact chartRows ware 6 7 (by decide +kernel)
    · exact chartRows ware 7 8 (by decide +kernel)
    · exact chartRows ware 8 9 (by decide +kernel)
    · exact chartRows ware 9 10 (by decide +kernel)
    · exact chartRows ware 10 11 (by decide +kernel)
    · exact chartRows ware 11 12 (by decide +kernel)
    · exact chartRows ware 12 13 (by decide +kernel)
    · exact chartRows ware 13 14 (by decide +kernel)
    · exact chartRows ware 14 15 (by decide +kernel)
    · exact chartRows ware 15 16 (by decide +kernel)
    · exact chartRows ware 16 17 (by decide +kernel)
    · exact chartRows ware 17 18 (by decide +kernel)
    · exact chartRows ware 18 19 (by decide +kernel)
    · exact chartRows ware 19 20 (by decide +kernel)
  · refine (SoundRows.join (b:=16) (SoundRows.join (b:=8) (SoundRows.join (b:=4) (SoundRows.join (b:=2) (SoundRows.join (b:=1) ?_ ?_)
           (SoundRows.join (b:=3) ?_ ?_))
          (SoundRows.join (b:=6) (SoundRows.join (b:=5) ?_ ?_)
           (SoundRows.join (b:=7) ?_ ?_)))
         (SoundRows.join (b:=12) (SoundRows.join (b:=10) (SoundRows.join (b:=9) ?_ ?_)
           (SoundRows.join (b:=11) ?_ ?_))
          (SoundRows.join (b:=14) (SoundRows.join (b:=13) ?_ ?_)
           (SoundRows.join (b:=15) ?_ ?_))))
        (SoundRows.join (b:=24) (SoundRows.join (b:=20) (SoundRows.join (b:=18) (SoundRows.join (b:=17) ?_ ?_)
           (SoundRows.join (b:=19) ?_ ?_))
          (SoundRows.join (b:=22) (SoundRows.join (b:=21) ?_ ?_)
           (SoundRows.join (b:=23) ?_ ?_)))
         (SoundRows.join (b:=28) (SoundRows.join (b:=26) (SoundRows.join (b:=25) ?_ ?_)
           (SoundRows.join (b:=27) ?_ ?_))
          (SoundRows.join (b:=30) (SoundRows.join (b:=29) ?_ ?_)
           (SoundRows.join (b:=31) ?_ ?_)))))
    · exact chartRows vetted 0 1 (by decide +kernel)
    · exact chartRows vetted 1 2 (by decide +kernel)
    · exact chartRows vetted 2 3 (by decide +kernel)
    · exact chartRows vetted 3 4 (by decide +kernel)
    · exact chartRows vetted 4 5 (by decide +kernel)
    · exact chartRows vetted 5 6 (by decide +kernel)
    · exact chartRows vetted 6 7 (by decide +kernel)
    · exact chartRows vetted 7 8 (by decide +kernel)
    · exact chartRows vetted 8 9 (by decide +kernel)
    · exact chartRows vetted 9 10 (by decide +kernel)
    · exact chartRows vetted 10 11 (by decide +kernel)
    · exact chartRows vetted 11 12 (by decide +kernel)
    · exact chartRows vetted 12 13 (by decide +kernel)
    · exact chartRows vetted 13 14 (by decide +kernel)
    · exact chartRows vetted 14 15 (by decide +kernel)
    · exact chartRows vetted 15 16 (by decide +kernel)
    · exact chartRows vetted 16 17 (by decide +kernel)
    · exact chartRows vetted 17 18 (by decide +kernel)
    · exact chartRows vetted 18 19 (by decide +kernel)
    · exact chartRows vetted 19 20 (by decide +kernel)
    · exact chartRows vetted 20 21 (by decide +kernel)
    · exact chartRows vetted 21 22 (by decide +kernel)
    · exact chartRows vetted 22 23 (by decide +kernel)
    · exact chartRows vetted 23 24 (by decide +kernel)
    · exact chartRows vetted 24 25 (by decide +kernel)
    · exact chartRows vetted 25 26 (by decide +kernel)
    · exact chartRows vetted 26 27 (by decide +kernel)
    · exact chartRows vetted 27 28 (by decide +kernel)
    · exact chartRows vetted 28 29 (by decide +kernel)
    · exact chartRows vetted 29 30 (by decide +kernel)
    · exact chartRows vetted 30 31 (by decide +kernel)
    · exact chartRows vetted 31 32 (by decide +kernel)
  · refine (Done.glue (b:=94) (Done.glue (b:=51) (Done.glue (b:=29) (Done.glue (b:=18) (Done.glue (b:=13) (Done.glue (b:=10) (Done.glue (b:=9) ?_ ?_)
             (Done.glue (b:=11) ?_ (Done.glue (b:=12) ?_ ?_)))
            (Done.glue (b:=15) (Done.glue (b:=14) ?_ ?_)
             (Done.glue (b:=16) ?_ (Done.glue (b:=17) ?_ ?_))))
           (Done.glue (b:=23) (Done.glue (b:=20) (Done.glue (b:=19) ?_ ?_)
             (Done.glue (b:=21) ?_ (Done.glue (b:=22) ?_ ?_)))
            (Done.glue (b:=26) (Done.glue (b:=24) ?_ (Done.glue (b:=25) ?_ ?_))
             (Done.glue (b:=27) ?_ (Done.glue (b:=28) ?_ ?_)))))
          (Done.glue (b:=40) (Done.glue (b:=34) (Done.glue (b:=31) (Done.glue (b:=30) ?_ ?_)
             (Done.glue (b:=32) ?_ (Done.glue (b:=33) ?_ ?_)))
            (Done.glue (b:=37) (Done.glue (b:=35) ?_ (Done.glue (b:=36) ?_ ?_))
             (Done.glue (b:=38) ?_ (Done.glue (b:=39) ?_ ?_))))
           (Done.glue (b:=45) (Done.glue (b:=42) (Done.glue (b:=41) ?_ ?_)
             (Done.glue (b:=43) ?_ (Done.glue (b:=44) ?_ ?_)))
            (Done.glue (b:=48) (Done.glue (b:=46) ?_ (Done.glue (b:=47) ?_ ?_))
             (Done.glue (b:=49) ?_ (Done.glue (b:=50) ?_ ?_))))))
         (Done.glue (b:=72) (Done.glue (b:=61) (Done.glue (b:=56) (Done.glue (b:=53) (Done.glue (b:=52) ?_ ?_)
             (Done.glue (b:=54) ?_ (Done.glue (b:=55) ?_ ?_)))
            (Done.glue (b:=58) (Done.glue (b:=57) ?_ ?_)
             (Done.glue (b:=59) ?_ (Done.glue (b:=60) ?_ ?_))))
           (Done.glue (b:=66) (Done.glue (b:=63) (Done.glue (b:=62) ?_ ?_)
             (Done.glue (b:=64) ?_ (Done.glue (b:=65) ?_ ?_)))
            (Done.glue (b:=69) (Done.glue (b:=67) ?_ (Done.glue (b:=68) ?_ ?_))
             (Done.glue (b:=70) ?_ (Done.glue (b:=71) ?_ ?_)))))
          (Done.glue (b:=83) (Done.glue (b:=77) (Done.glue (b:=74) (Done.glue (b:=73) ?_ ?_)
             (Done.glue (b:=75) ?_ (Done.glue (b:=76) ?_ ?_)))
            (Done.glue (b:=80) (Done.glue (b:=78) ?_ (Done.glue (b:=79) ?_ ?_))
             (Done.glue (b:=81) ?_ (Done.glue (b:=82) ?_ ?_))))
           (Done.glue (b:=88) (Done.glue (b:=85) (Done.glue (b:=84) ?_ ?_)
             (Done.glue (b:=86) ?_ (Done.glue (b:=87) ?_ ?_)))
            (Done.glue (b:=91) (Done.glue (b:=89) ?_ (Done.glue (b:=90) ?_ ?_))
             (Done.glue (b:=92) ?_ (Done.glue (b:=93) ?_ ?_)))))))
        (Done.glue (b:=137) (Done.glue (b:=115) (Done.glue (b:=104) (Done.glue (b:=99) (Done.glue (b:=96) (Done.glue (b:=95) ?_ ?_)
             (Done.glue (b:=97) ?_ (Done.glue (b:=98) ?_ ?_)))
            (Done.glue (b:=101) (Done.glue (b:=100) ?_ ?_)
             (Done.glue (b:=102) ?_ (Done.glue (b:=103) ?_ ?_))))
           (Done.glue (b:=109) (Done.glue (b:=106) (Done.glue (b:=105) ?_ ?_)
             (Done.glue (b:=107) ?_ (Done.glue (b:=108) ?_ ?_)))
            (Done.glue (b:=112) (Done.glue (b:=110) ?_ (Done.glue (b:=111) ?_ ?_))
             (Done.glue (b:=113) ?_ (Done.glue (b:=114) ?_ ?_)))))
          (Done.glue (b:=126) (Done.glue (b:=120) (Done.glue (b:=117) (Done.glue (b:=116) ?_ ?_)
             (Done.glue (b:=118) ?_ (Done.glue (b:=119) ?_ ?_)))
            (Done.glue (b:=123) (Done.glue (b:=121) ?_ (Done.glue (b:=122) ?_ ?_))
             (Done.glue (b:=124) ?_ (Done.glue (b:=125) ?_ ?_))))
           (Done.glue (b:=131) (Done.glue (b:=128) (Done.glue (b:=127) ?_ ?_)
             (Done.glue (b:=129) ?_ (Done.glue (b:=130) ?_ ?_)))
            (Done.glue (b:=134) (Done.glue (b:=132) ?_ (Done.glue (b:=133) ?_ ?_))
             (Done.glue (b:=135) ?_ (Done.glue (b:=136) ?_ ?_))))))
         (Done.glue (b:=159) (Done.glue (b:=148) (Done.glue (b:=142) (Done.glue (b:=139) (Done.glue (b:=138) ?_ ?_)
             (Done.glue (b:=140) ?_ (Done.glue (b:=141) ?_ ?_)))
            (Done.glue (b:=145) (Done.glue (b:=143) ?_ (Done.glue (b:=144) ?_ ?_))
             (Done.glue (b:=146) ?_ (Done.glue (b:=147) ?_ ?_))))
           (Done.glue (b:=153) (Done.glue (b:=150) (Done.glue (b:=149) ?_ ?_)
             (Done.glue (b:=151) ?_ (Done.glue (b:=152) ?_ ?_)))
            (Done.glue (b:=156) (Done.glue (b:=154) ?_ (Done.glue (b:=155) ?_ ?_))
             (Done.glue (b:=157) ?_ (Done.glue (b:=158) ?_ ?_)))))
          (Done.glue (b:=170) (Done.glue (b:=164) (Done.glue (b:=161) (Done.glue (b:=160) ?_ ?_)
             (Done.glue (b:=162) ?_ (Done.glue (b:=163) ?_ ?_)))
            (Done.glue (b:=167) (Done.glue (b:=165) ?_ (Done.glue (b:=166) ?_ ?_))
             (Done.glue (b:=168) ?_ (Done.glue (b:=169) ?_ ?_))))
           (Done.glue (b:=175) (Done.glue (b:=172) (Done.glue (b:=171) ?_ ?_)
             (Done.glue (b:=173) ?_ (Done.glue (b:=174) ?_ ?_)))
            (Done.glue (b:=178) (Done.glue (b:=176) ?_ (Done.glue (b:=177) ?_ ?_))
             (Done.glue (b:=179) ?_ (Done.glue (b:=180) ?_ ?_))))))))
    · exact sheet 8
          [[4],[8],[11],[16],[21],[26],[32]]
          (by decide +kernel)
    · exact sheet 9
          [[4,4681170951],[6],[10],[15,587400193],[20,4798546183,6576931079,4060479495],[25,2047213575],[32,5805375493,3372679425,436470529,5905712129,4731437323,1560739847]]
          (by decide +kernel)
    · exact sheet 10
          [[4,2718236689,487194625,352453889,620889345],[8,252051969],[11,6241452055],[16,3892707841,386073601],[22,14428798987,9999679495],[28,1292370177,14395244557,7080443915],[32,7483031813]]
          (by decide +kernel)
    · exact sheet 11
          [[4,6929318657],[7],[11],[16,1879572487],[21],[27,27951300619,2047410433],[32,12851937537,23387506177]]
          (by decide +kernel)
    · exact sheet 12
          [[4,13103399681,34259599367],[8,12214011137,39661862919,29679485185],[11,46641184775],[16,3355771905],[21,16995648513,32313507847,1057097217,46322483205],[27],[32]]
          (by decide +kernel)
    · exact sheet 13
          [[4,5335418113,61505602561,38051315723],[7],[11],[16,76269748485],[21],[27,33974583553],[32,97744781317]]
          (by decide +kernel)
    · exact sheet 14
          [[4,111585657857,5403181057,2902787329,16794583301,172772426241],[7,91956510981,126098276357,61673766919,5133960961],[11,178694848517],[16,64878150145,62462231041,130543846657,990315521,537330689,158310531077,195874652167,161330429957,177201676295],[22,4546889217,8623752705,79524463617,186412302347,369493249],[27,25384714497,5234624513,7650543617,10368452609,187284718081,2181759489],[32]]
          (by decide +kernel)
    · exact sheet 15
          [[4],[8],[12],[16,159182946817],[21,14428734977,14428734977,6896418817],[27,348731410177,193375043841,1762394625],[32,416713277447]]
          (by decide +kernel)
    · exact sheet 16
          [[4,536972296205,235183734803,3255828481,475231945229,9228386561],[8,346383122693,481942636033,4949542657,496522493959,647500660743,490532570625,441173805057,117944614923,2181302017,679243088133,209414062087,686809612299,507444461575,206243102731,501471772679,17029138177,369451794693,488368766983,43034214667,507712439809,661039808525,380189212933,225570521095,522292363269,631193206795],[11,311469801489],[13,7349011457],[18],[22],[27],[32]]
          (by decide +kernel)
    · exact sheet 17
          [[4,431728820993,62898308353,421545246725],[7],[11,76454887425],[16],[22,597269545985,6024134657,76051580417,44023875073,665989022721,48973153793,41256288257,112743351809,37766627329,1310234312965],[28,586347905281,586347905281,578496168193,13154255361,878120402951],[32,1521056874503,33487456769]]
          (by decide +kernel)
    · exact sheet 18
          [[2,1891732619525,40198343169],[6],[10,1849419696641,1076460324097],[13,18287364353],[16,2681049516545,3225051594763],[22],[27,338833703169,115192694785,377001869317,49660889089],[32,2228619247629]]
          (by decide +kernel)
    · exact sheet 19
          [[4,594870992897],[7],[10,201394946049,177839734785],[13,82628053249],[18,164165192449,229395008257,260801956609,302778551041],[24],[29,3074241396993,3156818331137],[32]]
          (by decide +kernel)
    · exact sheet 20
          [[4,3594267265025,245803713793,203927782657,3362490548993,411847820545,629280082433],[8,3152523494657,10179090251789,7959129161733,5368726880517],[12],[16,4818971132417,11444646051853,404163267329],[21,12519277068299],[27,75497932801],[32]]
          (by decide +kernel)
    · exact sheet 21
          [[7810553,1391586968833],[6,19333393743879,49392258049,14505497724417,392989641729],[10],[14],[19,1602040301057],[22],[27],[32,27467793367057,21970235293703,38188031737869]]
          (by decide +kernel)
    · exact sheet 22
          [[3,29268826786049,821816001793,980813677825,1302769041409,1386520903681,1560467079169,456256719361,1526023323905,312091213825],[7,13796106373633,1029232004097,29527062021633,37145730416653,33389512166145,30214256788993,40994021179399,2128743631873,2212495494145,44510844289053,34489023793921,2678499511297,1030205605633,33852950183943],[10],[15,15373165527553,14178191540737,32843816569345,15161168626177,92560884737,202636198913,24942268841991,627082986497,16620685754881,43268290248711,883925386241,5580724043787,49018966245383,36813642334215],[23431664],[25,6954861986049,6577072636161],[32]]
          (by decide +kernel)
    · exact sheet 23
          [[4],[7],[10],[13],[18,40988434432513,75949468156167,107079139459335],[21,102129474994183,99410559369221,2952036548609,1526023520257],[27,118727258669061,46046932959489,49352916926721],[32,136319444713479,106527521505287]]
          (by decide +kernel)
    · exact sheet 24
          [[3,3422535748097,109308780284673,6754625586433,74746793492741,110567156416517,452030103553,76948299776261,112886438756357],[70294998,105097783738643,111665912546817,1646030881025,66311058227969,2630902615041,132943181053957,63754160373767,122661028824577,3332828301057,7028949126145,478134667009,143127217921,130194401984517,131148387975175,157324586254343,4056915643393,124860052080129,186707581273345,129722375012357,6255938898945,87943416054021,129859394469895,4538690701057,88576923730181,6107694849,63049835153921,97945371476231,76948299645447,127540112130055,127088016556037,4056915643393,10653985410049,4404154205953,124551318274055,14932024495105,129724857974795,56163929751559],[8],[11],[16],[21],[27,7636150585345,8810287269889,177567891324933],[32]]
          (by decide +kernel)
    · exact sheet 25
          [[4,111237171184385,233712458727435,21970235490315,16816609953025],[7],[11],[16],[20,1090688450561,413748394590213,11507778651649,21317232297473],[210885000,115635217891335,388194094153733,335657550872583,150819590045953,150819590045953,144215071195393],[29,530597610323981,4653613977345],[32,21970922114817,16166827919873]]
          (by decide +kernel)
    · exact sheet 26
          [[4],[8,463518692347649,7642559678209,529411612213255],[11,334078009213957],[16,48204986123265,204316192735239],[21,800251494989831],[27,88886916677889,376492958157569,14858859644929],[32]]
          (by decide +kernel)
    · exact sheet 27
          [[4],[7],[632655006,53702544785409,41948494364673],[16],[22],[27,762490142654721,784858332332289],[32,936663347298565]]
          (by decide +kernel)
    · exact sheet 28
          [[4],[7,1099357547135749,2613725636329479,923435687018503,76844666194945,1018268564914183],[11],[13],[18],[21],[27,109758192224257],[32,3114129523085313]]
          (by decide +kernel)
    · exact sheet 29
          [[4,157323628777729,316932834332929,347533771673857],[8],[12],[16],[21,173452088377345],[27],[32,3378703485830657,8336226412789767,1862301948510213]]
          (by decide +kernel)
    · exact sheet 30
          [[3,2214145669398533,5425595225407493,314189576798209,335630053539841,380160274464769,73454864695297,736402041864193],[7,9267892228521995,3486785247838213,3589916001634817,11697390794375179,7521324030428673,3914107314700293,3873367050092551,3734971056196097,7287015578537217,3662707108282373,267415201122049,6025169639899397,530376720780289,10281038573535243,8206154418749447,4012128466700801,3873367050092551,8771234674969345,10206554025951245,267415201122049,6420993825898757,952589185846273],[10],[13,1565634934210573,8687016170819329,8719254195343105,4293926690359041,5643697439571973,17594501566465,229384390116353,86726782944257,287058870669313,487951303115777,12639831592665095,5935947398774789],[5693895081,1443245227442183,2531112074805255],[20],[22],[28],[32]]
          (by decide +kernel)
    · exact sheet 31
          [[4],[7],[11],[16,15054592464977925],[21,27439491440115719,21421657085968389,660710742099457,1440089483052545,851279815512577,17101455330377735,16483639786995719,736402041929729,1786610648942081,332706271395841],[27,8617701389631495,240903459176961,172216463131137,154935393780225],[32,19876700457926923,1911762320822017]]
          (by decide +kernel)
    · exact sheet 32
          [[2,27432113053962241,1529635324035073,42635433306947595,1761380216014081],[17081685248,189293068812289,173452088573953,104668254437377,28566540351438855,23261444308993,31163683452748301,9700501366767627,247518866571521,2439456347655169,43029602202484747,1432400333376513,34326161137664005,2441092881908993,2867429169171457,1803133403795713,3344617215626241,2626694457068545,184490153740033,41741278292672523,31298660584980485,29944412636929,33631940927815687,261763024291585],[7,34960194947317765,47840360710735105,29776647385910529,31511411370491911,16172953998658049,45398339866001421,43143651032432663,33978433220116493,41676567245225991,29291668269826315,14410161982341125,42557659653341191,1138512901703425,125404170031873,15185862721339399,31465497246174465,25514154001921],[9],[14],[19],[22],[27,30083866397835275],[32]]
          (by decide +kernel)
    · exact sheet 33
          [[4],[7],[10],[13],[18],[51245055750,38955776229377025,44088425356331265,37948079189987329,39199996659762177,106105853712334859,42451678817357825,43765040089269249,101358033654644741,2645949887348737,2584506085212161,5699512769450497,3532900360524289],[27,49969707937104129],[32]]
          (by decide +kernel)
    · exact sheet 34
          [[2],[6,153625468411379723,2130358289434369,12224802744830977],[10],[13],[16,219183225222594567],[22],[27,23276641432109313,10007143122080769],[32]]
          (by decide +kernel)
    · exact sheet 35
          [[4,114481947637252865,112833459732153089],[7],[153735167257],[11],[13],[18],[23],[27],[32,378184701227106309,436074433864597509]]
          (by decide +kernel)
    · exact sheet 36
          [[2],[5],[8,93059560770561,413556435727614213,18107458070252545],[10],[13,364765062824133637,658525489463497729],[16],[21,970517676350767115],[27,14794354658968065],[461205501777,1147691435103944709],[32]]
          (by decide +kernel)
    · exact sheet 37
          [[2],[6],[10],[14],[18],[23,39709406541447169],[27],[32,945077711987146759,1754606875827109895]]
          (by decide +kernel)
    · exact sheet 38
          [[3,1970779657940828177,101408117990227969,110318749200285697,104829987154427905,93430250597646337,2575284256865452307,17239668519469057,10210225535975425,2232358143393793],[7,5772655594178305,69397159376718849,1892714869776515089,921378895487633921,14783420812625665,2093350836622196743,951000271316779015,1507979405293584645,90929995095084033,2082765333959213061,2719399444941504519,2806329094527057937,881930796974407687,957407692506597889,2877073692014215179,1931063724375282177,2712370001958010887,2205044753683055117,69353367890691841,2106909895619117063,135965991368788993,141454753414646785,2099880452635623431,2168938041545195531,171994788387752961,944036858019643399,2611313053884547085,2582039656306638861],[10],[13,8047350870970369,59475813260526593,24810014717707265,122307573119386625,128414706921903361],[1383616505335,2676067196763045895,3315359708925263879],[18],[19],[25],[32,1926572870065127431]]
          (by decide +kernel)
    · exact sheet 39
          [[4,1800472080498819077],[7],[10],[13],[18,140806591310269185,294212062232581889],[21,2727388723221435649,7928723880982872071,3490855314048483333,5776868915865190407,183824594617434113],[27,5484706136376672517,2504904816458006785,2471522936379736321,2426906769736663297,2389352154648609025,2296910025201090817,3081365568761430273,48781740267012609,44357786513179137,3216183996893692161,32090800227877377],[32,3930819484589490183,5484706136376672269]]
          (by decide +kernel)
    · exact sheet 40
          [[4150849516012,6645750749219395329,4781951554047574285,404500976358653953,434500355681157121,434500355681157121,413660212288290817,437731837535059969,388901409454030849,435558644212826113,370177843124502529,530553505810219009,518225434536510721,7565980374290137095,2446846142372446213,1683475010416803851,3502637336232067841,458737212345746689,7495067410779799565,408664392228340993,39709406541643777,769551288961865217,28464669113450497,24109839637020673,373677690456375307,5386273307492353,2732399119395258373],[4398046511104,9741327643107917831,9461432867459760133,9424631908603854853,2886469335141122053,21115886654324993,281131796745423873,261164271705788673,367263139618884609,184778715845236737,435409651795497217,441308256800608513,0xa8e9de197b190901,505832632820698113,0x8eb025e13023000b,8921000912175300613,288776111473694721,547407124713704449,81094313829467905,0xaa1bde197b1f0501,338848931591100417,317989916111935489],[7],[11],[16,4156289026646868481,9970870486615457803],[21,0xa01d89284f011801,0xa77c81cdb5041601],[27,1323959202064236801],[32,3047534836247166993]]
          (by decide +kernel)
    · exact sheet 41
          [[4],[8],[12,747498449761009665,664696292335222785,634834604496846849,516143475329662977,357508216154292225],[16],[12452548548043,751676316684390913,1214532478180460033,0x9da70f53491a0901,0x989e448909071501,293138368995530497,371388412521092865,1293850107768145409,320236744249971201,783092905746040321,1368126516270925313,1444992287540254465,1524309917127939841,663280189239263233,647550575892299777,1936014410352887297,603934624655671297],[23],[24],[26],[32]]
          (by decide +kernel)
    · exact sheet 42
          [[4,0xc25fa5e130240301,0xd39fdd7630091401,1630203976725103873,0x1204b04c97b270007],[8,0xe36ca5e130190a01,0x1484b04c97b250105,0x1ef2df0ce42011901,0x1e5cadabe74041701,0x1493373807b250105,587620662988637953,0x1edcadabe74041701,933310377029212161],[11],[15,0xe2415ccd86260201,0x15f167ccd86270005,0x14d0b007d25270005,0x2dd415ccd86260007,1068588626777671937,211931456913020161,0x2a63446f8e51c060d],[19],[22],[27],[32]]
          (by decide +kernel)
    · exact sheet 43
          [[1],[35184372088832,0x44f106f6404270007,0x44a5fa5e130270005,0x2fb23b131dd021901,0x3ca7f4aeaa726000b],[37357645644135],[9],[11],[16],[21,4576415956993970689],[27,0x2363663b1c6290101,0x2b0efafd6c6290101,0x2c63663b1c6290101],[32,0x662df27c01b011a01,0x576b22a4004200411]]
          (by decide +kernel)
    · exact sheet 44
          [[2],[6,1583156464580034571,0x89fb0ea4004280007,0xa089d89284f280201,0x9065ac2aa7101101,8004691124005376257,784382982354896641,0x9a56102aa7180c01,0x9065ac2aa7101101],[8],[10],[13,0xa937037922a270011],[17],[21],[112072936932410,0xac87f78eaec021a01],[32,2200263575973986817,848297432804033025]]
          (by decide +kernel)
    · exact sheet 45
          [[4],[7],[11],[16,0x92d6bd41561290201],[21,0x1611900a9be6011b01,0x849a1988f0a260401,0x965ccd6954a1e0901,0x918a4338b0a0b1501,0x95f81988f0a1e0901,0x1ca623788f0a150f01,1011359501198884865,4232772413087875073,9024886639979986945],[27,0x1363931dc077031a01,0xb4fa5fc0bd32b0101,0xa846c806aa72b0101,0xa940a9c6aa72b0101],[32,0xc216bd41561230601,5210811266880379649,5513160856243936001,0x1ef2b22a40042a0007,0x184fa5fc0bd32a0007]]
          (by decide +kernel)
    · exact sheet 46
          [[2,0x35b04ae9ed82b0005,0x17b3eead1332e0001,0x173caad15332e0001,0x161482d15332e0001,0x14b4aad15332e0001,0x10f2b22a4004290105],[4,0x191ce93fd9782b0005,4420926339619356673,2396313923477176321],[7,0x1e41416ad1332b0005,0x24edb915b0042a0007,0x24c08afab5782a0007,0x1db7f8806aa72b0005,0x1ced506195782b0005,0x25bd35b06aa729000b,0x13b698d19578290105,1475070073522751233,0x1bc08afab5782a0007,0xdb2116ad1331d0a01,0xd515afab5781d0a01,0xe72b22a40042b0005,0x1d8dc16ad1332a0007,0x1da1416ad1332b0005,0x1d7d35e625782a000b,0x252ad07198b329000b,0x23f2b22a40042a0007,0x158dc16ad133290105,0x1d08ed6cd6b3081701,0x141ce93fd978290105,0x1d72b22a40042b0005,0x1d21416ad1332a0007,0x1184d34da1f8270207,0xe515afab5781d0a01,0x1db7f8806aa7290011,0x2672b22a40042a0007,0xf9693fd978220701,0x1edab22a40042b0005,0x1d84d34da1f82a000b],[10],[336218810797236,0x10b83da562b8071801,0x2d78b55715332a0007,0x2c2c689d23882a0007,6985097896113144833],[13],[16,0x2f61482d153328010b,0x2584d34da1f82b0005,0x25b6dbb315782b0007,0x5eb915195782b0007],[22],[27],[32]]
          (by decide +kernel)
    · exact sheet 47
          [[4,0x186e0a981533290301,0x2f60a981533260501],[7],[11,0x46d2782ea902f0001,0x78f98d195782f0001],[14],[18],[23,0x2182cc241561151001,0x229f73541561280401,0x22ad6bd41561280401,0x25e9764005610d1501,0x2704ebd41561200901,0x5e611d0b073a2c0005,0x3e7d3ed6954a2d0005,0x2c3b645415612c000b,0x19dd98d195782c0007,0x2582cc241561151001,0x1a6f4656954a2c0007,0x28b3756954a2f0001,0x4c2d6bd415612c0007],[27,0x202735676f9c2d0101,0x2ae4a14478fc2d0101,0x10c64797b612c0201,0xfb9bd415612c0201,0xbd236415612c0201,0xad6bd415612c0201,9355966290321998337,8280945528140464641],[32,0x527d3ed6954a2d0005,0x5a61d09597a0021c01,0x5578257deabe2a010b,0x168097690be0c1601,0x370557deabe1f0a01,0x8868257deabe290111]]
          (by decide +kernel)
    · exact sheet 48
          [[1008656432391715],[4,0x6998b83c14ee2c0007,0x2f311ee784ee170f01,0x78d01b7deabe2b000b,0x6871492784ee2b000d,0x3ab276984ee141101,5519607508541374465,2428326964645330945,0x1435d9c94ee141101,1240702754573254657,0x44ec9ee094ee2d0007,0x6ec6db6c6f6e28020d,0x34588ae094ee2b0013,0xa4b0961c35021d01,0xcf2c78c665021d01,0x14b47161c35021d01,0x17808cf2c35021d01,0x7287f2784ee1c0c01],[8],[12],[15],[19,0xa402de86982a011d01],[22],[27],[32,0xa9bc8ae094ee2b001d]]
          (by decide +kernel)
    · exact sheet 49
          [[4,0x63d1cb4a15bd180f01,0x66ee1fca15bd2b0301,0x805ed78a1de021d01,0xcc5dc4e15bd151101,0x110e1fca15bd280501,0x12d5d978a1de031d01],[7],[10,0x11d6909469ef310001,0xcb18075f4a9310001,0xfc6cc9469ef310001,0xf558237f96f310001,0xb4db68814a9310001,0xd1b9d32041f310001,0xaee1fca15bd310001,0x9d6e3e814a9310001,0x7e1ecdc14a9310001],[13],[3025969297175152,0x8ba49e546942071a01,0x8fd8e0c296021a0e01,0x1132ea6c296022d0011,0x1980f19f7e2a92d0007,0x51736c296021f0b01],[20],[23],[29],[32]]
          (by decide +kernel)
    · exact sheet 50
          [[2,0x249d12bf849ee2d000b,0x172e1fca15bd290501],[6,0x1fbc8ae094ee2f0007,0xdf779a1d52e2061b01,0x1e1f4e2f81d49041c01,0xc7e28a181020b1801,0x15a37ec296021e0c01,0x1877f234db3d031d01,0x1920bcfa2f9d031d01,0x123143f2afe2031d01,0x1a092bb12f9d031d01,0x2c92f7ca15bd1e0c01,0x1a3143f2afe2041d01],[8],[11],[13],[16,0x3147fb4b3968c2e0007,0x317512216b01f2e0007,0x20e1fb4b3968c2f0005],[21,0x155c0deeb141f300005,0x2d81fb4b3968c2f0007],[27,0x1570c5b564ee250801,0x14dde45dc95bd200b01,0x3cbeb4ff2144d2d0013],[32]]
          (by decide +kernel)
    · exact sheet 51
          [[2],[9077907891525461,0x4748af5f7141f2f0007],[7],[8],[9],[14],[19],[23],[27],[32,0x772f6373a91b2300007,0x202f6373a91b2310005]]
          (by decide +kernel)
    · exact sheet 52
          [[2,0x2a677c1d1b2101601,0x469e066fa91b2310007,0x33183bcda982a131401,0x4817228dd1b22b0501,0x663023e86982a300007,0x3fc066fa91b22b0501,0x1b40c2a6982a181101,0x3d82de86982a2b0501],[4,0x810f6373a91b2310005,0x89bea43b018f9300007,0xa0c82de86982a300201],[7,0x6cdd6e1bf3aef031e01,0x6d1789c9b3aef031e01,0x6edd6e1bf3aef031e01,0x8148af5f7141f2f000d,0x4f7b4737018f92f0105,0x5b01fb4b3968c2f0105],[10],[13,0x51a61d09597a0320005,0xb361fb4b3968c300007,0x5437b22892440320005],[16,0x8a6a874c543eb081b01],[21,0x9361fb4b3968c310007,0x1825e65b2cf2041e01],[27233723674576390],[27,0xd8959610d9350310005,0x24cbdc3f405a022001],[32]]
          (by decide +kernel)
    · exact sheet 53
          [[3],[6],[10],[14],[18,0x93c72afa5a040310201,0x152f72afa5a040320005],[22,0x6e37fb050a6b350001],[27,0xa7f6a373a91b2330101,0xa8b0cb5fa9d32330101,0xa8f08533a91b2330101,0xa92f6373a91b2330101,0xccf42dc18f9320201],[32,0x11b2f6373a91b230010b,0x18462fe3948e76320007]]
          (by decide +kernel)
    · exact sheet 54
          [[2,0x1f462fe3948e76320007,0x178616db9e896360001,0x16263edb9e896360001,0x1732f58207496360001,0x160acd8207496360001,0x14aaf58207496360001],[4,0x18f7b4737018f9320007,0x37cded447496360001,0x32f6373a91b2360001,0x1960acd8207496320007,0x1e63edb9e896360001,0x1b494eb3a52116081c01,0x6af58207496360001],[7,0x1e494eb3a52116081c01,0x263e63edb9e89631000b,0xcd8e9414f9615250a01,0x4354cc28c9452a0701,0xce7702cbf9615250a01,0x1cf2dcbd663615330005,0xeea856ce65fb20a1b01,0x25b833673a91b2320007,0x21b2f6373a91b231000d,0xd063b5ee018f9330007,0x19eda2c6647496200d01,0x1923bba85508e8022001,0x192e4854aa4ee8022001,0xd58e9414f9615250a01,0x25a3a11db9e896320007,0x193ccf401a4ee8022001,0x250c46bcf0c21531000b,0x18f2afa5a0402a0701,0x2432f6373a91b2320007,0x1d8ae3edb9e896320007,0x1e77b4737018f92e020d,0x1c0269e8061395320007,0x577e46d63615171301,0x1d32f6373a91b2320007,0x6a9745349716171301,0xfc46bcf0c2152a0701,0xc1fc6bcf0c215330007,0xe4a19322c9b66250a01,0x1b93ec34f7f0a6051e01,0x1b993bb14d36a6051e01,0x208269e806139531000d,0x95c9322c9b662a0701,0x1e5bd8da25f496101701,0xe58e9414f9615250a01,0x25b949322c9b66320007,0x5b2f6373a91b232000b,0xd8ae3edb9e896310013,0xfc46bcf0c2152a0701,0x1aae4854aa4ee8022001,0xd8269e8061395330007],[9],[81701171023729175],[12,0xcd84b71128960c1a01,0x2d60acd8207496320007,0x1059015869716141501,0xd840c2a497162f0401],[13,0x10a749322c9b662a0701,0x1e6f2e082c9b66300025],[14],[19],[25],[32]]
          (by decide +kernel)
    · exact sheet 55
          [[4],[7],[10,0x4b09b8299fbdd370001,0x4c61756863615370001],[14],[16],[20,0x67e5001300b7370001,0x465ccbd550a6b2d0601,0x5e603f7b050a6b33000b,0x311262c850a6b1a1201,0x2e8783e6cd313b320107,0x4ac3f7b050a6b2d0601,0xed596125a0401a1201,0x4e0f519850a6b2d0601,0x2bc72afa5a0402d0601,0x709ffd46647496340007,0x6467e5001300b7320107,0x1090dded55a040340007,0x5a28b7fb050a6b340005],[23,0x5a52162f76fa6b340005,0x6c3c72afa5a040340005],[27,0x21927687c43ac1350101,0x206a8d06844641350101,0xdc18b4a57240340201,0xcc2a3fa5a040340201],[245103513071187531,0x1fce5232a7fab042001,0x189ffd46647496350007],[32,0x8db4cbb17af3c733000b,0x4d07cb3ccf8324350005,0x8de0e7c5d88317340007,0x8c8130ebdb278733000b]]
          (by decide +kernel)
    · exact sheet 56
          [[1,0x8d0aad64463615340007,0x64a2048b32b317151501,0xff80138e987e022201,0x388130ebdb2787330105],[2,0x3af24d1e6e70c022201],[3],[7],[10],[14,0x3a0aad64463615340201,0x91d9edc85a190b1c01],[18],[22],[27,0x18671273e21d42360005,0x9f354d2882b317360005],[32]]
          (by decide +kernel)
    · exact sheet 57
          [[4],[7],[10,0x1113782e307198390001,0xd21d2454c9198390001,0xe23b76c333e9a390001,0xc299d0aa0f198390001,0xbd0199880f198390001,0xb755d8227f794390001,0xa6c4faaa0f198390001,0x890c92a3cf198390001],[13],[735310539213562600],[18],[20],[26],[32,0xdfbc7ccedd6e9a360007,0x218841bcd3c11210f01]]
          (by decide +kernel)
    · exact sheet 58
          [[3,0xd4b5951727f794191401,0x1a23d5d8227f794360007,0x21160bc6a72f79433010d,0x17b55d8227f794310501],[1152921504606846976],[7,0x172f53ccedd6e9a350105],[9],[11],[14,0x32b56ddbcd3c11330401],[18,0x1cf84d9dda460a022301],[22],[27,0x16e41d008423172d0801,0x8eface602b3171a1401,0x6018f8728c1067380005],[32]]
          (by decide +kernel)
    · exact sheet 59
          [[2205931617640687805,0x2db77e68ff5e110c1d01,0x3f145febcd3c111f1101,0x50356ddbcd3c11320501,0x3d6a47fe0e89881f1101,0x3a750a7f9dbf23320501,0x237b56ddbcd3c1137000d],[2305843009213693952],[7],[11],[16],[21,0x5c756ddbcd3c11310601,0x4fbb8f79c6eaf1032301],[27],[32,0x73c759ee8bd0988380007,0x7fe350bc1eda123380007]]
          (by decide +kernel)
    · exact sheet 60
          [[2,0x33d34b3957d0988370011,0x83f551c1b92e5a0380007,0x842c7a07a66e5a037000b,0x4355f7152da123330501,0x1ef372af17c50b201101],[3],[5,0x78ce5bfc1eda123380007,0x71c759ee8bd0988390005,0x793150bc1eda123380007,0x4308fee8bd0988280c01,0x30eef22ee42773022401,0x752f53ccedd6e9a380007,0x323e3e2ee42773022401,0x8308fee8bd0988280c01],[7,0x6e4735f554ebcbe0b1e01,0x812f53ccedd6e9a37000d,0x7f8f53ccedd6e9a37000d],[10],[13,0x564586b69233e221001,0x3311d2eb69233e350401,0xb72f53ccedd6e9a380007],[15,0x94711d2eb69233e390007,0x833f9949ec39fce052201],[18],[6617794852922063420],[25,0xdcc2f818a9f395022501,0x10442d7655f6a9b022501],[26],[32]]
          (by decide +kernel)
    · exact sheet 61
          [[4,0xd75ef14780f1ed211101,0x13dbb14018d1b8be131a01],[7],[10],[14],[17],[20,0x75c76589b1e38be3a0007],[26,0x12fc759ee8bd0988390105],[29,0xa7236115c41e8f33b0101,0xb3d34ca5b588f2f3b0101,0x206382e8bd09883a0201,0x1c759ee8bd09883a0201,0x20fc759ee8bd0988380013],[32]]
          (by decide +kernel)
    · exact sheet 62
          [[1,0x136d75e04f521b7c3b0005],[3,0x8fc759ee8bd09883b0005,0x2e350bc1eda1233e0001,0x14a91442e86ab1c3a000b,0x1babaffccd1b8f3e0001,0x9801fdc9319eb9c3b0005,0x61be67c23ff8f3e0001],[0x10000000000000000,0x19f1421331a034bf052301,0x1c69e32933faab1c3a0007,0xc6efefaaddd8f1c3b0005,0x144dec42e86ab1c2a0c01,0x1cf820f88d5aab1c3b0005,0x1d06a7e3fd5aab1c3b0005,0x21ae350bc1eda12339000d,0xd05f21753cb97883b0005,0x259fae2051eda12339000b,0x29a0c78176afff8f39000b,0xda0e8dffccd1b8f3b0007,0x23bcb267907aab1c39000b,0xd0efefaaddd8f1c3b0005,0x1dc139b9a47de3ed3a0007,0x1ee135cff5acd6ff3b0005,0xd1d85e61ddd8f1c3b0005,0x2736320f8c71ed320701,0x3e59d575c7ba63042401,0x1d2ae4ffe3c71ed171801,0x1f179e25dffff8f2a0c01,0x1e6225f92e0bf0f2a0c01,0x1dfa1942e86ab1c2a0c01,0x1e4dec42e86ab1c2a0c01,0x157c759ee8bd0988390105,0x1f365af9e86ab1c2a0c01,0x1e882baffccd1b8f3b0005,0x1589e32933faab1c390105],[7,0x1d1babaffccd1b8f3a0007,0xe5205cff5acd6ff2d0a01,0xc5ee82e5fb7d3ac3b0007,0x2a4672fff5acd6ff39000b,0x1e4135cff5acd6ff3b0005,0x2472f153200c61ac3a0007,0x38c5285acd6ff1f1301,0x1cc135cff5acd6ff3b0007,0x25c135cff5acd6ff39000b,0xe7c759ee8bd09883b0007,0xd882baffccd1b8f3b0007,0x5ac09733faab1c1f1301,0xfefefaaddd8f1c320701,0xe5ff4789b1e38be3b0007,0x27801fdc9319eb9c38010b,0xde974dab4fdd3ac3b0005],[9],[10],[12,0x85b9679f533014022601,0x8b9e3d9f533014022601,0x13f4dc11086ab1c1c1501,0x11f474af990bf0f1c1501,0xda8ace1790bf0f370401],[17],[22],[27,0xd3f9e9c01e38be1e1401,0x111b0f113b40dbe1e1401],[32]]
          (by decide +kernel)
    · exact sheet 63
          [[2],[0x20000000000000000],[7],[10],[14],[18],[21,0x22cab6320f8c71ed380401,0x24e76d01e5ca0fed0a2101,0x2606c09dff8c71ed1d1501,0x4c58aeb20f8c71ed3c0005,0x4c316a464765a1ed3c0005,0xfb9ce38f8c71ed221201,0x26cab6320f8c71ed380401,0x5c9f216fbf8c71ed380207,0x507532bf26afff8f3c0007,0x7058aeb20f8c71ed3c0007,0x26decf89b1e38be3f0001,0x25ff4789b1e38be3f0001,0x35ae7bf4c3fa1ed0f1e01],[26,0x665ff4789b1e38be3a0107,0x21c35bd834991a603d0101],[0x33a902c349373cc37,0x2b00d15621d9c4023d0101,0x7311b3e5744ed0593c0005],[32,0xf6818c334ee591022701,0x108300e334ee591022701,0x12834249ca004d1022701,0x198dabddc5bda521c1601]]
          (by decide +kernel)
    · exact sheet 64
          [[1],[5],[8,0x6d7870d386300a2b012701],[12],[15],[18],[21],[26],[32,0xa8b4ed92c96554023d0007]]
          (by decide +kernel)
    · exact sheet 65
          [[4],[7],[8],[10,0xca0d5666c1aa875410001,0xc4bdda117baa875410001,0x936c4486d2ea875410001],[0x9afb0849dba5b64aa],[15],[17],[23],[28,0xb2b4ed92c96554023f0101,0xbeb4ed92c96554023f0005],[32]]
          (by decide +kernel)
    · exact sheet 66
          [[2,0x1dd7c01fb732b829042701,0x1e244ed29245ab89042701,0x1e6fd5badd45ab89042701,0x6f6c55e7a5656a9131d01],[4],[7],[10],[12],[15,0x1d37ecfb1a915950151c01,0x159b07022b85d0ab022801],[20],[23],[27],[32]]
          (by decide +kernel)
    · exact sheet 67
          [[0x1d0f118dd92f122e04],[4,0x2bae7b7c68861053022901],[6],[10],[14],[17],[21],[26],[29],[32]]
          (by decide +kernel)
    · exact sheet 68
          [[1],[4],[7,0x6ce4e38d34f127d870b2301,0x7377eb3ca0f057924410005,0x73b206ea60f057924410005,0x76a4b2804523b0d87410005,0x766a96d28523b0d87410005,0x16b2804523b0d87380701,0x759368c9cf9255950410005,0x74a4b2804523b0d87400007,0x239368c9cf92559503e010d,0x999368c9cf9255950400007,0x3c5f82a6586f9d24380701,0x7b3368c9cf9255950410005],[10],[13,0xba9b1af7e69e54966400007,0x8f4f00522e17b1d71410005,0xab6c2d102c5d1c9073e010b,0x61dc60aca21c9072a1001,0x33cb408aca21c9073d0401,0x8093207e8090605b7052701,0x12775c2211055bf73d0401,0x652c960777eb6bf70f2101,0x911fb0da91055bf7221501,0x939368c9cf9255950410005,0x1453f82a6586f9d24410007],[15,0x962df6a1fe088e1a4410005],[0x572d34a98b8d368a11],[21],[23],[29],[32]]
          (by decide +kernel)
    · exact sheet 69
          [[2],[4],[7],[10],[14],[17,0x5584046da17a57924420007],[21,0x92826af21d02ce145102101,0x96ffb962840c56145231501,0x9b6d8fb2c40c56145360901,0x131aa84a5bd7e6c756032901,0x2d32a78c40c56145281201,0x93f8fb2c40c561453b0601,0x9a4bf61e4a7961453b0601,0x1690cf09ceb4cfc966420007,0x6a6338f7e69e54966420007,0xc5055e7b6d916145151e01,0x12d32a78c40c56145281201,0xa35eb48c60314966450001],[27,0x1300f8fb2c40c56145420007,0xa6db2b518be2d1966430101,0xa71f38624e9e54966430101,0xa7625af7e69e54966430101,0x2cec02dac2c536d5420201,0x28e27c6c35456145420201,0xb34ae716a0a653eca430101,0x24e6df2c40c56145420201,0x20f8fb2c40c56145420201,0x19dba0dbf5dae145420201,0x1613ca9840c56145420201,0x1258fb2c40c56145420201,0x8016e0fc4c56145420201],[32,0xb64d7b99ca6a8cca072701]]
          (by decide +kernel)
    · exact sheet 70
          [[1],[3,0x195f598d8d7067667a052801,0x78cbee251975693a171d01,0x103b2fa3b8865693a2a1101,0x29b1af7e69e54966460001,0x1916cd624c067dea460001,0x194b1d390d7f29c0c1420007,0x237df393b4f6effa41400017,0x58ff19d2b80e9ea460001],[4,0x10c8bb69bb8865693a430007,0x19c8a3d4d1fe9a19ea0d2301],[0x105879dfca2a7a39e39,0x263daf8f2dae64e9ea41000b,0x247193dd485ea42cc141000b,0x7b849af421eb4126042901,0x219b8f917fadfc50c1400017,0xd9daf8f2dae64e9ea430007,0x29a3a379b792067dea41000d,0x159e53fd624c067dea410107,0xd1193dd485ea42cc1430007,0xef4d7fd0730e4e9ea430007,0x298f9a54f73d787dea41000d,0x25201ac8b85ea42cc141000b,0x27c1ef40ef2245417141000b,0x1cc8a3d4d1fe9a19ea0d2301,0xfb849af421eb4126042901,0x1093716f5b3bab06a3a0701,0x10193dd485ea42cc13a0701,0x1d1daf8f2dae64e9ea420007,0x15bb9716261fbdea0c2401,0x193dd485ea42cc13a0701,0x2658aa1ea435ba85fa420007,0x2648bb69bb8865693a420007,0x157df393b4f6effa41410105,0xb11ec4b8865693a271301,0xa53b69bb8865693a3a0701,0xe2cb716f5b3bab06a430007,0x1d01ec8fb7ef2469ea420007,0x1cc8bb69bb8865693a430007,0x1fb849af421eb4126042901],[7,0x16121319149f6e50c1410105,0x1e526a63d093053187430005,0x1cc8bb69bb8865693a42000b],[10],[15],[20],[24],[28],[32]]
          (by decide +kernel)
    · exact sheet 71
          [[2],[5],[7],[10],[14],[16],[21,0x22ca47c6da17a57924400401,0x22d84046da17a57924400401,0x24f4f716b055437924122101,0x26065232ca17a57924251501,0x26144ab2ca17a57924251501,0x4627edd6b96f778f87420107,0x2c584046da17a5792444000b,0x12272e4223e7579242a1201,0xfb2e785a17a579242a1201,0x29647c6da17a579243d0601,0x10926f85a17a579242a1201,0x2a44046da17a579243d0601,0x58c9f4feab5bc09240f2301,0x26d84046da17a57924400401,0x50bbcadd98ebfb7924440007,0x30acab848a17a57924450005,0x3082bcd3f13b331b24450005,0x624471e3d093053187420107,0x2526a63d093053187470001,0x36871d416cad57924171e01,0x50926f85a17a579242a1201,0x6a44046da17a579243d0601,0x98c9f4feab5bc09240f2301],[0x31096d9f5e7f6eadab2,0x4c584046da17a57924430105],[27],[30],[32]]
          (by decide +kernel)
    · exact sheet 72
          [[3],[7,0x784c9480c70e64e9ea440007],[10],[13],[15],[19],[23],[27],[32]]
          (by decide +kernel)
    · exact sheet 73
          [[2],[4],[6],[8],[10],[14],[15],[20],[26],[32,0xbbaf97d3002a2697983f0601,0x14feb7a68982a269798470005,0x1881197c1cb8076e6f440301]]
          (by decide +kernel)
    · exact sheet 74
          [[2],[4],[6],[7,0xc396b2a608b0face8e470005],[10],[13],[16],[21],[23],[27],[31],[32]]
          (by decide +kernel)
    · exact sheet 75
          [[1],[2],[3],[7],[11],[15],[18],[21],[26],[30],[32,0x617c08737e29f5e3332480007]]
          (by decide +kernel)
    · exact sheet 76
          [[3,0x7d7c08737e29f5e3332480007,0x10068ddc54d6e18e8e4c0001],[0x40000000000000000000,0x9917a0c516f63632c5247000b,0x50acf4629a918b5259380c01,0xf0068ddc54d6e18e8e460025,0x9b0068ddc54d6e18e8e470011,0x941309e593b47477e5947000b,0x750068ddc54d6e18e8e480007,0x775da8629a918b5259380c01,0x78acf4629a918b5259380c01,0x88a5164810191f5852380c01],[7,0x39145b30ab071f5b2593b0a01,0x170068ddc54d6e18e8e48000b,0x246109e593b47477e5946010d,0x3d309e593b47477e59400701,0x176068ddc54d6e18e8e46010d],[10],[13,0x4134c5c4e3311355259122401,0x4367ee028d0191f5852251801,0x4cccbb6a9313dd64bf042d01,0x9b772d4110ee36726d2480007,0x6cdc91913336726d2321001,0x347b439913336726d2450401,0x1649a0c516f63632c52490007],[0x52bfe8fcef770ac51114,0x328d8a1c9ab7d6ba0a2470017,0x2da7650c940934d4590c2801],[18],[20],[26],[32]]
          (by decide +kernel)
    · exact sheet 77
          [[4],[7],[10],[14],[17],[21,0x2c96eafcfd336feeeb4d0001,0x92c6f5fb5e63830a9ac182101,0x17a1eadeea53d9fa00ff49000b,0xbabbbf9dc5d8dfa00ff480107,0x317b582056d0b0a9ac301201,0x192c96eafcfd336feeeb480107,0x1c1e2451700be630a9ac4a0007,0x41a5c7b2c56d0b0a9ac4a0007,0x169408feea53d9fa00ff4a0005,0x169e608c06cfd9fa00ff4a0005,0xa8e71eea53d9fa00ff4d0001,0xa568feea53d9fa00ff4d0001,0x1317b582056d0b0a9ac301201,0x19841abc056d0b0a9ac430601],[27,0x1b0541abc056d0b0a9ac4a0005,0x38cdabc056d0b0a9ac4a0201,0x2d2b2d004b50b0a9ac4a0201,0x292f8fc056d0b0a9ac4a0201,0xb2c96eafcfd336feeeb4b0101,0x21f95c0afc3688615c4a0201,0x1e2451700be630a9ac4a0201],[32,0xf0541abc056d0b0a9ac4a0007,0x295a0e1a8507878f8eb072c01]]
          (by decide +kernel)
    · exact sheet 78
          [[1],[3,0x186e4b6ff852dd1273704b0005,0x141acb6ff852dd127370440405,0x109bfd7623e8ab0bfc604a000b,0x19fc2ab486c1ff9eae4b4a0007,0xdd24c506c1ff9eae4b321101,0x1927873061072b2bd0604b0005,0x16a37a49a37f7eda4b4e0001,0x9e4800437ff1f5e4b4e0001,0x117be38a8a1bbb1fe0e0490105,0x19a481c8e9bd55c4cc604b0005],[0xf83fbaf6ce65204f3342,0x19dacb6ff852dd1273704a0007,0x12087d7623e8ab0bfc60490105],[4],[5,0x1e36a37a49a37f7eda4b4b0005,0x687665bf5b85769a4b0c2901,0x95d0d7ecfd4814ae4b142401,0x76fd512f5b85769a4b0c2901,0x7bf665bf5b85769a4b0c2901,0x1bbacb6ff852dd1273704a000b,0x1de51a589659c76752594a0007,0x1ccf0cca7f5f714358524a0007,0x1dd6936d2659c76752594a0007,0x22ce49c7d26a7f1f5e4b49000b],[0x100000000000000000000],[6,0x1c503ec3a30cdd1273704b0005,0x14558e3ff852dd127370490105,0x145acb6ff852dd127370490107,0x1c5f2bda3f76554829304b0005,0x146447e863616b127370490105,0x1235bd4257cd98373b2f1301,0x27be38a8a1bbb1fe0e048010b,0x9972651a92b9243d08023001,0x1cdacb6ff852dd1273704b0005],[7,0x70d426baf11e7f5188023001,0xcfbc0c29284071e418023001,0x6c720208eef8ac9cb440601],[11],[15,0xe651a589659c76752594a0201],[20],[25],[28],[32]]
          (by decide +kernel)
    · exact sheet 79
          [[3],[7],[10],[14],[16],[19,0x5e0010521450e34358524c0005,0x1e1b13c4fd2d55a158524c0007,0x5e296e868640e34358524c0005,0x6c7312d89659c76752594c0007,0x5e513c18275a23d292524c0005,0x3e5edc3ddc77b34358524b000d,0x116010a1659c7675259321201,0x2b11a589659c7675259450601,0x5997961a6f7ddf75259172301,0x4b84d709450e3435852450601,0x4c590521450e3435852450601,0x4dd9362e34dbab35852450601],[0x2e8bf30e46b2f60ed99cc,0x27de92026d3f8b5cca19072d01,0x1c4875bd7b59641da12042f01,0x21a19729689ec41da12042f01,0x25388d21450e34358524f0001,0x62811f29689ec41da12042f01],[24],[25],[27],[32]]
          (by decide +kernel)
    · exact sheet 80
          [[3,0x5ee36f35db88142e8747013101],[7,0x6826064b9247ff1f5e4b4c0007,0x384a88b15862ab8b4c604d0005,0x1f6a45f1862ab8b4c60440701,0x7826064b9247ff1f5e4b4c0007],[10],[13],[17,0x9a0de236dafa59f73a754d0005,0x906ecbf48c6c8c96d3f64d0005],[20],[23],[27],[32]]
          (by decide +kernel)
    · exact sheet 81
          [[2],[4],[7],[0x8ba3d92ad418e22c8cd6b],[10],[13],[18],[23,0x13315a2f6e7ed91e0eb2a013201],[27],[32]]
          (by decide +kernel)
    · exact sheet 82
          [[2],[4],[7],[10],[13],[15],[18],[22],[26],[0x1a2eb8b807c4aa685a6847],[32]]
          (by decide +kernel)
    · exact sheet 83
          [[1],[0x2000000000000000000000],[9],[13],[16],[19],[22],[27],[32,0x4eeab8dfd79dd4d6fa5f74f000d]]
          (by decide +kernel)
    · exact sheet 84
          [[1,0x4d57994fb49380eeabd08510005],[3,0xeab8dfd79dd4d6fa5f7540001,0x8b38f06a210ac786703540001,0x1e7ad7bbc9d2e162b03540001],[4],[7,0x319f71ba40899fe3243a8510005,0x3335122487ad1818d9fa8430a01,0x335b040633e75018d9fa8430a01,0x336f2dd247ad1818d9fa8430a01,0x73a93fde063382ac87fa8510005,0x3bc8f5b686d5d4d6fa5f7281b01,0x33aafd0ad30cd5d3b04b4510005,0x23bff1cad30cd5d3b04b44e0025,0x96b09d32179dd4d6fa5f74f000b,0x36a02db06a210ac786703510007,0x341f71ba40899fe3243a8510005,0x728366383b45768333c83082f01,0x19b7f723a28f203f2e83351301,0x55bff1cad30cd5d3b04b44f0105,0x748b38f06a210ac786703500007,0x3935122487ad1818d9fa8430a01,0x363d38f06a210ac786703510007,0x39bff1cad30cd5d3b04b4510007,0x3df71ba40899fe3243a8480701,0x5b5ff1cad30cd5d3b04b44f0105,0xa4922567fa28f203f2e834f000b],[10],[13,0x4030d2f18c94d073b04b41a2401,0x41fdca597851d5d3b04b42d1801,0x40b05661b6cdd66687fa81a2401,0xb2b1af6e7c31d627ecef3500007,0x436212619425d7c947fa82d1801,0xb5b406a9a4bdd3e002b03500007,0x15268115a0d5d1e2c2b0350000b,0x171af6e7c31d627ecef34d0401,0x6b8fb3c2e78d482bdbb84d0401,0xc38f39eb35e140475537043201,0xb374b86e14a8fdc27030c2d01],[0x4e8c2a28174dff390f38dc,0x46188542b081b8a6b7c284e010d],[15],[16],[18],[24],[27],[32]]
          (by decide +kernel)
    · exact sheet 85
          [[3],[5],[8],[10],[14],[17],[21,0x92d023f527724ed066371202101,0x930805f527724ed066371202101,0x978554658e7bd6d066371331501,0x9bbb48b5ce7bd6d066371460901,0x190952ab5ce7bd6d066371500105,0x179dcdac6a3eed3da4473a520005,0x190952ab5ce7bd6d066371500105,0x130cd0cb5ce7bd6d066371520005,0x18ff81906ade096d066371500105,0x320e37bce7bd6d066371381201,0x1302ffb06ade096d066371520005,0x358c57bce7bd6d066371381201,0x9c52ab5ce7bd6d0663714b0601,0x724e8966379ad28951e3e520007,0x171e6d7ac8e7bd6d0663714e0207,0x1c0cd0cb5ce7bd6d066371520007,0xa4d61f4dc2ed3da4473a550001,0xa157ff4dc2ed3da4473a550001,0xcd5f0eac14896d066371251e01,0x19c52ab5ce7bd6d0663714b0601],[27,0x19a157ff4dc2ed3da4473a500107,0x4551a5c293759d066371520201,0x3cdeab5ce7bd6d066371520201,0x313c2c9cdc3d6d066371520201,0x2d408f5ce7bd6d066371520201,0x2952ab5ce7bd6d066371520201,0x260a5ba78d2344be1371520201,0x2235510c9cd2ed066371520201,0x1e6d7ac8e7bd6d066371520201,0x13f1cea2b0a0d5866371520201],[32,0x17a157ff4dc2ed3da4473a510011]]
          (by decide +kernel)
    · exact sheet 86
          [[0xeba47e7845e9fdab2daa99,0x209404709e0bfd2dd8e87d51000b,0x177cedc1b9cb690be8a5e560001,0x16e4d82693b875abe8a5e560001,0x16136b3d12e975abe8a5e560001,0x1585002693b875abe8a5e560001,0x1710cfdc88b2cdf97d65e560001,0x162e77dbc998c801bd65e560001,0x15e8a7dc88b2cdf97d65e560001,0x14ce9fdbc998c801bd65e560001,0x1488cfdc88b2cdf97d65e560001,0x24d6a63a0c9ead7cd1c22e520007,0x2092e46c796b2fb1b5e44d520007,0x20a566ec796b2fb1b5e44d51000b],[3,0x145002693b875abe8a5e560001,0x8e9fdbc998c801bd65e560001,0x214c202ce21f7dcb12d44d51000b,0x48cfdc88b2cdf97d65e560001,0xd30bc58d43d02b612e0de510013,0x1914663fe74cc8801bd65e520007],[4,0x21c91ac56ad5a8640ed44d520007,0x18ab463e313f7af8f4c65e520007],[5,0x9ee9e1977ac36ef4c65e1c2401,0xe79b29ad3035b7a6c3c5023501],[9],[13],[18],[22],[27],[32]]
          (by decide +kernel)
    · exact sheet 87
          [[2],[4],[7],[10],[14],[17],[0x2c2ed7b68d1bdf90188ffd2],[21],[24],[30],[32]]
          (by decide +kernel)
    · exact sheet 88
          [[3,0x624f6d4f112fac801bd65e540007,0x42869594fe6fac801bd65e550007,0x4299774f112fac801bd65e550005,0x5b93d5b997afe2a8ed44d4f0501],[7,0x33246d5fc6e96eb8b528f2470a01,0x37bf6a3676216eb8b528f22c1b01,0x76b28910918f4db6c01659043401,0x7701997e518f4db6c01659043401,0x1790c3b4dcd3378ee922d033501,0x1a33eeca2e53378ee922d033501,0x1dd5a9a62e53378ee922d033501,0x21b3d5b997afe2a8ed44d4c0701],[11],[14,0x38ae80ee76a05ec88087af540201],[18],[22],[27],[32]]
          (by decide +kernel)
    · exact sheet 89
          [[2],[4],[6],[8],[9],[10],[15],[20],[24],[29],[32]]
          (by decide +kernel)
    · exact sheet 90
          [[1],[3,0x2126a2529784db780c2dc91560007,0x1d8026b1ee4eb6bce0fdea2550105,0x6e3791065ba6bce0fdea23e1101,0x1933b9212f91cb780c2dc91560007,0x6502689325cf329e7ce1a3e1101,0xde45904e31affd64fdea2232201,0x4bb0baa7c9aee232f1ea2102e01,0x26e553bab90a44d45acc0956000b],[5],[7,0x1c4d09f9c1703aacb38753f033601,0x1ebd10d6821c64fd501d23c570005],[10],[13,0x130cd78d780120d9b24d0530401,0x24d510d6821c64fd501d23c570005,0x50bf65143c0e0ec33cbd70570007],[15],[20],[23],[0x18da5956af5fadc10dd0fe7a],[27],[32]]
          (by decide +kernel)
    · exact sheet 91
          [[3],[7],[10],[14],[18],[23],[27,0x29e626e83851459d64fdea2590101,0x29f72a2c6900265d64fdea2590101,0x2a07f2d1cf00265d64fdea2590101,0x2a367ccccf2e265d64fdea2590101,0x2a466b41cf00265d64fdea2590101,0x2a5622d1cf00265d64fdea2590101,0x2a72983b102bd05d64fdea2590101,0x2a81b7941f00265d64fdea2590101,0x1a07d8dbaa844d45acc09580201],[32]]
          (by decide +kernel)
    · exact sheet 92
          [[1,0x4d7e7bdbfdbd58b7e26c3c5580007],[3,0xd622d1cf00265d64fdea25c0001,0x7f72618a12b290b9f1d065c0001,0x1bfc721c95e88146029065c0001],[4],[7,0x91ab38492097f819f0b8da557000b,0x33541fce021ea334ec3e1a54b0a01,0x338e3b7bc21ea334ec3e1a54b0a01,0xa38adca88c0775be6c906500701,0x73c00d62d5383a5f1a681a5590005,0x3bb45fa87e38265d64fdea2301b01,0x93d487d8dbaa844d45acc0957000b,0x569c07240f00265d64fdea2570011,0x36c2b2618a12b290b9f1d064b0a01,0x35541fce021ea334ec3e1a54b0a01,0xa6a9a512df2ab290b9f1d0657000d,0x6a31bf7198c0779a9f23916053601,0x569467218a12b290b9f1d06570107,0x70d622d1cf00265d64fdea2580007,0x342b38492097f819f0b8da5590007,0x2d5d494c72bd2732242906222401,0x900e9bd3a2e0779b95c2f2557000b,0x156eba693bea4f2c8681a53d1301,0x40e0ed707ca330f14e7b86500701,0x3eb38492097f819f0b8da5500701,0x94d622d1cf00265d64fdea2580007,0x947f72618a12b290b9f1d06580007,0x6c72049df60b23279f23916053601,0x6cb1bf7198c0779a9f23916053601,0x389c0ed707ca330f14e7b86590007,0x6cebdb1f58c0779a9f23916053601,0x245fedb3538a39d3b3c5d6500701,0x80d622d1cf00265d64fdea257000d,0xe3172618a12b290b9f1d0656010b,0x72d3fedb3538a39d3b3c5d658000b],[10],[0x4a8f0c040e1f09432972fb74],[13,0x193fedb3538a39d3b3c5d6550401],[14,0x449c0ed707ca330f14e7b8656010d,0xb2d3fedb3538a39d3b3c5d6580007],[15],[20],[25],[32]]
          (by decide +kernel)
    · exact sheet 93
          [[2],[0x800000000000000000000000],[8],[10],[14],[18],[21,0x930de61f414b5a3d265b970282101,0x9345c81f414b5a3d265b970282101,0x978b348fa854e23d265b9703b1501,0x97c3168fa854e23d265b9703b1501,0xb0d2ecdfe854e23d265b9705a000b,0x1b035db30c7b9a23d265b9705a0007,0x171d9e1c15c1d4b2dae10a075a0007,0x14261173ae3a63a3d265b9705a0007,0xc22499d6a854e23d265b9705b0005,0x1899fdbcac255c86d844f13b580107,0x9d7bdcac255c86d844f13b5d0001,0xd13b314db21a23d265b9702d1e01],[25,0x130d2ecdfe854e23d265b970590105],[27,0x311cb1fe854e23d265b9705a0201,0x2d2ecdfe854e23d265b9705a0201,0x261173ae3a63a3d265b9705a0201],[32,0x1f0d2ecdfe854e23d265b9705a0007,0x1b40aedad367a6a7da3a03d4590105,0x236580beef4ff402d070a6d759000b,0xdf211e6f4ff402d070a6d74d0a01,0x247ce77b0b47402d070a6d7321b01,0x1b8d958c3b5ab6a7da3a03d4590105]]
          (by decide +kernel)
    · exact sheet 94
          [[0xdfad240c2a5d1bc97c58f263],[1,0x148d958c3b5ab6a7da3a03d45a0007],[2,0x873980c3b5ab6a7da3a03d45b0005,0x4dd151e6f4ff402d070a6d75b0007],[3,0xc33e9025e14970fa5ada067580301,0x71807779207c15e35592c023a01,0x7fc34129e25b2efc1d0675e0001,0x4154abab170ed9275d0675e0001,0xd93143bba5885e9821292c023a01,0xe2666c2edb5fe8daa231ac023a01],[4],[8],[10],[15,0xe7ce1bf50e53fc0cc8681a55a0201],[19,0x44faf2f873fcc3b92f25dba043901],[23],[27],[32]]
          (by decide +kernel)
    · exact sheet 95
          [[4],[7],[10],[14],[0x29f076c247f17535c750ad72e],[18],[19],[21],[27],[32]]
          (by decide +kernel)
    · exact sheet 96
          [[4,0x30cbfa9348051497bae8da445a0301,0x339cee5310573c97bae8da442c2001,0x351c087888051497bae8da443f1401,0x3b7d8d548051497bae8da44441101,0x5dbfa9348051497bae8da44570501,0x754a0ff3f4e5311fca15e4033a01],[6],[7],[11],[15],[20],[23],[27],[32]]
          (by decide +kernel)
    · exact sheet 97
          [[2],[0x7dd16446d7d45fa155f208591],[6],[8],[12],[16],[21],[26],[29],[32]]
          (by decide +kernel)
    · exact sheet 98
          [[2,0x2512b71bb67871a848e4cb2d05d000b,0x19933b206f82390261c5df7db5d0011,0x7cf2a654de549a9ee65a8f3461101,0x1248658d33561a848e4cb2d05e000b,0x105fb15d4de549a9ee65a8f3590501,0x1fe1ac3851306ca9ee65a8f32b2201],[4],[7,0x28db9450f2d64931c860fe4215d000d,0x25c599e14cc5d378e249ac68a5d000b,0xcea1b3c62d64931c860fe4215f0007,0x1d4f1659b7d46178e249ac68a5e0007,0x3e71659b7d46178e249ac68a5c0029],[10],[13,0x259afa8632053fd5202ad842e5f0007],[15],[18],[0x179742cd4877d1ee401d6190ba],[25],[27],[32]]
          (by decide +kernel)
    · exact sheet 99
          [[4],[8],[11],[15],[18],[21],[27,0x511a36bd8d2dec6b2091b3543033c01,0x29f468627cd279bffc325a8f3610101,0x2a22f25d7d0079bffc325a8f3610101,0x2a32e0d27cd279bffc325a8f3610101,0x4b9cdeecac86eaae78501b8600201],[32,0x5be812482dd830eaae78501b8600007,0x810745c3837a9a1ec9689817f600007]]
          (by decide +kernel)
    · exact sheet 100
          [[1,0xda364e72730108be1421292c610005],[3,0x7444e7eb6514d4b5d5de1df640001,0x4605333f38f066de047d6154c5f0105],[0x40000000000000000000000000,0x66140e0e295406dd1a641850f053b01,0x78f444e7eb6514d4b5d5de1df610005,0x73d5b277e5b9b4bd9b66264cc610005,0x740fce25a5b9b4bd9b66264cc610005,0x940e0429da1268eaae78501b8600007,0x3498627cd279bffc325a8f3580701,0x6e278da379279bffc325a8f33d1801,0x767444e7eb6514d4b5d5de1df610005,0x6f361a6b41d09207161b08b5c60000b,0x763a293a2b6514d4b5d5de1df610005,0x562644e7eb6514d4b5d5de1df5f0105,0x6687b3362eb16da13d0264cc3d1801,0x77d5773043309a29fe0e64cc500c01,0x75e812482dd830eaae78501b8610005,0x82a5633043309a29fe0e64cc500c01],[7,0x747444e7eb6514d4b5d5de1df600007,0x3937d03f68da18a3948fa1f4f530a01,0x718be7b9ecb89207161b08b5c610005,0x51a125ab41d09207161b08b5c5f0105,0x51b61a6b41d09207161b08b5c5f0107,0x51dc0c4cee0aca07161b08b5c5f0105,0x71f0361901d09207161b08b5c600007,0xa05333f38f066de047d6154c5e010b,0x73ec30ed242f218665bfac5df600007,0x73b61a6b41d09207161b08b5c610005,0x80c298627cd279bffc325a8f35f000d,0x3f665c2bf4595d5f4d4cc8cc580701,0x84a5776b71ba43cca62d4955f5f0011,0x97b61a6b41d09207161b08b5c600007],[10],[11],[12,0x8a9fc371ba43cca62d4955f4a1001,0x365776b71ba43cca62d4955f5d0401],[13],[18],[24],[28],[32]]
          (by decide +kernel)
    · exact sheet 101
          [[2],[0x80000000000000000000000000],[8],[12],[16],[21,0x8ef36ad53a74f7eb3fbe45a7d1d2d01,0x9380676d37d4601560be45a7d302101,0x16b269fdfc523b1b18f1d9d2650001,0x97fdb5dd9edde81560be45a7d431501,0x9c6b8c2ddedde81560be45a7d560901,0xad28ee7d07b6a9549ec6502e481201,0x9862e58cbf79281560be45a7d431501,0x113ef421d07b6a9549ec6502e5b0601,0xb0f0c4c0bccc29549ec6502e481201,0x117b71860bccc29549ec6502e5b0601,0xb4ab942cbccc29549ec6502e481201,0x1792c974e938cc29549ec6502e620005,0x1b1456e2ddedde81560be45a7d620007,0x179368d647fa7c05861ec6502e620005,0x12232c486f3e8c0d49ec6502e5b0601,0xbf03214938cc29549ec6502e481201,0x5a602b1be99829549ec6502e351e01,0xc28d742cbccc29549ec6502e481201,0x1aa024e2bec68029549ec6502e5f010d,0x3d126f3dedde81560be45a7d481201,0x6431460df34c29549ec6502e351e01,0xa3d8c2ddedde81560be45a7d5b0601,0xcc5e8f1ec68029549ec6502e481201,0x43656a2ff79281560be45a7d481201,0x15df08522156425560be45a7d2d2301,0xcfbadbccbccc29549ec6502e481201,0xaa2bbdcff79281560be45a7d5b0601,0x136812f6cbccc29549ec6502e5b0601,0xad880a7dedde81560be45a7d5b0601,0x139d1e7ccbccc29549ec6502e5b0601,0xd90c58607c0205549ec6502e481201,0x13fd2ac007c0205549ec6502e5b0601,0x9ef36ad53a74f7eb3fbe45a7d1d2d01,0x1729bb688da2f401560be45a7d5e0207,0xe9653c7ccbccc29549ec6502e620007,0xd4e5262d1aaa81560be45a7d351e01,0x13d126f3dedde81560be45a7d481201,0x937eecdab31829549ec6502e650001,0x8cd1e7ccbccc29549ec6502e650001,0x25df08522156425560be45a7d2d2301],[26,0x799d1e7ccbccc29549ec6502e620007],[0xd45159378c36616041086e169e,0x54d8c2ddedde81560be45a7d620201,0x30d8c2ddedde81560be45a7d620201],[32,0x233a939809b960b6a97a66f769620007,0x1b67306138fe39f4013043b34261000b,0x63295f627e39f4013043b342421601,0xe53c6138fe39f4013043b342550a01]]
          (by decide +kernel)
    · exact sheet 102
          [[1,0x23877a4971ac70b6a97a66f769620007],[2],[6],[10,0x1adfc1db26724e318689e1b8fb013f01],[15,0xf6eeb1ac050033158e6206f1b471301,0xfece6790050033158e6206f1b5a0701,0x10d10398aeb201d958e6206f1b2c2401,0x23b90255ca3cf2797f684b8570043d01,0x23bf4d93d07cf2797f684b8570043d01,0x23cab3084ab9f2b927684b8570043d01,0x23d0c151f08e32797f684b8570043d01,0xe87df9def1ef0d957790264cc620201],[18],[23],[27],[32]]
          (by decide +kernel)
    · exact sheet 103
          [[4],[7],[10],[14],[15],[16],[18],[24],[28,0x2cbdb67b87f882c94eea4e26f2650101],[32]]
          (by decide +kernel)
    · exact sheet 104
          [[3,0x322aaa279e6cae2f682281c99033f01,0x346af3bb0620e0af682281c99033f01,0x359d2e86726cae2f682281c99033f01,0x3d8d27122b227e15bc05c83b94c1101,0x5fcf42f22b227e15bc05c83b95f0501],[0x400000000000000000000000000],[7],[10],[13],[17],[22],[27],[32]]
          (by decide +kernel)
    · exact sheet 105
          [[2],[4],[6],[10],[14],[19],[23],[27],[32]]
          (by decide +kernel)
    · exact sheet 106
          [[2],[4],[7,0x1ad2d09666eecc7b04531e33cd70b3b01,0x28e1c31e2bd6bccf968966ae08065000d,0x1b72d09666eecc7b04531e33cd70b3b01,0x1b7c4d0ed1fd5a7b04531e33cd70b3b01,0x1b815781d6eecc7b04531e33cd70b3b01,0x1561c31e2bd6bccf968966ae080650105,0x1bf2d09666eecc7b04531e33cd70b3b01,0xe61c31e2bd6bccf968966ae080670007,0xefb987f3da59be07ccaa0ddd45e0701,0x16c9c31e2bd6bccf968966ae080650105],[10],[13,0xcdb01e545144c915e9a989857630401,0x14e1c31e2bd6bccf968966ae080670007,0x15133987f3da59be07ccaa0ddd4680005],[15,0x318cfa8c565965e194c1012125465000d],[0x16649468dbc9bc4526dbe39c62f5],[23],[25],[32]]
          (by decide +kernel)
    · exact sheet 107
          [[3],[7],[10],[14],[18],[22,0x4b3d464b4257ecbf053fa28e3c6034101,0x4b4b3ecb4257ecbf053fa28e3c6034101,0x1ce43c8deb22b5a08e839db40ba680007,0x267a9eafd8d98bc418f1895f6d5640401,0x4f04cc0d9257ecbf053fa28e3c6034101,0x7008972fd8d98bc418f1895f6d5680007,0x2b00bfad1d11ee691b9214b3d66b0001,0x66b00bfad1d11ee691b9214b3d6660107],[27,0x29c010113b223e2691b9214b3d6690101,0x29e1dbfad1d11ee691b9214b3d6690101,0x9a44b4d8ab8bc418f1895f6d5680201,0x8a563fd8d98bc418f1895f6d5680201,0x7a9eafd8d98bc418f1895f6d5680201,0x6d7d71036f2322f7b1895f6d5680201,0x5e294697ade1c418f1895f6d5680201,0x4f09ed88d98bc418f1895f6d5680201],[32,0x4eb00bfad1d11ee691b9214b3d667000d,0x60e43c8deb22b5a08e839db40ba680007]]
          (by decide +kernel)
    · exact sheet 108
          [[1,0x2cbf301425758a22945694ceba073f01],[3,0x63bc6345fd0b5b013562586a26a054001,0x63cf86f2b3d017d93562586a26a054001,0x6404990a354718982d62586a26a054001,0x3ff588385dc5ab89b59ac10d2a501101,0xb00bfad1d11ee691b9214b3d66c0001,0x852b5567c251c77ab317cff02d167000b,0x69a8bd79c6481b3def572bbda6c0001,0x84ae65b0524923b0971251f1e5a670011,0x175f42e858e32ff792daba7da6c0001],[0x4000000000000000000000000000,0x656d1e692647d5385c2114ed7da0d3b01,0x71c101ed30e4628f6cbb537eed1670011,0x2a1c6a9769f7d8c87d329b02d1451801,0x5148b67c251c77ab317cff02d1580c01,0x73ea3e2ae4649be54fd74bb02d1690005,0x742459d8a4649be54fd74bb02d1690005,0x96b00bfad1d11ee691b9214b3d6680007,0x22530580f0bfff86644214b3d61f3001,0x47e9a886abe40be91b9214b3d6322401,0x9c1384eca5cde6fed64c9e917da680007,0x767e9d7d79c6481b3def572bbda68000b,0x9669a8bd79c6481b3def572bbda680007,0x347b1d9af0e4628f6cbb537eed1690007,0xb73164dfe1f8a1a029f1739d4600701,0x50cd1e9769f7d8c87d329b02d1451801,0x76511dc9aa1f8a1a029f1739d4451801,0x521c6a9769f7d8c87d329b02d1451801,0x547b88b22d9b58c87d329b02d1451801,0x77f96a7c251c77ab317cff02d1580c01,0x55be257369f7d8c87d329b02d1451801,0x7948b67c251c77ab317cff02d1580c01,0x74b00bfad1d11ee691b9214b3d6680007,0x593cb42ad1ac0b487d329b02d1451801,0x8809542e858e32ff792daba7da580c01,0x8a1ba8bd79c6481b3def572bbda67000b],[0x432dbd3a935d34cf7493aad528e4,0x3956ba4185dc5ab89b59ac10d2a5b0a01,0x715775958218fb7f0f50fe99d81680007,0x693dacf2daf45ab89b59ac10d2a670011,0x99286f0185dc5ab89b59ac10d2a680007,0x31bd224ad10887f20f50fe99d81690007,0x58ae65b0524923b0971251f1e5a670013,0x73fe87c66eae1227e7ea45f27da680007,0x77137a4185dc5ab89b59ac10d2a68000b,0x348f01ed30e4628f6cbb537eed1690007,0x40101ed30e4628f6cbb537eed1600701,0x94ae65b0524923b0971251f1e5a680007],[10],[11],[16],[21],[27],[32]]
          (by decide +kernel)
    · exact sheet 109
          [[2],[6],[10],[14],[17],[21,0x8f2b100c3b7908777f29f1739d4252d01,0x93b80ca438d870a1a029f1739d4382101,0xb17d1364dfe1f8a1a029f1739d46a0007,0x179caa8f4eb63f2090a80b9370d76a0007,0x408cc2adfe1f8a1a029f1739d4501201,0x9b453164dfe1f8a1a029f1739d4660401,0x42d35bbfdb3350a1a029f1739d46a0007,0x18813cc4f0ac8b2090a80b9370d7680107,0x1684f7945cac8b2090a80b9370d76a0005,0xc1ef23993c702f29a029f1739d46a0007,0x168f4f2179288b2090a80b9370d76a0005,0x99d5b45cac8b2090a80b9370d76d0001,0x6ec6556185d3e01b829f1739d42a2a01,0x9657945cac8b2090a80b9370d76d0001,0x1408cc2adfe1f8a1a029f1739d4501201,0x1a753164dfe1f8a1a029f1739d4630601],[0xc98937afba179e6e5dbb007f7ab2,0x1b1453164dfe1f8a1a029f1739d46a0005],[29],[32,0x11ef98c46db823117ae0222b500024401,0x1238443833ab20159ae0222b500024401,0x127ff546b2dc20159ae0222b500024401,0x1346bfa858209d159ae0222b500024401,0xeb08419e6ea657f27625987cd35d0a01]]
          (by decide +kernel)
    · exact sheet 110
          [[4],[8,0xe231e983f4fb3f3a35d329b02d15d0a01],[11],[14],[17],[21],[27],[32]]
          (by decide +kernel)
    · exact sheet 111
          [[4],[7],[10],[14],[15],[16],[22],[27],[32]]
          (by decide +kernel)
    · exact sheet 112
          [[2],[4],[7,0x3ff8a10f9c4ec9c820a333ef7be084101],[11],[15,0x50c42f25d88ac2d664d73b3581bc670405],[19],[23],[27],[32]]
          (by decide +kernel)
    · exact sheet 113
          [[1],[2],[4],[8],[12],[17],[21],[26],[32]]
          (by decide +kernel)
    · exact sheet 114
          [[3,0x13461e2c6def59dd883db06f5da896e0007,0x43091fb1b8801c4970e8de23bfe720001],[0x100000000000000000000000000000,0x246314f161cd9884b6bc9ac07e5696d000b,0x122ef4f80d9753782aacc8a571425e0c01,0x14258db29d1357327ffde20539695e0c01,0x24e7a18af8f22a8e6139c1cc86ead6d000b,0xd0314f161cd9884b6bc9ac07e5696f0007,0x11b395caf185a9bf3ee0fea2c542382401,0x1d43091fb1b8801c4970e8de23bfe6e0007,0x1dd1bab29d1357327ffde20539695e0c01,0x1e258db29d1357327ffde20539695e0c01,0x1f5d8db29d1357327ffde20539695e0c01,0x222ef4f80d9753782aacc8a571425e0c01,0x1d2795b948dd1225f3ee0fea2c5426e0007],[7,0x1f21ced4190a016e1a703b00815420b4001,0x1e67a18af8f22a8e6139c1cc86ead6d0011,0x1ecfa18af8f22a8e6139c1cc86ead6e0007],[10],[13,0x19cd981f5e79a035222142defc2581001,0xd083821f5e79a035222142defc26b0401,0x4e7f0410b00e09be7cb4c6a7f926b0401,0xe7217e81a50e5ae104b4c6a7f922a2d01,0x2492056f2b00e09be7cb4c6a7f92501501,0x5c3091fb1b8801c4970e8de23bfe6f0007],[15,0x312083821f5e79a035222142defc26d000d,0x2c9e7f0410b00e09be7cb4c6a7f926e0007,0x21873cfdd125f649edf50fea2c5426e000d],[0x154178df88a07db5a3e2b90d71f119],[19],[22],[28],[32]]
          (by decide +kernel)
    · exact sheet 115
          [[4],[8],[12],[16],[21,0x24a8f0c61669730079029abaea15c3e2101,0x25c84462302bd50079029abaea15c511501,0x14b17aae85dafaa31a80fefc094f431e01,0x2ebcccf2baa7faa31a80fefc094f561201,0x25e1904df852a50079029abaea15c511501,0x2faec283a7ed5aa31a80fefc094f561201,0x4960576ba7ed5aa31a80fefc094f690601,0x4a4f0b46a7ed5aa31a80fefc094f690601,0x1a0a9c1a73205aa31a80fefc094f431e01,0x4ce4ee8dc6ed5aa31a80fefc094f690601,0x4dc78346a7ed5aa31a80fefc094f690601,0xbd20a7c02bd50079029abaea15c561201,0x1c7ee2d6f58d5aa31a80fefc094f431e01,0x25839f6402bd50079029abaea15c690601,0xd66c938852a50079029abaea15c561201,0x503bca032a5a5aa31a80fefc094f690601,0xe3ddc6402bd50079029abaea15c561201,0x27185e20852a50079029abaea15c690601,0x27ef714c02bd50079029abaea15c690601,0x28c39f6402bd50079029abaea15c690601,0x506fc48cff002b0079029abaea15c700007,0x3060a533f02bd50079029abaea15c710005,0x629078346a7ed5aa31a80fefc094f6e0107,0x29e70b46a7ed5aa31a80fefc094f730001,0x31c6b837cdf050079029abaea15c431e01,0x4bd20a7c02bd50079029abaea15c561201,0x65839f6402bd50079029abaea15c690601,0x26a70b46a7ed5aa31a80fefc094f730001],[27,0x4c0c39f6402bd50079029abaea15c6f0105,0x29ae74cad3cff4ea31a80fefc094f710101,0x2cc2fad00b8747bcbc9c44073c5bb710101,0x9bf186402bd50079029abaea15c700201,0x8c39f6402bd50079029abaea15c700201,0x6fc48cff002b0079029abaea15c700201,0x60a533f02bd50079029abaea15c700201,0x36b683574f62a279029abaea15c700201],[32,0x7c0c39f6402bd50079029abaea15c700007]]
          (by decide +kernel)
    · exact sheet 116
          [[1],[3,0x1330d26187657f7290cb73a94d40b710007,0x623412a691fc2bf711df37015d6a0700007,0x307504c7e3f7c7993ac00fd96f91b6e0301,0x1f114732da9bf7290cb73a94d40b451d01,0x6343f33324ab84b9d4c8bc32c391b0d4001,0x360e309e3f7c7993ac00fd96f91b581101,0x210c129d5beab3c084ac2ba20c8f044601,0x9e70b46a7ed5aa31a80fefc094f740001,0x5f96812fec8bc7311f8513da51b740001,0x452d7766d2c8f5aecd54efb65019070000b,0x153d43d7e1b4fbdd55baf45a91b740001,0x25f3cacef739e874b5eef18cb8610710005],[0x3fc46a9e99e17920eba82b2855d352,0x8330d26187657f7290cb73a94d40b710005,0x2835a5e2c6b2e3116fea9ad13b190710005,0x91b9a336c6492f04b070e7e7901906f000d,0x31cb14297abe1ee3798b2596d0590710005,0x2a6034e456a7981ba42c5e7901904d1801,0x516ad66d2c8f5aecd54efb650190600c01,0x610c129d5beab3c084ac2ba20c8f044601,0x7439a336c6492f04b070e7e790190700007,0xa8c304c7e3f7c7993ac00fd96f91b650901,0xa6748b412fec8bc7311f8513da51b6f000b,0x344b14297abe1ee3798b2596d0590710005,0x24393557ce4e9713ac00fd96f91b3a2401,0x494e53f9eb7c7993ac00fd96f91b4d1801,0xa639a49f83b253c7311f8513da51b6f000d,0x9eca985ddde12ba2235a00ef901906f000d,0x6de3ac7e3f7c7993ac00fd96f91b600c01,0x34852fd73abe1ee3798b2596d0590710005,0x7bb0d26187657f7290cb73a94d40b710005,0x4fbd09cf0527981ba42c5e7901904d1801,0x5110e8e456a7981ba42c5e7901904d1801,0x526034e456a7981ba42c5e7901904d1801,0x53784f761f85a589142c5e7901904d1801,0x54bf52ff1a4b181ba42c5e7901904d1801,0x781b8a6d2c8f5aecd54efb650190600c01,0x5601efc056a7981ba42c5e7901904d1801,0x796ad66d2c8f5aecd54efb650190600c01,0x9c35a5e2c6b2e3116fea9ad13b190700007,0x799e3afd098d456c05d2586139694d1801,0x810c129d5beab3c084ac2ba20c8f044601,0x59807e77be5bca9ba42c5e7901904d1801],[5],[0x400000000000000000000000000000],[6,0xb14297abe1ee3798b2596d0590680701,0x914fa597ce2d2b3819df37015d6a0700007,0x2164e38923452b3819df37015d6a06e010d,0x7930d26187657f7290cb73a94d40b710005,0x718b59f23fd30c0ef0df37015d6a0700007,0x519fca2acf7f633819df37015d6a06f0011,0x3a2c6bc7657f7290cb73a94d40b551301,0x3379d84923452b3819df37015d6a0710007],[7,0x95f3cacef739e874b5eef18cb861070000b,0x3779d84923452b3819df37015d6a0710005],[9],[14],[19],[25,0x197a033815d8d456c05d258613969730101],[28],[32]]
          (by decide +kernel)
    · exact sheet 117
          [[4],[7],[10],[14],[17],[20,0x986a2ce7d5d8d456c05d258613969531501,0x17852897294d1d653ea4d852497142720005,0x13223f56c72670adec05d258613969720007,0x178f802445c91d653ea4d852497142720005,0x1917a033815d8d456c05d258613969700105,0x131b1e53815d8d456c05d258613969720005,0x17997388ae0f6d890d24d852497142720005,0x190dcf188f53d9456c05d258613969700105,0x405bbfe15d8d456c05d258613969581201,0x13114d388f53d9456c05d258613969720005,0x43d9dfe15d8d456c05d258613969581201,0xaaa033815d8d456c05d2586139696b0601,0x1c2cbb02ed5d8d456c05d258613969720007],[0xbf4d3fdbcda46b62c2f881790179fb,0xe886b53e38439fcbea4d852497142720007,0x68f8c57294d1d653ea4d852497142720007,0xb8798d2d69157096e359d83b7b02044701],[25],[27,0x464adbd091c47c9d75815c47242d024901],[28],[32]]
          (by decide +kernel)
    · exact sheet 118
          [[2],[6,0x18b38337338c690b72e7072789ce97014901,0x148e74bad13cad851143de4c31a91b710105],[10,0x1e0e74bad13cad851143de4c31a91b720007],[13],[16,0x2987905a3d1b6fbd0dff67d7427622014901,0x299360550e746fa28ba0b55bb5ca62014901],[22],[27],[32]]
          (by decide +kernel)
    · exact sheet 119
          [[2],[4],[7],[9],[10],[14],[19],[25],[32,0x2e37b859e9d09c66a9aca88307b27a750101,0x2c80b385c90b5de48920f039ea50a6750101,0x526b07f41d28f92ea3014b8185e5034901,0x637b859e9d09c66a9aca88307b27a720301]]
          (by decide +kernel)
    · exact sheet 120
          [[2],[4],[7,0x8ba8efefde1188319d10e456d6a36470011d],[10],[13],[17],[21],[23],[27],[0x6b9b73eba3ac7c678dabc8d410d49ee],[32]]
          (by decide +kernel)
    · exact sheet 121
          [[1],[2],[6],[10],[14],[17],[20],[26],[32,0xb5a06b128fb23080d02c6db9f6e573770101,0xa89eafe6b0776f02f0b82603144747770101,0xa958d7d2b12f6f02f0b82603144747770101,0xa99891a6b0776f02f0b82603144747770101,0x16b941dbb4c34394f845e104b360917034a01,0x2f5a6a6a54eebea7b9f284a7966364760201,0x3014925655a6bea7b9f284a7966364760201,0x2d9a7ac3fa333ba7b9f284a7966364760201,0x2e54a2affaeb3ba7b9f284a7966364760201,0x32932a6a54eebea7b9f284a7966364760201,0x320bfac3fa333ba7b9f284a7966364760201,0x3151d2d7f97b3ba7b9f284a7966364760201,0x31121903fa333ba7b9f284a7966364760201,0x30d33ac3fa333ba7b9f284a7966364760201]]
          (by decide +kernel)
    · exact sheet 122
          [[2,0x350a3f981af87a29da7e3cf0b3c538770005],[4,0x2465f4357f2d8f5be04e709d692d37a0001],[7,0x1e4465f4357f2d8f5be04e709d692d3770005,0x1ce73a712aebb8d3a55f0bb5bfed3d8770005,0xef5063416d576f02f0b826031447474e1b01,0x1ce7f67c3fa333ba7b9f284a7966364760007,0x19f6fe6b0776f02f0b826031447476e0701,0xd491157ea28ac6a75ce4adce3ff3d8690a01,0x1da465f4357f2d8f5be04e709d692d3770005,0x1d6d33ac3fa333ba7b9f284a7966364770005,0x1d2465f4357f2d8f5be04e709d692d3760007,0xe491157ea28ac6a75ce4adce3ff3d8690a01,0x14ed33ac3fa333ba7b9f284a7966364720211,0xf644b6752b7d1b4eca5c3a0d417d86e0701,0x1ed533ac3fa333ba7b9f284a7966364770005],[10],[13,0x1029f54a9dca7c02f6ca5c3a0d417d8402401,0x2e2c4797e38021584f5bcc3e3de8730401,0xd8ecbf1ee97c21584f5bcc3e3de8730401,0x133a8d577e38021584f5bcc3e3de8730401,0x1c7c3fd91c02c867c4bae7cefea53601001,0xd33229d91c02c867c4bae7cefea53730401,0x57c7e6312c72a89525b4ede6c6cc3730401,0x1b2e2c4797e38021584f5bcc3e3de8730401,0x1aca27391f6a98353f4fcf239b4e87044a01,0x519c4b6752b7d1b4eca5c3a0d417d877000b],[0x142d25bc2eb057536a9035a7c327ddcf,0x25877880d18ea7e242e5efc2dbac058770005],[16],[17],[19],[25],[32]]
          (by decide +kernel)
    · exact sheet 123
          [[4],[8],[12],[17],[21,0x24b9a729ea7c8e84c832ce34c187f81462101,0x25d8fac6043ef084c832ce34c187f81591501,0x26f4705a143ef084c832ce34c187f816c0901,0x5e719885085bba25e277dc75e922b2a780005,0x3e8dba50966bba25e277dc75e922b2a790005,0x6c2ae8da143ef084c832ce34c187f81780007,0x3eb4febc5e928a25e277dc75e922b2a790005,0xbfde8b943ef084c832ce34c187f815e1201,0x2ea7063c5e928a25e277dc75e922b2a77000d,0x25af7da143ef084c832ce34c187f81710601,0xcdd70b943ef084c832ce34c187f815e1201,0x268f05a143ef084c832ce34c187f81710601,0x5c807af0d3134684c832ce34c187f81740207,0x3a7fc1d0966bba25e277dc75e922b2a780007,0x29bb2d0966bba25e277dc75e922b2a7b0001,0x32d21e750f22084c832ce34c187f814b1e01,0x4cdd70b943ef084c832ce34c187f815e1201],[27,0x1e8dba50966bba25e277dc75e922b2a780007,0x10cec43aaedd144c832ce34c187f81780201,0xfbe8ff7a3ef084c832ce34c187f81780201,0xeb205a143ef084c832ce34c187f81780201,0xccbc78ce46efdb0832ce34c187f81780201,0xbc965f1410f084c832ce34c187f81780201,0xaca7ea143ef084c832ce34c187f81780201,0x9cf05a143ef084c832ce34c187f81780201,0x2ca36968d046be6d7c5da9e833a05ae790101,0x8fcf1b3ed487e3a6f2ce34c187f81780201,0x807af0d3134684c832ce34c187f81780201,0x715b97c43ef084c832ce34c187f81780201,0x62705a143ef084c832ce34c187f81780201,0x476ce72b627e26c832ce34c187f81780201,0x391225a24ef084c832ce34c187f81780201],[32]]
          (by decide +kernel)
    · exact sheet 124
          [[1],[0x3c8771348c1105fa3fb0a0f749779974,0xad87a9a6ede1af3409e9d55f459ce3a2901,0x2e0b86ae5090a8f2c09e9d55f459ce4d1d01,0x684c68df12b987cbc819a460ba3c9ce77000d,0x386472112b987cbc819a460ba3c9ce601101,0x8dba50966bba25e277dc75e922b2a7c0001,0x6592d029ddddb3e1da2934878d9ce7c0001,0x560731f5d2de0368f640a72d90dce7c0001,0x657b2cfebb409420686db5cb474d9ce780007,0x25aa899cf583ff3187f37a878d9ce7c0001,0x1336febb409420686db5cb474d9ce7c0001,0x24beebd2e0a95dae8ca3860cc25144e78000b],[4,0x873123f66ef211c03ce3c438bb1d0dd780007,0x134cad07e8daad4f14c6741f09a9b9e770017,0x62c9a8ca581d8761be9eda72878d9ce780007,0x881041cb97f122dee2910649f06e0dd77000b],[5,0x8eb123f66ef211c03ce3c438bb1d0dd77000b,0x6eddfda2c1cffd5b95e4368ba100f0d780007,0x4577476fb586d8f7f2503f6cce9955024d01],[0x40000000000000000000000000000000],[6],[10],[14,0x39ac2663921226e3adedbff399ed3d8780201],[19],[23],[27],[32]]
          (by decide +kernel)
    · exact sheet 125
          [[2],[4],[7],[10],[14],[17],[0xb596539da43311eebf11e2e5dc66cc61,0x93e71fa2eb089ee3adedbff399ed3d8482101,0x941f01a2eb089ee3adedbff399ed3d8482101,0x98646e13521226e3adedbff399ed3d85b1501,0x989c5013521226e3adedbff399ed3d85b1501,0x38537311a73146b48f239d95cb1813044c01,0x3bd19311a73146b48f239d95cb1813044c01,0x3f7476577014af348f239d95cb1813044c01,0x4945914979c8af348f239d95cb1813044c01,0x437df29921226e3adedbff399ed3d8601201,0xaa44463921226e3adedbff399ed3d8730601,0x46fc129921226e3adedbff399ed3d8601201,0xadc2663921226e3adedbff399ed3d8730601,0x13155e6eb7014af348f239d95cb1813044c01,0x13bd19311a73146b48f239d95cb1813044c01,0x9a8767b7526ba4efcbceab710bd6d37d0001,0x142f296577014af348f239d95cb1813044c01,0x96f0b7550d883c6fcbceab710bd6d37d0001,0x8fe8447189883c6fcbceab710bd6d37d0001,0xdecec9884dee6e3adedbff399ed3d84d1e01,0x146fc129921226e3adedbff399ed3d8601201,0x1adc2663921226e3adedbff399ed3d8730601,0x8638fcd189883c6fcbceab710bd6d37d0001],[23],[25],[32]]
          (by decide +kernel)
    · exact sheet 126
          [[4,0xc259c8800b8bca005f1e9530231d0dd780301,0xd39a00150b8bca005f1e9530231d0dd5d1401,0x1a121c8800b8bca005f1e9530231d0dd7a0007,0x1699c8800b8bca005f1e9530231d0dd750501,0x26050e22a9f1ee0aa4b8c157a878d9ce79000b],[8,0xe366c8800b8bca005f1e9530231d0dd6d0a01,0x4850e22a9f1ee0aa4b8c157a878d9ce7a000b,0x1617159c90b8bca005f1e9530231d0dd790107,0x1ed57839d54d9a123c075e7cf2457d69044c01,0xb76932d9928f4c2d16e8be3950b2bd034d01],[11],[16,0xd13b062cb86e85d4f99177c8bfe2bf1b3e01,0x129de9cc8945319ab7ab9777b75dff084a01],[22],[27],[32]]
          (by decide +kernel)
    · exact sheet 127
          [[2],[4],[0x220c2fad8ec9935cc3d35a8b195346529],[9],[11],[16],[22],[28,0x2e66b952ae4659cac8643949b5a3befb7d0101,0x2c647fbd532b1f75437f995c4ebfe2bf7d0101,0x6cbc4cf280503e39c9a0f9001476d8c044e01],[32]]
          (by decide +kernel)
    · exact sheet 128
          [[2],[6,0x9a32f94a58ab10e3d3e4c96e7983d926c0c01],[10],[13],[16],[20],[23],[27],[32]]
          (by decide +kernel)
    · exact sheet 129
          [[2],[6],[8],[12],[16],[21,0x855cd34018c079571a1c09941a144e0b7a0401],[27,0x135d2ed8e1eaae7bbcffa9eccb99ff602034f01,0xa7c2e4e6f41b30b51fd4216a4194fd927f0101,0xa84a148d4ed6b3b51fd4216a4194fd927f0101,0xa9043c794f8eb3b51fd4216a4194fd927f0101,0xa943f64d4ed6b3b51fd4216a4194fd927f0101,0xa982d48d4ed6b3b51fd4216a4194fd927f0101,0xa9f4aa3253855bb51fd4216a4194fd927f0101,0xaa3127968ed6b3b51fd4216a4194fd927f0101],[32,0x1ef27d61d5bd3f6f58ad689406915ad197c0017]]
          (by decide +kernel)
    · exact sheet 130
          [[2,0x235aa0fb2b6ef314b0fbb292dcff989557d000b,0x1655f9c241d0d94698b3fca3ac02b376820001,0x173d111ee94c43396600bdaa6e4e3f76820001,0x1614e91ee94c43396600bdaa6e4e3f76820001,0x14b5111ee94c43396600bdaa6e4e3f76820001],[4,0x3d94c0799794e46f5c1d37d02723f76820001,0x382d48d4ed6b3b51fd4216a4194fd92820001,0x215f9c241d0d94698b3fca3ac02b376820001,0x75111ee94c43396600bdaa6e4e3f76820001],[7,0x26415f9c241d0d94698b3fca3ac02b3767d000d,0xcd10b5bc899f0fe6328266501c09cb35710a01,0xcda87d433a87efe6328266501c09cb35710a01,0xcdf92473899f0fe6328266501c09cb35710a01,0x1ced15ea311315c63b4e8d72da8386b357f0005,0xeefbc7e80bb6b3b51fd4216a4194fd92561b01,0x25bd6a78d4ed6b3b51fd4216a4194fd927d000b,0x25b82d48d4ed6b3b51fd4216a4194fd927e0007,0x21aeb0d069dedd3b51fd4216a4194fd927d000b,0x1d01044d45bd3f6f58ad689406915ad197e0007,0xd510b5bc899f0fe6328266501c09cb35710a01,0xda69ccc241d0d94698b3fca3ac02b3767e000b,0x25a15f9c241d0d94698b3fca3ac02b3767e0007,0x1d01022c015e3232f236bd387130acbf6084c01,0xf94b0e868d9d16411f6ae06fea7f735760701,0x1d382d48d4ed6b3b51fd4216a4194fd927e0007,0x1625bdf30e6aebf98fd512bf5ed10c1f67d0011,0xe510b5bc899f0fe6328266501c09cb35710a01,0xd1ccb0e868d9d16411f6ae06fea7f7357f0007,0xf94b0e868d9d16411f6ae06fea7f735760701,0x6da7d61d5bd3f6f58ad689406915ad197e000b,0x2525bdf30e6aebf98fd512bf5ed10c1f67e0007],[10],[0x1326dad1a05162e42e26e2ee3e3ed78e8c],[13],[14,0x2dfa1295d4a8247f4fc28a978346a18657e0007],[15],[16],[20],[26],[32]]
          (by decide +kernel)
    · exact sheet 131
          [[2],[4],[8],[12],[17],[21,0x24c9844aaccab1a35f5d8f11690965ca04e2101,0x25dadf66c68d13a35f5d8f11690965ca0611501,0x667ddd2fd41d97074b4d1b9941a144e0b7e0107,0x2c3ac5fad68d13a35f5d8f11690965ca0800007,0x5c05890f0e6643a35f5d8f11690965ca07f000b,0x5e97291b9c4467074b4d1b9941a144e0b800007,0x26ad4fad68d13a35f5d8f11690965ca0790601,0xddb42c568d13a35f5d8f11690965ca0661201,0x6e253846d7a22e9368486d0dec541f154800007,0x10905811956169a35f5d8f11690965ca0800007,0x622971f2241d97074b4d1b9941a144e0b7e0107,0x5a385d2fd41d97074b4d1b9941a144e0b800005,0x5a61bb64460d97074b4d1b9941a144e0b800005,0x28bd5afd41d97074b4d1b9941a144e0b830001,0x27ddd2fd41d97074b4d1b9941a144e0b830001,0x4ddb42c568d13a35f5d8f11690965ca0661201,0x26491440bf6c7074b4d1b9941a144e0b830001,0x678cd7ad68d13a35f5d8f11690965ca0790601,0x2572011541d97074b4d1b9941a144e0b830001],[27,0x6c2ccd7ad68d13a35f5d8f11690965ca0800005,0xfafd7ad68d13a35f5d8f11690965ca0800201,0xcc737fd65f13a35f5d8f11690965ca0800201,0xbc850ad68d13a35f5d8f11690965ca0800201,0x9fac3c0122ab023e1d8f11690965ca0800201,0x2c857263d3087c1742623d9cbe568b957810101,0x905811956169a35f5d8f11690965ca0800201],[32,0x4e7ddd2fd41d97074b4d1b9941a144e0b7f000d,0x4d21de94d34dc2d3449cf51bdf2939e84810005,0x36f4d93d75ce7d7660db58ecb8170c27730a01,0x4e438d16d34dc2d3449cf51bdf2939e84800007]]
          (by decide +kernel)
    · exact sheet 132
          [[0x39749074e0f428ac8a74a8cababc86abab,0x38671d93d75ce7d7660db58ecb8170c277f0105],[2,0x78cf1393d75ce7d7660db58ecb8170c277f000b,0x50438d16d34dc2d3449cf51bdf2939e847a0405],[3,0x86fe6e1141b713bc445ac5d261cde3b7810007,0x9284cdc9968f396ee664fe4d848dcc6f47f000b,0x21d941825ea1a091596172a400c13b7840001,0x4ec66d7e681580d17ecee0963c0c13b7810007,0x45e41b7c2a149168a5d61d1738e230f747f0105,0x4652a7101c342968e68786c0c6a9e96f47f0105],[4,0x667a84fe9ec0890f6e87ec5fcbe6416f4810005,0x77222f82a8ceb8e93d6ee6f4727b86c025201,0xf37f35f30c59b9320505c5b3f32b0dc025201,0x12058e245ea45548b05781899d70e0dc025201],[5],[9],[14,0x39dbbdc5d8fc903f736e0289907186b35800201],[19,0xe73c3e776f63f1f736e0289907186b357f0301,0xe8d48cdbffc903f736e0289907186b357f0301,0xb24ca31c53ac7630da9c3107ee5ff1aa045101],[22],[27],[32]]
          (by decide +kernel)
    · exact sheet 133
          [[4],[7],[10],[14],[16],[0xac5db15ea2dc7a059f5dfa603035940308],[19],[23],[29],[32]]
          (by decide +kernel)
    · exact sheet 134
          [[2,0x209d6bd1b7f5fa496fb0b4db8a400c13b7820007,0x17288ea6e04b0613af9f5cf206a9e96f47d0501],[5,0x11fc21c03ca5fa496fb0b4db8a400c13b7830007],[7],[11],[16],[22],[27],[32]]
          (by decide +kernel)
    · exact sheet 135
          [[2],[0x20519141be8956e10de19ef2090a0bc091e],[8],[9],[14],[19],[25],[29],[32]]
          (by decide +kernel)
    · exact sheet 136
          [[1],[4,0x1b19cab0220d2a89cd5b8a9e2ea5620ab6c1101,0x381c369c8b124bd368fea6ce2ea5620ab2b3a01],[7,0x6cbd127f4d0968a7c223a1941c10f22bea035301,0x6cf72e2d0d0968a7c223a1941c10f22bea035301,0x6ebd127f4d0968a7c223a1941c10f22bea035301,0x5149ba960b474431a46773e7f41579907a84000d,0x7b00f0149f636679064336c2b695311a31840007],[10],[13],[16,0x8a4270541c4233773f8a7343125bbfde1e085001],[20],[23],[25],[27],[32]]
          (by decide +kernel)
    · exact sheet 137
          [[3],[6],[10],[14],[18],[23],[27,0xa77295711c6f9eea428bb10d3195c206c3870101,0xa8f3a6d7772b21ea428bb10d3195c206c3870101,0xa9328517772b21ea428bb10d3195c206c3870101,0x1064fee2ed0e0c0681ef99d7914e8a3e8860201,0xc9d289f37f88c0681ef99d7914e8a3e8860201],[32,0x1ef782593337f88c0681ef99d7914e8a3e8860007]]
          (by decide +kernel)
    · exact sheet 138
          [[1,0x13641c23bf8fa611f9543fd6bd1bf32b0dc870005],[3,0x3328517772b21ea428bb10d3195c206c38a0001,0x1149f7c0cfde1f185d982a14c8ea10f187c86000b,0x1e80968b9ce939358482e24b19be5ae2f8a0001,0x6b569dacc8b924d128095e1c099b922f8a0001],[0x100000000000000000000000000000000000,0xc6c2a141f0dc171752627c85f90ec4fc7c870005,0x1444540cfde1f185d982a14c8ea10f187c760c01,0x1cf2a53e11ea73007fa0e5995ac02e3187c870005,0x1cf782593337f88c0681ef99d7914e8a3e8860007,0xd00fed19e46868c0681ef99d7914e8a3e8870005,0x29a4a1660772b21ea428bb10d3195c206c385000b,0x126cbf4ddadfa94a428bb10d3195c206c3502401,0x29a3bdc68b9ce939358482e24b19be5ae2f85000b,0xd0c2a141f0dc171752627c85f90ec4fc7c870005,0x1df0810cfde1f185d982a14c8ea10f187c760c01,0x1e44540cfde1f185d982a14c8ea10f187c760c01,0x157782593337f88c0681ef99d7914e8a3e8850105],[7,0x1d1e80968b9ce939358482e24b19be5ae2f860007,0xe49c5b11c79bab07c9fabc783b94a02d9f790a01,0x1b8b3eff17a443ce040eb7328db82829b5f055301,0x1b908e7b6cea43ce040eb7328db82829b5f055301,0x1b95cbab6cea43ce040eb7328db82829b5f055301,0x1b9f4823d7f8d1ce040eb7328db82829b5f055301,0x1ba45296dcea43ce040eb7328db82829b5f055301,0xe589dad74bf7516cd7471c735ff2a1387c790a01,0x1cf1b4f98e30effa2e0afee326f160a7d0c860007,0x267782593337f88c0681ef99d7914e8a3e8860007,0xd1faa141f0dc171752627c85f90ec4fc7c86000d,0xfc2a141f0dc171752627c85f90ec4fc7c7e0701,0x258282079ea5d75771ce1489ae54e6d38fc85000b,0xdf1b4f98e30effa2e0afee326f160a7d0c870005],[0x122de1b4fb2d40de97cee9682515a69c5223],[11],[12,0xd828a30c04d35338dc9620fc55c3d71af830401],[13,0x10a6f5b11c79bab07c9fabc783b94a02d9f7e0701],[14],[19],[25],[32]]
          (by decide +kernel)
    · exact sheet 139
          [[2],[6],[10],[14],[17],[20,0x25f7e6ccdefd3ef968db2422dc0940f410d691501,0x2cb49bd8bad6bb141cf8687cea169b699e6e1201,0x272ca84cb7240ef968db2422dc0940f410d7c0901,0x4c6658ee0620cc9b68db2422dc0940f410d880007,0x4c49d4e0eefd3ef968db2422dc0940f410d880005,0x2f5386e2489de0f41cf8687cea169b699e6e1201,0x162de0b6a509bb141cf8687cea169b699e5b1e01,0x1710756f8609bb141cf8687cea169b699e5b1e01,0x311bc7b3bad6bb141cf8687cea169b699e6e1201,0x4c22907526d66ef968db2422dc0940f410d880005,0xecc3126efd3ef968db2422dc0940f410d6e1201,0x1984bc2c0876bb141cf8687cea169b699e5b1e01,0x287dc60eefd3ef968db2422dc0940f410d810601,0x33900e703d43bb141cf8687cea169b699e6e1201,0x1060efe37240ef968db2422dc0940f410d6e1201,0x3467219bbad6bb141cf8687cea169b699e6e1201,0x2ae997f6efd3ef968db2422dc0940f410d810601,0x4fc1a9c09404478b415214d98ca92ed67e9810407,0x7090479e9efd3ef968db2422dc0940f410d880007,0x3a4451bca489de0f41cf8687cea169b699e880007],[26,0x1a60d5c9bbad6bb141cf8687cea169b699e880007,0x4c3bdc60eefd3ef968db2422dc0940f410d880007],[30,0xcb93f0eefd3ef968db2422dc0940f410d880201,0xbbdc60eefd3ef968db2422dc0940f410d880201,0x1b254168fa23dbb04b6ed4b2897391455e045501],[32,0x5da1e4eaaac28566cb3458abe081335de32880007,0x7d903668aac28566cb3458abe081335de3287000b,0x1801a6150c28566cb3458abe081335de32681601]]
          (by decide +kernel)
    · exact sheet 140
          [[1,0x78803668aac28566cb3458abe081335de32880007],[2,0x35b930e5b9b918edabaa59a8f5e00963b1025701],[3],[7],[11],[16,0x3a08ea78224d12418fe6c1bde971183187c880201],[21],[27],[32]]
          (by decide +kernel)
    · exact sheet 141
          [[4],[7],[10],[14],[0xa39cef5cd49747d3564634a94dc2db7ee34f],[16],[17],[18],[20],[26],[32]]
          (by decide +kernel)
    · exact sheet 142
          [[3,0x2087295ecee6e1e90a5a1101b99020cc0be28a0007,0x4902a851c85b2b30a5a1101b99020cc0be2890105,0x2115b73a6073c8c1a05099a8f11a89de9ec987010d,0x1099abdecee6e1e90a5a1101b99020cc0be28b0005,0xf1f8dc5bc3c8c1a05099a8f11a89de9ec9721101,0x17b014bdbc3c8c1a05099a8f11a89de9ec9850501],[0x1000000000000000000000000000000000000],[7],[11],[16],[22],[27],[32]]
          (by decide +kernel)
    · exact sheet 143
          [[2],[4],[7],[11],[16],[22],[27],[32]]
          (by decide +kernel)
    · exact sheet 144
          [[2,0x20f001292c02002496bb5603cfb9241c046741101,0x9634a3d8a226bd4b6234339e97b9c516577e8b000b,0x43321d092c02002496bb5603cfb9241c046870501,0x5fd093fe59f20f5b103b5603cfb9241c046462e01,0x1ece755025a7d4b6234339e97b9c516577e741101,0x813a0875392e8c2496bb5603cfb9241c046592201],[4],[7,0xa25171c209fb107463885a8205b7b978fb840701,0x6c607be679e1d67d1200599b1983219ce2270b5301,0x25084f781fb206f4442beef187a9017227840701,0x757a5938e8a0af9a3647225028a4f2f131b08d0005,0x6e266038b9e1d67d1200599b1983219ce2270b5301,0x397a5938e8a0af9a3647225028a4f2f131b08c000d,0x3b7a25b328af8a3b6667ebbb92301a93884840701,0x7b1a5938e8a0af9a3647225028a4f2f131b08d0005],[10],[13,0x330a30ec22dc32aa5320d5c52c784c64da7890401,0x1e917af0d27bfdac9b569708b66b7da96271a4a01,0x9423ca4f1c8e10538fd88472b2d45f4ae4890401,0x937a5938e8a0af9a3647225028a4f2f131b08d0005,0x1445a25b328af8a3b6667ebbb92301a938848d000b],[16,0x963a079be87ce78005789d4e57e325e45d048d0005],[21],[23],[25],[26],[32]]
          (by decide +kernel)
    · exact sheet 145
          [[3],[7],[10],[14],[18],[23,0x1281f55d39f75205b0d2ccc74194196f46236035901,0x12857fb01d7b5205b0d2ccc74194196f46236035901,0x1288fdd01d7b5205b0d2ccc74194196f46236035901,0x9519e2400f376423f82abc45cf442e28ea65771001,0x1373994a6dc63c85b0d2ccc74194196f46236035901,0x1388fdd01d7b5205b0d2ccc74194196f46236035901,0xb1e2baa9b734686b27fee64db667c81c046910001,0x7ae649aa9b734686b27fee64db667c81c0468e0007],[27,0xa7265a0440b7c386b27fee64db667c81c0468f0101,0xa76a671503734686b27fee64db667c81c0468f0101,0xa7ad89aa9b734686b27fee64db667c81c0468f0101,0xa827192fb353492db27fee64db667c81c0468f0101,0xa867b1969c2b4686b27fee64db667c81c0468f0101,0x2033f400f376423f82abc45cf442e28ea658e0201,0x1c461000f376423f82abc45cf442e28ea658e0201,0x1528b5b0a88bc23f82abc45cf442e28ea658e0201,0x1160df6cf376423f82abc45cf442e28ea658e0201,0xda61000f376423f82abc45cf442e28ea658e0201],[32,0x183d8e9f667ffab245aa5cbc7fd3cd83774aa8e0007]]
          (by decide +kernel)
    · exact sheet 146
          [[1,0x1f3d8e9f667ffab245aa5cbc7fd3cd83774aa8e0007],[3,0x2e649aa9b734686b27fee64db667c81c046920001,0x19601f2950057dd1347de5639a9f2740117ca8e0007,0x1bc6e43bdb46b6a3221d92229ec5059abca920001,0x92a73e819bde9ed544eb7d6a4dabe3a83e4a8e000b,0x621a950057dd1347de5639a9f2740117ca920001],[0x10000000000000000000000000000000000000,0x19e905a90db7b3b1e32f4d3a51db2374ed05a055801,0x223bc6e43bdb46b6a3221d92229ec5059abca8d000b,0x1206f2950057dd1347de5639a9f2740117ca7e0c01,0x144d9015aa52cd9762cc547100b836a992e17e0c01,0x1cf7ec4ab056e07ece7b0f45e679c12e592e18f0005,0x1d0673362056e07ece7b0f45e679c12e592e18f0005,0x28fc461000f376423f82abc45cf442e28ea658d000d,0xd0accfb70f376423f82abc45cf442e28ea658f0007,0x122083e0ff27cde6b27fee64db667c81c046582401,0x1b5da280d49ac0284c51b9ecf00335e517ca7e0c01,0x25a104143bdb46b6a3221d92229ec5059abca8e0007,0x23bcfad72127ac1b3854f49e5553c724592e18d000b,0x290ee3c66ecf63f407888d18880be5a50fee18d000d,0x1bc9c41e374dc91fcf09c546f34c7414a07918e0007,0x151d6ab1decf63f407888d18880be5a50fee18d0107,0x1df9bd15aa52cd9762cc547100b836a992e17e0c01,0x1e4d9015aa52cd9762cc547100b836a992e17e0c01,0x1d2e649aa9b734686b27fee64db667c81c0468e0007,0x1f859015aa52cd9762cc547100b836a992e17e0c01,0x2206f2950057dd1347de5639a9f2740117ca7e0c01],[7,0x1d1bc6e43bdb46b6a3221d92229ec5059abca8e0007,0xeaa8344c7fb6aeb9be11d63b75e36960a31a403301,0xc59d5694ea074030f09c546f34c7414a07918f0007,0xc69c41e374dc91fcf09c546f34c7414a07918f0007,0x33d0f035ce18adba0e563b75e36960a31a731301,0x1e2a73e819bde9ed544eb7d6a4dabe3a83e4a8e000b,0xc2e649aa9b734686b27fee64db667c81c0468e0011,0x158846e43bdb46b6a3221d92229ec5059abca8e000d,0x5a9ffddd81de6880a783180b3ac54c592e1731301,0x24c0e68c735ce18adba0e563b75e36960a31a8d000d],[10],[11],[12],[17],[22],[28],[32]]
          (by decide +kernel)
    · exact sheet 147
          [[2],[6],[10],[14],[17],[20,0x4e013388d5456c26546b8ad4d0bddfbb353930001,0x260631f1482fb81c13dd58a26c321dfd01484711501,0x261f7ddd1056881c13dd58a26c321dfd01484711501,0x2bcfe99227af28e96cd52083e788cada9627761201,0x5e3606983b5764ec96cd52083e788cada9627900007,0x1463825780a94ec96cd52083e788cada9627631e01,0x2e6ed49bb5764ec96cd52083e788cada9627761201,0x162bc328f2e228e96cd52083e788cada9627631e01,0xfb0e36d82fb81c13dd58a26c321dfd01484761201,0x18a009e5754f28e96cd52083e788cada9627631e01,0x2962785582fb81c13dd58a26c321dfd01484890601,0x1145a22a056881c13dd58a26c321dfd01484761201,0x121cb55582fb81c13dd58a26c321dfd01484761201,0x2af73712056881c13dd58a26c321dfd01484890601,0x2bce4a3d82fb81c13dd58a26c321dfd01484890601,0x309e92c3082fb81c13dd58a26c321dfd01484910005,0x58efa185babd6a462c7aa3fa8b824d6d1d53075801],[26,0x3074a4126f5345be13dd58a26c321dfd01484910005,0x5c582005582fb81c13dd58a26c321dfd014848c0207,0x4c4a2785582fb81c13dd58a26c321dfd014848f0105],[0x33c4a7bc5f43ddb9de4c36a9919aa77325ed08],[32,0x9541ebf64a007feef480870b6b8fe3ef630025c01,0xa72e2f9616407feef480870b6b8fe3ef630025c01,0xd8e0c7ff675fbfeef480870b6b8fe3ef630025c01,0x3a038faaf6bf9f5e83805807b6ff91773ea3830a01]]
          (by decide +kernel)
    · exact sheet 148
          [[1],[5],[9,0x6d51fc461a31f4e6affe391c7ed76a86adcde015c01],[14,0x3a33cbe55de47da990ed5f3c99ebaf4c592e1900201],[18],[23],[27],[32]]
          (by decide +kernel)
    · exact sheet 149
          [[4],[7],[10],[14],[15],[16],[17],[23],[27],[32]]
          (by decide +kernel)
    · exact sheet 150
          [[3,0xd530f09a6f02ce52081d730b2318633a60df8751401,0x1c91b770b44e1a1eba24e07e93dbdc7d43698045c01,0xfa0320d6f02ce52081d730b2318633a60df87a1101,0x1830b9056f02ce52081d730b2318633a60df88d0501],[6],[10],[15],[20],[23],[27],[32]]
          (by decide +kernel)
    · exact sheet 151
          [[0x1d1e9e59f5962cb88d0adebf61e6fe30c555561],[3],[4],[8],[12],[17],[21],[26],[32]]
          (by decide +kernel)
    · exact sheet 152
          [[1],[4,0x11832a45084cea5f3cfcfc33ec0c2ba632b6e980001],[7,0x6cc5b8ab2dc6b3ee0d6baa638e8cce3d4000320b5801,0x7376e08c720d25d74aa452a7341db74ff8ce79950005,0x73b0fc3a320d25d74aa452a7341db74ff8ce79950005,0x971832a45084cea5f3cfcfc33ec0c2ba632b6e940007,0x96a53c38c45b6b51ef320b0924991ac1b4b032940007,0x343f8a1fa64f3f58bb789fa186118fe8f5fa79950007,0x751832a45084cea5f3cfcfc33ec0c2ba632b6e940007,0x3c56e71e64f3f58bb789fa186118fe8f5fa798c0701,0x1b3278065a25dc04b6dadae76be9e7f0477f3d94000b],[10],[13,0xc36bb923d761c596d023d803f7e8b85d910ab292010b,0x61687457a6c596d023d803f7e8b85d910ab27e1001,0x33c401c57a6c596d023d803f7e8b85d910ab2910401,0x80696ea52ac75309e374cc4c93bab8d54541c2055c01,0x651381ab3c9ec244d33de9e25a249ace8f082632101,0x14536e71e64f3f58bb789fa186118fe8f5fa7995000b],[15,0xb844c62e4d4f1f865d76cc0c850860fdc1ba29940007],[0x575bdb0de0c28629a7209c3e25b4fa925000028],[21],[23],[29],[32]]
          (by decide +kernel)
    · exact sheet 153
          [[3],[7],[10],[14],[17],[22,0x89d4db6863c6e96379e5e60b99130d262bd30c920401,0x8a71ed178462296379e5e60b99130d262bd30c920401,0x927f98a7bcbd616379e5e60b99130d262bd30c642101,0x96c5051823c6e96379e5e60b99130d262bd30c771501,0x976216c74462296379e5e60b99130d262bd30c771501,0x1311b2ba41516430bc2d6db67894e979f4e8e6f035e01,0x131530da41516430bc2d6db67894e979f4e8e6f035e01,0x6a6d17739b0814730c4c49f11979d847ed79f691e01,0x904db6863c6e96379e5e60b99130d262bd30c8f0601,0x2d0582e63c6e96379e5e60b99130d262bd30c7c1201,0x9a1ed178462296379e5e60b99130d262bd30c8f0601,0x9a0cbd6863c6e96379e5e60b99130d262bd30c920401,0x419ae7c35f18416379e5e60b99130d262bd30c960007,0x1894c404b86e3c14730c4c49f11979d847ed79f940107,0x16987ed4246e3c14730c4c49f11979d847ed79f960005,0x16a2d66140ea3c14730c4c49f11979d847ed79f960005,0xa9ded4246e3c14730c4c49f11979d847ed79f990001,0x12d0582e63c6e96379e5e60b99130d262bd30c7c1201,0xa38bd932648814730c4c49f11979d847ed79f990001,0x193cbd6863c6e96379e5e60b99130d262bd30c8f0601,0x1b00cbd6863c6e96379e5e60b99130d262bd30c960005],[27,0xa7652d4246e3c14730c4c49f11979d847ed79f970101,0x28b557c630ee96379e5e60b99130d262bd30c960201,0x24b9ba863c6e96379e5e60b99130d262bd30c960201,0x1d8386d0e1d46def4e5e60b99130d262bd30c960201,0x19ae7c35f18416379e5e60b99130d262bd30c960201],[32,0xb00cbd6863c6e96379e5e60b99130d262bd30c950013,0xa292770a56b43f5896823379b798fd4db9c8b075c01]]
          (by decide +kernel)
    · exact sheet 154
          [[2,0x177e68e7ed67974b22eb7670c320a59a7365eb9a0001,0x1732e1ffa267974b22eb7670c320a59a7365eb9a0001,0x1619c407a267974b22eb7670c320a59a7365eb9a0001,0x17215698c4a8bc2ea28d612e11a679725ee9eb9a0001,0x15f92e98c4a8bc2ea28d612e11a679725ee9eb9a0001,0x14995698c4a8bc2ea28d612e11a679725ee9eb9a0001,0x1952cfc648aab4e72ffb3ba3b10857fd5251a9b055d01,0x19578834cd5ab4e72ffb3ba3b10857fd5251a9b055d01,0x1960144c29087516edfb3ba3b10857fd5251a9b055d01,0x14223a7e03d42b3e86db9b97ae46e784e9a83d0900405,0x7880b110678f6c23cf0f12fc63c325c1026db6b1d01,0x18c702ca6d67f6c23cf0f12fc63c325c1026db910501],[4,0x2dbbeefff2de3cf75685d5fb8fc2f656ae9eb9a0001,0x19309ffa267974b22eb7670c320a59a7365eb9a0001,0xaf74628e8114e7109e0135deb87efdcae9eb9a0001,0x117e095004e610490e4e9cd496d9b2c3ca23540950105,0x19a8eabd407d7bb10f553a53475449de9b940c0970005,0xc8702ca6d67f6c23cf0f12fc63c325c1026db970007,0x19c051ae5e26f8be2a3605bb1056c60678379eb0d5801],[0x106139129a247927cf561d4ba711eefb6f00007e,0x1e39309ffa267974b22eb7670c320a59a7365eb970005,0x5fe23c97fadc859790d1fc0f07385efbdb2df045e01,0x65ed4246e3c14730c4c49f11979d847ed79f8e0701,0x13992ed1d0b8670ef14e3c1d96d82492cdfc0c0950105,0x29079ef9efe79b72877456c527fe1e9ccdfc0c095000b,0x139bf49151ed121388030cc634d0d18315470c0950105,0xe6a7932b5492852722eb7670c320a59a7365eb5b2701,0x13a0ff0456de841388030cc634d0d18315470c0950107,0x2506ed5e5b3e3135f87bf3439e78a05103744c0960007,0x8bd6352a076f0d22a79de475d9d92795639eb602401,0x1d99309ffa267974b22eb7670c320a59a7365eb970005,0x158a4e80bac30f38233653e582ac8c0ddcae9eb950105,0x1d8aa9b48a267974b22eb7670c320a59a7365eb970005,0x1585b09ffa267974b22eb7670c320a59a7365eb950105,0xbc23a7e03d42b3e86db9b97ae46e784e9a83d0970007,0xe51f6c97fadc859790d1fc0f07385efbdb2df045e01,0x13fe095004e610490e4e9cd496d9b2c3ca23540950105,0x109215aa5c49a619c5c0dd613d0f7e6e08756b8e0701,0x1d8cdc29efe79b72877456c527fe1e9ccdfc0c0970005,0x1424fa0ab0843135f87bf3439e78a05103744c0950105,0x17a0ab0843135f87bf3439e78a05103744c08e0701,0x1c57add1ae8e2b3e86db9b97ae46e784e9a83d0970005,0x145cfd4e03d42b3e86db9b97ae46e784e9a83d0950105,0xe48702ca6d67f6c23cf0f12fc63c325c1026db970007,0x1c669ae84af7a3743c9b9b97ae46e784e9a83d0970005,0x146bb6f66ee2b93e86db9b97ae46e784e9a83d0950105,0xac6af36d67f6c23cf0f12fc63c325c1026db7b1301,0x247e095004e610490e4e9cd496d9b2c3ca23540960007,0x1ce23a7e03d42b3e86db9b97ae46e784e9a83d0970005,0x1e51f6c97fadc859790d1fc0f07385efbdb2df045e01,0x5db997efe79b72877456c527fe1e9ccdfc0c07b1301],[6],[7,0x52ca15aa5c49a619c5c0dd613d0f7e6e08756b96000b,0x1de23a7e03d42b3e86db9b97ae46e784e9a83d096000b],[10],[15],[20],[26],[32]]
          (by decide +kernel)
    · exact sheet 155
          [[4],[8],[12],[16],[20,0x2605cac4d80aa117fc3070778208e7cc7d8ce79791501,0x2613c344d80aa117fc3070778208e7cc7d8ce79791501,0x5e0d71d1c2a00992ae7a3a3328a1c2de2d1dc32980005,0x6c743ce5ff2e2eb9fc3070778208e7cc7d8ce79980007,0x46287544ab7c7bf0ae7a3a3328a1c2de2d1dc32960107,0x5e36d00634900992ae7a3a3328a1c2de2d1dc32980005,0x3e52f1d1c2a00992ae7a3a3328a1c2de2d1dc32990005,0x5c65b158e80aa117fc3070778208e7cc7d8ce7997000b,0x3e7a363d8ac6d992ae7a3a3328a1c2de2d1dc32990005,0x5e5e9d97d5a94a21e87a3a3328a1c2de2d1dc32980005,0xfaa70a680aa117fc3070778208e7cc7d8ce797e1201,0x2e6c3dbd8ac6d992ae7a3a3328a1c2de2d1dc3297000d,0x295c058e80aa117fc3070778208e7cc7d8ce79910601,0x1089f8a680aa117fc3070778208e7cc7d8ce797e1201,0x2a3b8d8e80aa117fc3070778208e7cc7d8ce79910601,0x57e1f61f8a8b7a7fc3070778208e7cc7d8ce79632301,0x58c17e1f8a8b7a7fc3070778208e7cc7d8ce79632301],[0x3123ab37ce6d6b776e0257e2f535ccf24d00017f,0x7065b158e80aa117fc3070778208e7cc7d8ce79980007,0x6652f1d1c2a00992ae7a3a3328a1c2de2d1dc32960107],[27,0x81fc04cf60d1d710e9e8281c602a0be4124e0c5980007],[30],[32]]
          (by decide +kernel)
    · exact sheet 156
          [[3],[7,0x784e2aca9d35720d60c403eecf3a9defdcae9eb980007],[10],[13],[17],[22],[27],[32]]
          (by decide +kernel)
    · exact sheet 157
          [[4],[7],[10],[14],[15],[20],[26],[32,0xb23fd5b52cf5ab7d77a16121c3052f24eb613169b0101,0x6cdeb357db4ff2d33094988e7a57b85bf49795850f01]]
          (by decide +kernel)
    · exact sheet 158
          [[2],[6],[10],[15],[20],[23],[27],[32]]
          (by decide +kernel)
    · exact sheet 159
          [[2],[3],[7],[11],[16],[20],[26],[32,0x2a11517db71484bcdbc3978ba9e64e2c41778e979d0101,0x2a7195d74dc3657cdbc3978ba9e64e2c41778e979d0101,0x2a814d674dc3657cdbc3978ba9e64e2c41778e979d0101,0x59824b284001608c0dfb50c117c7334ebd306667036201,0xc99592cf39625edcee7131f00c45c7e69331c149c0201,0xc8855e8c2e7452dcee7131f00c45c7e69331c149c0201,0xc778d435ce7452dcee7131f00c45c7e69331c149c0201,0xc4903485cb9452dcee7131f00c45c7e69331c149c0201,0xc295d435ce7452dcee7131f00c45c7e69331c149c0201]]
          (by decide +kernel)
    · exact sheet 160
          [[3,0x1014d674dc3657cdbc3978ba9e64e2c41778e97a00001],[5,0x3192872b72f28e768f48d4dba79800ef76d216089d0005,0x50ab396ff1bf1ca93e69995c1bfa8e8254d52088c0c01,0x73a95d435ce7452dcee7131f00c45c7e69331c149c0007,0x3412872b72f28e768f48d4dba79800ef76d216089d0005,0x55a95d435ce7452dcee7131f00c45c7e69331c149b0105,0x775bed6ff1bf1ca93e69995c1bfa8e8254d52088c0c01,0x78ab396ff1bf1ca93e69995c1bfa8e8254d52088c0c01],[7,0x7498237f37b81c341b61d5cf0312a9bb33d894a39c0007,0x39130273773a22a0ad14d9cf49e32deaf8be72088f0a01,0x99a95d435ce7452dcee7131f00c45c7e69331c149c0007,0x3d2872b72f28e768f48d4dba79800ef76d21608940701,0x5b495d435ce7452dcee7131f00c45c7e69331c149b0105],[10],[13,0xbb76bf37bc43a2e37ce75b6119a73c5626027c239b000d,0x34746303c88a2e37ce75b6119a73c5626027c23990401,0x14c0d3761f33a68ca9d91a5730e61447671a093990401,0x3ae972125c73bad54bd91a5730e61447671a093582d01,0x6de9d7348b77041e00d1905379c496634390a18990401,0x5460872b72f28e768f48d4dba79800ef76d216089e0005],[0x52ec30ee2c58a55989a3f44efdcac9d8e1f0028ab,0xb623647a6e2207c72dc34f4991036e5484a82e889c0007],[17],[19],[21],[27],[32]]
          (by decide +kernel)
    · exact sheet 161
          [[4],[7],[11],[16],[21,0x92c4485ec5019cdec20a8eb257a26ad090eea9916c2101,0x974196cf2c0b24dec20a8eb257a26ad090eea9917f1501,0xb8eadf6434e2dcbe8a01bf853083fda19bc011a841201,0x11fb1330434e2dcbe8a01bf853083fda19bc011a970601,0xbcb2b5a7e9f85cbe8a01bf853083fda19bc011a841201,0x123790947e9f85cbe8a01bf853083fda19bc011a970601,0x130894f1f6c0b24dec20a8eb257a26ad090eea9919e0005,0xce4f6513e9f85cbe8a01bf853083fda19bc011a841201,0x12fec3d704b6fe4dec20a8eb257a26ad090eea9919e0005,0x13515b8b3e9f85cbe8a01bf853083fda19bc011a970601,0x31507e56c0b24dec20a8eb257a26ad090eea991841201,0x9816d1f6c0b24dec20a8eb257a26ad090eea991970601,0xd8208005f3ac5cbe8a01bf853083fda19bc011a841201,0x13ee6d3a5f3ac5cbe8a01bf853083fda19bc011a970601,0xdb7cccb3e9f85cbe8a01bf853083fda19bc011a841201,0x142432053e9f85cbe8a01bf853083fda19bc011a970601,0xa1c61996c0b24dec20a8eb257a26ad090eea991970601,0x14593d8b3e9f85cbe8a01bf853083fda19bc011a970601,0x13ddc2cef803af9cab0e488cc20ca7de8c5e8bb8d970407,0x1c1a31a162c0b24dec20a8eb257a26ad090eea9919e0007,0x6a215b8b3e9f85cbe8a01bf853083fda19bc011a9e0007,0xa911f8b3e9f85cbe8a01bf853083fda19bc011aa10001,0xa593d8b3e9f85cbe8a01bf853083fda19bc011aa10001,0xc9233545ed7e4dec20a8eb257a26ad090eea991711e01,0x19816d1f6c0b24dec20a8eb257a26ad090eea991970601],[27,0x130516d1f6c0b24dec20a8eb257a26ad090eea9919e0007,0xa6994de4e3e402cbe8a01bf853083fda19bc011a9f0101,0x38a2d1f6c0b24dec20a8eb257a26ad090eea9919e0201,0x2d005336b5324dec20a8eb257a26ad090eea9919e0201,0x2904b5f6c0b24dec20a8eb257a26ad090eea9919e0201,0x2516d1f6c0b24dec20a8eb257a26ad090eea9919e0201,0x21ce8241661825a3d0a8eb257a26ad090eea9919e0201,0x1df977a675c7cdec20a8eb257a26ad090eea9919e0201,0x1a31a162c0b24dec20a8eb257a26ad090eea9919e0201,0xfb5f53c8995b66c20a8eb257a26ad090eea9919e0201],[32,0x3a593d8b3e9f85cbe8a01bf853083fda19bc011a9e000b,0x282e65c5425a26d766c32ec31de9b8dc61caed1e076101]]
          (by decide +kernel)
    · exact sheet 162
          [[2,0x1e0f97cfb7b2f048fb52e0a45ae807922b8aa370e9e0007,0x17a3ad6e22909d51a77ad6c25e8d5286f0df133ea20001,0x170b97d2fc7da9f1a77ad6c25e8d5286f0df133ea20001,0x15abbfd2fc7da9f1a77ad6c25e8d5286f0df133ea20001,0x16d6da983cddcf8caa1b507b77be75e03cf15f3ea20001,0x1719049058017ff599a1889410165a9ce56d5f3ea20001,0x163ec4fd16cadc2caa1b507b77be75e03cf15f3ea20001,0x156d581395fbdc2caa1b507b77be75e03cf15f3ea20001,0x15f0dc9058017ff599a1889410165a9ce56d5f3ea20001,0x14deecfd16cadc2caa1b507b77be75e03cf15f3ea20001,0x14a3d762566c0557947b507b77be75e03cf15f3ea20001,0x1491049058017ff599a1889410165a9ce56d5f3ea20001,0x1ccf97cfb7b2f048fb52e0a45ae807922b8aa370e9c0017,0x10a8f6037b2f048fb52e0a45ae807922b8aa370e861101,0x19397cfb7b2f048fb52e0a45ae807922b8aa370e990501],[0xf8c492ca8509f00c9cebdcecf9605d8aa5d007a08,0x109c5d54f87a8cb3df703a7579778c34c287c5b6d9e000b,0x11fbcad5b2301df6cb3a703531331e75e822e4f3e9f0007,0x2593d8b3e9f85cbe8a01bf853083fda19bc011aa20001,0x1add337b4c7cc79ec1e6f8305f1e467dcf15f3ea20001,0x16bbfd2fc7da9f1a77ad6c25e8d5286f0df133ea20001,0x194b9ce1a52a92ab5110922169a94500dc53d4b6d9e0007,0x9eecfd16cadc2caa1b507b77be75e03cf15f3ea20001,0x51049058017ff599a1889410165a9ce56d5f3ea20001,0x12eb27e60aef3dffcc0b6778a24b0a57c75cc9be9d0013,0x2608dd54f87a8cb3df703a7579778c34c287c5b6d9d000b],[5,0x2636bbfd2fc7da9f1a77ad6c25e8d5286f0df133e9d000d,0x4cbf65a3547b103efc331e43d693af22fba533e0c5e01,0x51fc95a3547b103efc331e43d693af22fba533e0c5e01,0x9570f9186b666ccb3a703531331e75e822e4f3e682401,0x5b790e0e6309103efc331e43d693af22fba533e0c5e01,0x60838113547b103efc331e43d693af22fba533e0c5e01,0xefb1d167586cd8442c0d1799825bc1c363715f3e9f0007],[0x100000000000000000000000000000000000000000],[6,0x265f8684a0604565bb52e0a45ae807922b8aa370e9e0007,0x165a247c0cf8f048fb52e0a45ae807922b8aa370e9d0011,0x1c55d5aaf2f7ba61af57ca064fc2a3187f200739d9e0007,0x164b3765708f78134592e0a45ae807922b8aa370e9e000d,0x2a461b574ca46248fb52e0a45ae807922b8aa370e9c001f,0xe2eb27e60aef3dffcc0b6778a24b0a57c75cc9be9f0007,0x1cf97cfb7b2f048fb52e0a45ae807922b8aa370e9d0013],[7,0x58ce471660029f8048f878353bbb5a4698d4265026501,0x6b27e60aef3dffcc0b6778a24b0a57c75cc9be980601],[11],[15,0xe6499cb39976c3f19b75016c5c3c95c7082152089e0201],[20],[25],[32]]
          (by decide +kernel)
    · exact sheet 163
          [[4],[7],[10],[14],[17],[21,0x22c877ffab876c3f19b75016c5c3c95c7082152089c0401,0x22d6a14b39976c3f19b75016c5c3c95c7082152089c0401,0x23d018f5107d303491775016c5c3c95c7082152085b2d01,0x23de1175107d303491775016c5c3c95c7082152085b2d01,0x2604826b9b876c3f19b75016c5c3c95c708215208811501,0x2501509b0fd50a3f19b75016c5c3c95c7082152086e2101,0x2612abb729976c3f19b75016c5c3c95c708215208811501,0x5e37b61de7ffb0c990f35a93e4e6e14e3a28958a3a00005,0x66298cd259efb0c990f35a93e4e6e14e3a28958a39e0107,0xe4610df71133e6b90f35a93e4e6e14e3a28958a39f000d,0x4c72924b39976c3f19b75016c5c3c95c708215208a00007,0x6c3d555f71709c3f19b75016c5c3c95c708215208a00007,0x29477ffab876c3f19b75016c5c3c95c708215208990601,0xc4b4ddf71709c3f19b75016c5c3c95c7082152089f000d,0x2a2a14b39976c3f19b75016c5c3c95c708215208990601,0x115807cb9976c3f19b75016c5c3c95c708215208861201,0x26e499cb39976c3f19b75016c5c3c95c7082152089c0401,0x193e093e21eb34dc1f0bb4c1c20e4dbd0887b1e3046401,0x1a2cbd1921eb34dc1f0bb4c1c20e4dbd0887b1e3046401,0x1bdcf447afb25abc1f0bb4c1c20e4dbd0887b1e3046401,0x1cc2a06040eb34dc1f0bb4c1c20e4dbd0887b1e3046401,0x254095f71133e6b90f35a93e4e6e14e3a28958a3a30001,0x1ce66c787b63d971fb75016c5c3c95c708215208602a01,0x24610df71133e6b90f35a93e4e6e14e3a28958a3a30001,0x515807cb9976c3f19b75016c5c3c95c708215208861201,0x6b099cb39976c3f19b75016c5c3c95c708215208990601],[25],[27],[32]]
          (by decide +kernel)
    · exact sheet 164
          [[3,0x59322b7021b9a12a27b4599a6a0b16aa6db94b6d9b0501],[7],[11],[16],[21],[27],[32]]
          (by decide +kernel)
    · exact sheet 165
          [[4],[7],[0x8bee9291ead597071844ac454c46349dfd45044a61],[12],[17],[21],[27],[32]]
          (by decide +kernel)
    · exact sheet 166
          [[1],[3],[7,0x20286705eeb392310bccc3c27678bf876a660ee82105e01],[11],[15,0x58e1297db8dadb5fd6fc2dccab09ce234e11d309f0401],[20],[23],[27],[32]]
          (by decide +kernel)
    · exact sheet 167
          [[1],[5],[9],[14],[19],[25],[32,0x29b7f708c4598eaad9effe2ee79af1895779d1ae82a50101,0x29c9e34c6425ceaad9effe2ee79af1895779d1ae82a50101,0x29db91ce6425ceaad9effe2ee79af1895779d1ae82a50101,0x29fb95e4cd76edead9effe2ee79af1895779d1ae82a50101,0x2a0c9928fe25ceaad9effe2ee79af1895779d1ae82a50101,0x2a1d61ce6425ceaad9effe2ee79af1895779d1ae82a50101,0x2a4bebc96453ceaad9effe2ee79af1895779d1ae82a50101,0x2a5bda3e6425ceaad9effe2ee79af1895779d1ae82a50101,0x2a6b91ce6425ceaad9effe2ee79af1895779d1ae82a50101,0xc5512601dc5dbea98baac7bc30fb9215330d8fc29a40201,0xc653879d7fbdb40d8baac7bc30fb9215330d8fc29a40201,0xc42e7832c491ca990baac7bc30fb9215330d8fc29a40201,0xc30fb3f8c7cdca990baac7bc30fb9215330d8fc29a40201,0xc84de7ed7cddb40d8baac7bc30fb9215330d8fc29a40201,0xc62fc11e6511bffd0baac7bc30fb9215330d8fc29a40201,0xc1f4cbd8c7cdca990baac7bc30fb9215330d8fc29a40201,0xc72b3a1e6511bffd0baac7bc30fb9215330d8fc29a40201,0xc510fce4684dbffd0baac7bc30fb9215330d8fc29a40201,0xc108756dc6526f44b52ac7bc30fb9215330d8fc29a40201,0xbff48a7232bbd6990baac7bc30fb9215330d8fc29a40201,0xc309be5966d264a8b52ac7bc30fb9215330d8fc29a40201,0xbee4562f27cdca990baac7bc30fb9215330d8fc29a40201,0xc405375966d264a8b52ac7bc30fb9215330d8fc29a40201,0xc1f5d35dd33bcbfd0baac7bc30fb9215330d8fc29a40201,0xbdd7cbd8c7cdca990baac7bc30fb9215330d8fc29a40201,0xbeda2d746b2dbffd0baac7bc30fb9215330d8fc29a40201,0xbaef2c28c4edca990baac7bc30fb9215330d8fc29a40201,0xc0d48dc4684dbffd0baac7bc30fb9215330d8fc29a40201,0xbbf18dc4684dbffd0baac7bc30fb9215330d8fc29a40201,0xb9f044d8c7cdca990baac7bc30fb9215330d8fc29a40201,0xcf2b3a1e6511bffd0baac7bc30fb9215330d8fc29a40201,0xb8f4cbd8c7cdca990baac7bc30fb9215330d8fc29a40201,0xce0c75e4684dbffd0baac7bc30fb9215330d8fc29a40201,0xbdebee14656dbffd0baac7bc30fb9215330d8fc29a40201,0xbbf18dc4684dbffd0baac7bc30fb9215330d8fc29a40201,0xbced06c4684dbffd0baac7bc30fb9215330d8fc29a40201,0xbaf614c4684dbffd0baac7bc30fb9215330d8fc29a40201,0xcc05375966d264a8b52ac7bc30fb9215330d8fc29a40201,0xcaf14c5dd33bcbfd0baac7bc30fb9215330d8fc29a40201,0xc4ed06c4684dbffd0baac7bc30fb9215330d8fc29a40201,0xc3f18dc4684dbffd0baac7bc30fb9215330d8fc29a40201]]
          (by decide +kernel)
    · exact sheet 168
          [[2,0x7d54ab1d8dc2ac4c335d060cbef5437eaeb6b1fdc6a40007,0x5d17aa9a882175bd3533348d5400c72078bea6be6a80001,0x59bb5071739181acb533348d5400c72078bea6be6a80001,0x5d0951f012dced20af1718c2e6c6800f9ecf077e6a80001,0x54043a1012dced20af1718c2e6c6800f9ecf077e6a80001,0x52e951f012dced20af1718c2e6c6800f9ecf077e6a80001],[4,0xeb91ce6425ceaad9effe2ee79af1895779d1ae82a80001,0x8bb5071739181acb533348d5400c72078bea6be6a80001,0x1e951f012dced20af1718c2e6c6800f9ecf077e6a80001],[7,0x890bb5071739181acb533348d5400c72078bea6be6a3000b,0x3333cae8ef818433d9a020151877f9eb5f721b92c5970a01,0x3359bcca9bbbbc33d9a020151877f9eb5f721b92c5970a01,0x336de696af818433d9a020151877f9eb5f721b92c5970a01,0xc3dfc1bb292676d10a8a959232b0bf4b388f17e69c0701,0x73a84f93adc47002bd853e121e896fa532aa1632c5a50005,0x3bc9cea5135dceaad9effe2ee79af1895779d1ae827c1b01,0x96eb91ce6425ceaad9effe2ee79af1895779d1ae82a3000d,0x33f9348a0684dbffd0baac7bc30fb9215330d8fc29a50007,0x3533cae8ef818433d9a020151877f9eb5f721b92c5970a01,0x96a0a9c71739181acb533348d5400c72078bea6be6a40007,0x968bb5071739181acb533348d5400c72078bea6be6a3000d,0x7262da6e2f50c2645d63a16e9c4c1561e699a3f466086401,0x19b16ff5ecb07f344e4f11280af139b1b69b12a66891301,0x74eb91ce6425ceaad9effe2ee79af1895779d1ae82a40007,0x748bb5071739181acb533348d5400c72078bea6be6a40007,0x7462da6e2f50c2645d63a16e9c4c1561e699a3f466086401,0x50eb91ce6425ceaad9effe2ee79af1895779d1ae82a4000d,0x4f4b91ce6425ceaad9effe2ee79af1895779d1ae82a4000d],[10],[13,0x17045e0e74f35c6cda8e695618bfba951c330c0b6a10401,0x6ba64c9c35b74e3dd01c415491eaf0158e779e9f5a10401,0xbcd5546fbe923e88c9b9165c4ccd788453ba51842046701],[0x4eb63272141824f3fda6a0e6fae77d98de76d269d7d,0xb491bcf51ecb07f344e4f11280af139b1b69b12a66a30017],[15,0xa2b045e0e74f35c6cda8e695618bfba951c330c0b6a30017],[16],[17],[21],[27],[32]]
          (by decide +kernel)
    · exact sheet 169
          [[3],[7],[11],[16],[21,0x92cd992981da6154c7855ac89e8480b94ee7e049d0742101,0x93057b2981da6154c7855ac89e8480b94ee7e049d0742101,0x974ae799e8e3e954c7855ac89e8480b94ee7e049d0871501,0x9782c999e8e3e954c7855ac89e8480b94ee7e049d0871501,0x11f65dc9c1c6c155e3254fe20c2629f15bc2ca60db9f0601,0xb0929fea28e3e954c7855ac89e8480b94ee7e049d0a60007,0x12320ac081c6c155e3254fe20c2629f15bc2ca60db9f0601,0x2ff58e3b0848a954c7855ac89e8480b94ee7e049d0a60007,0x12d783924986c155e3254fe20c2629f15bc2ca60db9f0601,0x31e58b028e3e954c7855ac89e8480b94ee7e049d08c1201,0x131028c081c6c155e3254fe20c2629f15bc2ca60db9f0601,0x98abdea28e3e954c7855ac89e8480b94ee7e049d09f0601,0x3563ab028e3e954c7855ac89e8480b94ee7e049d08c1201,0x9c29fea28e3e954c7855ac89e8480b94ee7e049d09f0601,0x13ad3a6fa2620155e3254fe20c2629f15bc2ca60db9f0601,0xa929fea28e3e954c7855ac89e8480b94ee7e049d09f0601,0x1c220ca4524354154c7855ac89e8480b94ee7e049d0a60007,0xc1e44ce0e8e3e954c7855ac89e8480b94ee7e049d0a70005,0x170ca81ea28e3e954c7855ac89e8480b94ee7e049d0a20207,0xa180ac081c6c155e3254fe20c2629f15bc2ca60dba90001,0xcd3661f1bb0a954c7855ac89e8480b94ee7e049d0791e01,0x13563ab028e3e954c7855ac89e8480b94ee7e049d08c1201,0x19c29fea28e3e954c7855ac89e8480b94ee7e049d09f0601,0x97d164681c6c155e3254fe20c2629f15bc2ca60dba90001,0x9480ac081c6c155e3254fe20c2629f15bc2ca60dba90001,0x25641c0e6b5c4394c7855ac89e8480b94ee7e049d0712301],[27,0x130929fea28e3e954c7855ac89e8480b94ee7e049d0a50105,0x4528f90839f6c54c7855ac89e8480b94ee7e049d0a60201,0x2d17e2a28e3e954c7855ac89e8480b94ee7e049d0a60201,0x2929fea28e3e954c7855ac89e8480b94ee7e049d0a60201,0xb25356adfe9d5a39ef6c677b92351fd161796b4ea7a70101,0x220ca4524354154c7855ac89e8480b94ee7e049d0a60201,0x1e44ce0e8e3e954c7855ac89e8480b94ee7e049d0a60201,0x13c921e85721fdcc7855ac89e8480b94ee7e049d0a60201],[32,0x170929fea28e3e954c7855ac89e8480b94ee7e049d0a60007]]
          (by decide +kernel)
    · exact sheet 170
          [[0xec2297563c486edbf8f3e2b4f0b678ca9b64773d87b,0x2094483b29f67b400ec5aa19530b16259600bc31334a5000b,0x1720fa7280eefc6d1076392eb3f9f123ec0e72bd07aa0001,0x177e6205c1139105b74eef2fd5157aab6bf9149907aa0001,0x1731d352e6009da5b74eef2fd5157aab6bf9149907aa0001,0x16e64c6a9b009da5b74eef2fd5157aab6bf9149907aa0001,0x15c1227280eefc6d1076392eb3f9f123ec0e72bd07aa0001,0x1614df811a319da5b74eef2fd5157aab6bf9149907aa0001,0x1586746a9b009da5b74eef2fd5157aab6bf9149907aa0001,0x17573c77c628e453bacd42ba87ff1f392f2e72bd07aa0001,0x16c72a12ec3bd7b3bacd42ba87ff1f392f2e72bd07aa0001,0x1760affb58dec1cb7629a9f9e09a8d58431c26bd07aa0001,0x167a9b601128e453bacd42ba87ff1f392f2e72bd07aa0001,0x162f1477c628e453bacd42ba87ff1f392f2e72bd07aa0001,0x15a653020b4ce157dacd42ba87ff1f392f2e72bd07aa0001,0x155da78e4559e453bacd42ba87ff1f392f2e72bd07aa0001,0x15e8f6b258dec1cb7629a9f9e09a8d58431c26bd07aa0001,0x14cf3c77c628e453bacd42ba87ff1f392f2e72bd07aa0001,0x149426dd05ca0d7ea52d42ba87ff1f392f2e72bd07aa0001,0x151789c8d80fc1cb7629a9f9e09a8d58431c26bd07aa0001,0x14891eb258dec1cb7629a9f9e09a8d58431c26bd07aa0001,0x1ce05ec5675055d99aba3ab0245845291999dd3d07a10501,0x87a4abb29f67b400ec5aa19530b16259600bc31334a70005,0x14d6626f80b42f6a9be50091579f948514a9ee79777a70007,0x1a04e8bdad7901c6983dcdd7d308db3f40ae74a8d07a60007,0xe5e2ce2d7901c6983dcdd7d308db3f40ae74a8d078e1101,0x16eeb3dad7901c6983dcdd7d308db3f40ae74a8d07a10501],[3,0x146746a9b009da5b74eef2fd5157aab6bf9149907aa0001,0x8f3c77c628e453bacd42ba87ff1f392f2e72bd07aa0001,0x214c1b3f851cbe8df348100b0ca101d52678e83eda4a5000b,0x491eb258dec1cb7629a9f9e09a8d58431c26bd07aa0001,0x97a01e75f8f43d7b86a6821dd3481a84031841d624a70005],[4,0x21c958b903c66040c9f84e7ee9e983c68ddf0b7eda4a60007,0x20d6626f80b42f6a9be50091579f948514a9ee79777a70005,0x20b670846b4cdf01dfabbead10468fc94b5ae72bd07a70005,0x9ffbf6cfd31a8e4126cdcd2d7a1cf6b69fc3601da4a70005],[5,0x2a3e6b3dad7901c6983dcdd7d308db3f40ae74a8d079b0901,0x9e8ee113b44a3c983dcdd7d308db3f40ae74a8d07702401,0xd0f7f473c9943bcda87f8c7c920a4a5405ee1728c026a01,0xdbe77699f9af3b1275db26e5b39ca95c279ec981c026a01,0xfbd961af60ffa3ceaf1d0b2d0ca1652576a61728c026a01],[6],[10],[15,0xe70d3513d0011153abe565af30e2d781420cf632c5a60201],[20,0x137fb9dc220d38e83449870ca6a1b944631a43779a036901],[25],[32]]
          (by decide +kernel)
    · exact sheet 171
          [[4],[7],[10],[14],[17],[0x2c467c602b4d94c93eadba81ed2236a5fd22d65b8978],[23],[25],[32]]
          (by decide +kernel)
    · exact sheet 172
          [[3,0x5b7cf490c558895059058662e7fddbd91b7c37eda4a30501],[7,0x6802db619e552215a51a52447c2acced18f2e72bd07a80007,0x11c1985774a588114511c9c7921f7ccaa534de0144036a01,0x1464c36cc62588114511c9c7921f7ccaa534de0144036a01,0x18067e48c62588114511c9c7921f7ccaa534de0144036a01,0x219cf490c558895059058662e7fddbd91b7c37eda4a00701,0x7464c36cc62588114511c9c7921f7ccaa534de0144046a01],[11],[16,0x38ac03b1b9d0f0ea1fcf055637a8da7c8f0a280f62aa80201,0x87565bc765b71f61906ed9101c5a1b9a5beead8c6a1b5b01,0x58dc72a51944627d27a988d14dac07b7ccbfb7922a086701],[21],[27],[32]]
          (by decide +kernel)
    · exact sheet 173
          [[2],[4],[6],[8],[11],[16],[21],[27,0xb15de77a3054bb9644a44c22c9d5bc1ca02e0ad8c6aab0101],[32]]
          (by decide +kernel)
    · exact sheet 174
          [[3],[6,0x1ac4ba2ded067f3785ac5727439c8e33345175a6a9da036b01,0x1ad341195d067f3785ac5727439c8e33345175a6a9da036b01,0x1b44ba2ded067f3785ac5727439c8e33345175a6a9da036b01],[10,0x1cacba2ded067f3785ac5727439c8e33345175a6a9da036b01],[13],[16],[21],[0x18e7a5f6185ba3b13341b8e915633ebd5e6398937d551],[27],[32]]
          (by decide +kernel)
    · exact sheet 175
          [[4],[8],[12],[15],[20,0x25a6324e23c719976207d671412fd9913816d96f450ea00901,0x247221d53ddadcd90739c855d4a4503b65cb0bddfcce8d1501,0x258d97694ddadcd90739c855d4a4503b65cb0bddfccea00901,0x4a98d00c152f29bbba4b24b110619acb8812c978ce086901,0x209660f57e8c56fc3693af6e654804dc290b96f450e1b5d01,0x7299f59dbfcadcd90739c855d4a4503b65cb0bddfcce841b01,0x72a81ee94ddadcd90739c855d4a4503b65cb0bddfcce970f01,0x3dac39a0cbad1f1db38c118c09c1da05f6f3b6f450e2e5101,0x132f86b17d374ae18231a915d15f1e15f6f3b6f450ea50601,0x3f076fd90e60dd70e254d6065a6f44df9eccadddaf0001],[26,0x4ea383df1c68d2fbe65a5acb202affeef249b64952e3036c01],[32,0x2a08c0bc3e6538818234239bdb2d689ab35df75dfa93ad0101,0x2a374ab73e9338818234239bdb2d689ab35df75dfa93ad0101,0x2a47392c3e6538818234239bdb2d689ab35df75dfa93ad0101,0x5bd3b9ee6c4572292876870ecf7d420ff74cb34cb018ab000d,0xb8589ee6c4572292876870ecf7d420ff74cb34cb018ac0201,0xcd4f487bc2dbc73e30e870ecf7d420ff74cb34cb018ac0201,0xcc3b5d802f452e92876870ecf7d420ff74cb34cb018ac0201,0xca1e9ee6c4572292876870ecf7d420ff74cb34cb018ac0201,0xc735ff36c1772292876870ecf7d420ff74cb34cb018ac0201,0xc63717e6c4572292876870ecf7d420ff74cb34cb018ac0201,0xc53b9ee6c4572292876870ecf7d420ff74cb34cb018ac0201]]
          (by decide +kernel)
    · exact sheet 176
          [[2,0xd7cf6e847c58bc9009408973c128644157dea61728cad0005,0x5e7de2b10608736c4554f0377c12125927f24d9c07fb00001,0x5ce1563c373d0a6b5b8841d65663c0e42913d97247fb00001,0x5840b63c373d0a6b5b8841d65663c0e42913d97247fb00001,0x52c1563c373d0a6b5b8841d65663c0e42913d97247fb00001],[4,0xeb815e6763df02bb6fdb6a2258e05b863de243247fb00001,0x7fe82b10608736c4554f0377c12125927f24d9c07fb00001],[7,0x78ffe82b10608736c4554f0377c12125927f24d9c07fad0005,0x3378db121ce77dd28ce853c95b8f378fc0eea581a62c9f0a01,0x73bf294c4346cba7ef3acf408851ca4f246cc867862cad0005,0x3bb52d92ed9d38818234239bdb2d689ab35df75dfa93841b01,0x73bec52e6c4572292876870ecf7d420ff74cb34cb018ac000b,0x9bf9abd0187faa292876870ecf7d420ff74cb34cb018aa0107,0x48f0bc3e6538818234239bdb2d689ab35df75dfa93a40701,0x36c3282b10608736c4554f0377c12125927f24d9c07f9f0a01,0x3552e93070ad45d28ce853c95b8f378fc0eea581a62c9f0a01,0x94008fce45322373e6555ba732e98985182b85d0ea2cac0007,0x6a0e1682f8ea53599014f1c97ce9fefcb72bf080b7af056b01,0x767fe82b10608736c4554f0377c12125927f24d9c07fad0005,0x5631e82b10608736c4554f0377c12125927f24d9c07fab0105,0x500efef8a91a9cc96af00480c52f25b91a50022a16acab0105,0x1565e814189b776d31fed3d8e634008f7a4c307862c911301,0x40dabb201900de13fbaa629e57b84f1905aa88093ffa40701,0x75d3b9ee6c4572292876870ecf7d420ff74cb34cb018ad0005,0x747fe82b10608736c4554f0377c12125927f24d9c07fac0007,0x3915e7a9d0e585610a8ca83520ed35370df19c9c41ef9f0a01,0x6c63e3d1a3d253599014f1c97ce9fefcb72bf080b7af056b01,0x6c7921c2f8ea53599014f1c97ce9fefcb72bf080b7af056b01,0x6c8e1682f8ea53599014f1c97ce9fefcb72bf080b7af056b01,0x6cb40864a5248b599014f1c97ce9fefcb72bf080b7af056b01,0x920efef8a91a9cc96af00480c52f25b91a50022a16acac0007,0x6cc83230b8ea53599014f1c97ce9fefcb72bf080b7af056b01,0x3952e93070ad45d28ce853c95b8f378fc0eea581a62c9f0a01,0x6e8e1682f8ea53599014f1c97ce9fefcb72bf080b7af056b01,0x39d3b9ee6c4572292876870ecf7d420ff74cb34cb018ad0007,0x3eac27f9a4a2373e6555ba732e98985182b85d0ea2ca40701,0xa60efef8a91a9cc96af00480c52f25b91a50022a16acab000b,0x77d80300d9c52549a01e027589bd75739cb90e0e68bcac000b],[10],[0x4ab6f1e24912eb1399c52abb4029bc381b2ac9ba77ff8],[12],[13,0x428aa7a9d0e585610a8ca83520ed35370df19c9c41efa40701],[14,0x960efef8a91a9cc96af00480c52f25b91a50022a16acad0005],[15],[20],[25],[32]]
          (by decide +kernel)
    · exact sheet 177
          [[3],[7],[11],[16],[21,0x1de709c7e04b1fa53993b8fa11dc28914db9630fdb2b10001,0x930b7c5ff31c23d0ceb8ea81c3cd1b853b3b6f3b659d7c2101,0x93435e5ff31c23d0ceb8ea81c3cd1b853b3b6f3b659d7c2101,0x9788cad05a25abd0ceb8ea81c3cd1b853b3b6f3b659d8f1501,0x97c0acd05a25abd0ceb8ea81c3cd1b853b3b6f3b659d8f1501,0x9c2e83209a25abd0ceb8ea81c3cd1b853b3b6f3b659da20901,0xb0f97f51533a6d9dbf1c028e6dd8f256f6f3b6f450e941201,0x117bfd2f1533a6d9dbf1c028e6dd8f256f6f3b6f450ea70601,0xb4c15595084fed9dbf1c028e6dd8f256f6f3b6f450e941201,0x11b87a935084fed9dbf1c028e6dd8f256f6f3b6f450ea70601,0x9cc9779a9a25abd0ceb8ea81c3cd1b853b3b6f3b659da20901,0x17969a05bd844fed9dbf1c028e6dd8f256f6f3b6f450eae0005,0xf9da278a1084fed9dbf1c028e6dd8f256f6f3b6f450eaf0005,0x1710865209a25abd0ceb8ea81c3cd1b853b3b6f3b659dad000b,0xc2d3b21d844fed9dbf1c028e6dd8f256f6f3b6f450e941201,0xfa77393931203ed9dbf1c028e6dd8f256f6f3b6f450eaf0005,0xc65e0501084fed9dbf1c028e6dd8f256f6f3b6f450e941201,0x35c3be69a25abd0ceb8ea81c3cd1b853b3b6f3b659d941201,0x1906b5371798a6bd0ceb8ea81c3cd1b853b3b6f3b659dab010d,0x9c8a1209a25abd0ceb8ea81c3cd1b853b3b6f3b659da70601,0x3941de69a25abd0ceb8ea81c3cd1b853b3b6f3b659d941201,0xa0083209a25abd0ceb8ea81c3cd1b853b3b6f3b659da70601,0x156a1d44dc9e0610ceb8ea81c3cd1b853b3b6f3b659d792301,0xd02f1ff31203ed9dbf1c028e6dd8f256f6f3b6f450e941201,0x15a1ff44dc9e0610ceb8ea81c3cd1b853b3b6f3b659d792301,0xd38b6ca1084fed9dbf1c028e6dd8f256f6f3b6f450e941201,0x13a51c041084fed9dbf1c028e6dd8f256f6f3b6f450ea70601,0xa9b779a9a25abd0ceb8ea81c3cd1b853b3b6f3b659da70601,0x13da278a1084fed9dbf1c028e6dd8f256f6f3b6f450ea70601,0xdcdce934c785c99dbf1c028e6dd8f256f6f3b6f450e941201,0x143a33cd4c785c99dbf1c028e6dd8f256f6f3b6f450ea70601,0x9eb661c7f5bcbba6adb8ea81c3cd1b853b3b6f3b659d692d01,0x684bfd2f1533a6d9dbf1c028e6dd8f256f6f3b6f450eae0007,0x1c10865209a25abd0ceb8ea81c3cd1b853b3b6f3b659dae0007,0xa12098a1084fed9dbf1c028e6dd8f256f6f3b6f450eb10001,0xd1149558cf26bd0ceb8ea81c3cd1b853b3b6f3b659d811e01,0x13941de69a25abd0ceb8ea81c3cd1b853b3b6f3b659d941201,0x974f7daefe9bed9dbf1c028e6dd8f256f6f3b6f450eb10001,0x90a278a1084fed9dbf1c028e6dd8f256f6f3b6f450eb10001,0x25a1ff44dc9e0610ceb8ea81c3cd1b853b3b6f3b659d792301],[27,0x199da278a1084fed9dbf1c028e6dd8f256f6f3b6f450eac0107,0x44c65b63225abd0ceb8ea81c3cd1b853b3b6f3b659dae0201,0x40943209a25abd0ceb8ea81c3cd1b853b3b6f3b659dae0201,0x38fb39b8245a929ceb8ea81c3cd1b853b3b6f3b659dae0201,0x34f1b34996dabd0ceb8ea81c3cd1b853b3b6f3b659dae0201,0x30f61609a25abd0ceb8ea81c3cd1b853b3b6f3b659dae0201,0x2d083209a25abd0ceb8ea81c3cd1b853b3b6f3b659dae0201,0x29bfe25447c094c49b8ea81c3cd1b853b3b6f3b659dae0201,0x25ead7b957703d0ceb8ea81c3cd1b853b3b6f3b659dae0201,0xb1de709c7e04b1fa53993b8fa11dc28914db9630fdb2af0101,0x22230175a25abd0ceb8ea81c3cd1b853b3b6f3b659dae0201,0x1e683209a25abd0ceb8ea81c3cd1b853b3b6f3b659dae0201,0x17a7554f6b3e258ceb8ea81c3cd1b853b3b6f3b659dae0201,0x1410a4ed265abd0ceb8ea81c3cd1b853b3b6f3b659dae0201],[32,0xb40ef3416373c53235af5cb5f28db5b02b807f808f89ae000b,0x2349d5e57e2a4c53235af5cb5f28db5b02b807f808f89ae0007,0x5ccdc356005e57874fb4df4b81cf4fa7f2a2b2a1b228e1601,0xdee0c52c805e57874fb4df4b81cf4fa7f2a2b2a1b22a10a01,0x2478e1e6de4de57874fb4df4b81cf4fa7f2a2b2a1b22861b01,0xb8dd5e57e2a4c53235af5cb5f28db5b02b807f808f89ae000b]]
          (by decide +kernel)
    · exact sheet 178
          [[0xe024d5a6db38c13acd4f8031c07d34a851805d2f67fed],[1],[2,0x1073d8657e2a4c53235af5cb5f28db5b02b807f808f89ae000b],[3,0x208a9809c9ab78a5d2d2aaf17803ed384aefbc99177d9ae0007,0x8057e93a9f2610cfa62bac646c7ff89d1e6c3ec2d2b20001,0x419f809fb0c749767ee1ad858809801d090e1ac2d2b20001,0xc387339024c64afbd54f7313cfd096f07ed1bd51011026f01,0xccc149605d5d125de294bd5c8424171f5b3ed3cc191026f01,0xe7b567ba6c88eabcb2e455f8b740159135ecfd51011026f01],[4],[8],[12],[17],[22],[27],[32]]
          (by decide +kernel)
    · exact sheet 179
          [[4],[7],[10],[14],[0x2a06e80f491aa43b067ee809541779df8f481178e37fcd],[18],[19],[21],[27],[32]]
          (by decide +kernel)
    · exact sheet 180
          [[4,0x30ca9f17ac0a85fac99d593e5378b4d046a6c3e6be7d9ae0301,0x339b92d7745cadfac99d593e5378b4d046a6c3e6be7d9802001,0x351aacfcec0a85fac99d593e5378b4d046a6c3e6be7d9931401,0x622e0b92fea024afe10d516c5731f5da6403e6c3ec2d2b00007,0x426533d8ebe024afe10d516c5731f5da6403e6c3ec2d2b10007,0x3b67d59ac0a85fac99d593e5378b4d046a6c3e6be7d9981101,0x5da9f17ac0a85fac99d593e5378b4d046a6c3e6be7d9ab0501,0x1d0fad5956af57db9e537ddc50938c9b026841088b9036f01],[7],[11],[16],[21],[27],[32]]
          (by decide +kernel)
end Pen
theorem A373421asm.r1h2r1h2r1h2 : OMA.R_oeis_a373421_R1_H2_R1_H2_R1.H2 := by
  exact Pen.terminal Pen.assembled.2.2 Pen.assembled.2.1 Pen.assembled.1
end
theorem OMA.solution : type_of% @OMA.S_oeis_a373421.main :=
  OMA.R_oeis_a373421_R1.main A373421asm.r1h1
    (OMA.R_oeis_a373421_R1_H2_R1.main A373421asm.r1h2r1h1
      (OMA.R_oeis_a373421_R1_H2_R1_H2_R1.main A373421asm.r1h2r1h2r1h1 A373421asm.r1h2r1h2r1h2))
