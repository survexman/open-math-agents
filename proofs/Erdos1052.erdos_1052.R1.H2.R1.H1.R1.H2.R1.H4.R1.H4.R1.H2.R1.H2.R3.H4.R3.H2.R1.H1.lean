import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R3_H2_R1
import Mathlib.NumberTheory.LucasPrimality

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R3.H2.R1.H1

/- For each listed pair (k, d), the level e % (2 * 2^k * d) = 2^k * d forces
53^(2^k * d) + 1 to divide the unitary divisor sum. A certified prime factor of
it divides n, and its forced successors yield an odd square, either inside one
successor or across two distinct successors. The method and helper lemmas follow
the merged step R3.H4.R3.H1 (@tharunekam, @OjusSinghal, @proxical and others). -/

namespace OMA.Repeated53Rows

theorem powMod_eq (v b : ℕ) : ∀ (f e : ℕ), e < 16 ^ f →
    @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % v) f e = b ^ e % v
  | 0, e, h => by
    have he : e = 0 := by rw [pow_zero] at h; omega
    rw [he, pow_zero]
    rfl
  | f + 1, e, h => by
    have hlt : e / 16 < 16 ^ f := by rw [pow_succ] at h; omega
    change (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % v) f (e / 16)) ^ 16 * b ^ (e % 16) % v = b ^ e % v
    rw [powMod_eq v b f (e / 16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem prime_dvd_prod_pow {q : ℕ} (hq : q.Prime) :
    ∀ (es : List (ℕ × ℕ)), (∀ e ∈ es, e.1.Prime) → q ∣ (es.map (fun e => e.1 ^ e.2)).prod →
      ∃ e ∈ es, q = e.1
  | [], _, hd => by
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hq.ne_one
  | e :: t, hp, hd => by
    rw [List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · exact ⟨e, List.mem_cons_self,
        (Nat.prime_dvd_prime_iff_eq hq (hp e List.mem_cons_self)).mp (hq.dvd_of_dvd_pow h1)⟩
    · obtain ⟨x, hx, rfl⟩ := prime_dvd_prod_pow hq t (fun a ha => hp a (List.mem_cons_of_mem _ ha)) h2
      exact ⟨x, List.mem_cons_of_mem _ hx, rfl⟩

theorem prime_of_lucas (p g fuel : ℕ) (es : List (ℕ × ℕ)) (hp2 : 2 ≤ p) (hlt : p < 16 ^ fuel)
    (hfac : p - 1 = (es.map (fun e => e.1 ^ e.2)).prod)
    (hpr : ∀ e ∈ es, e.1.Prime)
    (hferm : @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p)
      (fun _ ih n => (ih (n / 16)) ^ 16 * g ^ (n % 16) % p) fuel (p - 1) = 1)
    (hord : es.all (fun e =>
      @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p)
        (fun _ ih n => (ih (n / 16)) ^ 16 * g ^ (n % 16) % p) fuel ((p - 1) / e.1) != 1) = true) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have hcast : ∀ e : ℕ, (g : ZMod p) ^ e = 1 ↔ g ^ e % p = 1 := fun e => by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    change g ^ e % p = 1 % p ↔ g ^ e % p = 1
    rw [h1p]
  refine lucas_primality p (g : ZMod p) ?_ ?_
  · rw [hcast, ← powMod_eq p g fuel (p - 1) (by omega)]
    exact hferm
  · intro q hq hqd
    rw [hfac] at hqd
    obtain ⟨e, he, rfl⟩ := prime_dvd_prod_pow hq es hpr hqd
    have hne := List.all_eq_true.mp hord e he
    rw [bne_iff_ne] at hne
    intro heq
    rw [hcast, ← powMod_eq p g fuel ((p - 1) / e.1) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))] at heq
    exact hne heq

theorem dvd_pow_add_one_of_powMod (b e q f : ℕ) (he : e < 16 ^ f) (hq : 1 ≤ q)
    (hmod : @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % q)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % q) f e = q - 1) :
    q ∣ b ^ e + 1 := by
  rw [powMod_eq q b f e he] at hmod
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod]
  rcases eq_or_lt_of_le hq with rfl | hgt
  · simp
  · rw [Nat.mod_eq_of_lt hgt, Nat.sub_add_cancel hq, Nat.mod_self]

theorem pow53_dvd {e m : ℕ} (h : e % (2 * m) = m) :
    53 ^ m + 1 ∣ 1 + 53 ^ e := by
  have he : e = m * (2 * (e / (2 * m)) + 1) := by
    have hdm := Nat.div_add_mod e (2 * m)
    rw [h] at hdm
    calc e = 2 * m * (e / (2 * m)) + m := hdm.symm
      _ = m * (2 * (e / (2 * m)) + 1) := by ring
  have hodd : Odd (2 * (e / (2 * m)) + 1) := ⟨e / (2 * m), rfl⟩
  have key := Odd.nat_add_dvd_pow_add_pow (53 ^ m) 1 hodd
  rw [one_pow, ← pow_mul, ← he] at key
  rwa [add_comm 1]

theorem mem_pf {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ n) :
    p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩

theorem single_dvd {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors) :
    1 + q ^ n.factorization q ∣ 2 * n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
  exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq

theorem pair_dvd {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (hne : p ≠ q) :
    (1 + p ^ n.factorization p) * (1 + q ^ n.factorization q) ∣ 2 * n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
  have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have product := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r ^ n.factorization r) hsub
  rwa [Finset.prod_pair hne] at product

theorem fac_one {n p : ℕ} (hn : n ≠ 0)
    (unique : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 53)
    (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (hz : p ≠ 53) : n.factorization p = 1 := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have pos := (hpr.dvd_iff_one_le_factorization hn).mp (Nat.dvd_of_mem_primeFactors hp)
  by_contra hne
  have high : 2 ≤ n.factorization p := by omega
  exact hz ((unique p).mp ⟨hpr, h2, (hpr.pow_dvd_iff_le_factorization hn).mpr high⟩)

theorem odd_dvd {n x : ℕ} (cop : Nat.Coprime x 2) (hd : x ∣ 2*n) : x ∣ n :=
  cop.dvd_of_dvd_mul_left hd

theorem chain_step {n p r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 53)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hpn : p ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (edge : r ∣ p+1) : r ∣ n := by
  have pf := mem_pf h.2.ne' hp hpn
  have form := single_dvd h pf
  rw [fac_one h.2.ne' unique pf hp2 hp53, pow_one, Nat.add_comm 1] at form
  exact odd_dvd ((Nat.coprime_primes hr Nat.prime_two).mpr hr2) (edge.trans form)

theorem square {n p r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (pp : p.Prime) (p2 : p ≠ 2) (pz : p ≠ 53) (pn : p ∣ n)
    (rp : r.Prime) (r2 : r ≠ 2) (rz : r ≠ 53) (factor : r^2 ∣ p+1) : False := by
  have pm := mem_pf h.2.ne' pp pn
  have form := single_dvd h pm
  rw [fac_one h.2.ne' unique pm p2 pz, pow_one, Nat.add_comm 1] at form
  have cop := ((Nat.coprime_primes rp Nat.prime_two).mpr r2).pow_left 2
  exact rz ((unique r).mp ⟨rp, r2, odd_dvd cop (factor.trans form)⟩)

theorem collision {n p q r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (pp : p.Prime) (p2 : p ≠ 2) (pz : p ≠ 53) (pn : p ∣ n)
    (qp : q.Prime) (q2 : q ≠ 2) (qz : q ≠ 53) (qn : q ∣ n) (different : p ≠ q)
    (rp : r.Prime) (r2 : r ≠ 2) (rz : r ≠ 53) (dp : r ∣ p+1) (dq : r ∣ q+1) : False := by
  have pm := mem_pf h.2.ne' pp pn
  have qm := mem_pf h.2.ne' qp qn
  have form := pair_dvd h pm qm different
  rw [fac_one h.2.ne' unique pm p2 pz, fac_one h.2.ne' unique qm q2 qz, pow_one, pow_one] at form
  have both : r^2 ∣ (1+p)*(1+q) := by
    simpa only [sq, Nat.add_comm 1] using mul_dvd_mul dp dq
  have cop := ((Nat.coprime_primes rp Nat.prime_two).mpr r2).pow_left 2
  exact rz ((unique r).mp ⟨rp, r2, odd_dvd cop (both.trans form)⟩)

theorem seed {n m q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2*m) = m)
    (qp : q.Prime) (q2 : q ≠ 2) (cert : q ∣ 53^m+1) : q ∣ n := by
  have r : 53 ∣ n := (by decide : 53 ∣ 53^2).trans ((unique 53).mpr rfl).2.2
  have form := single_dvd h (mem_pf h.2.ne' (by decide : Nat.Prime 53) r)
  exact odd_dvd ((Nat.coprime_primes qp Nat.prime_two).mpr q2)
    ((cert.trans (pow53_dvd level)).trans form)

theorem prime_113177 : Nat.Prime 113177 :=
  prime_of_lucas 113177 3 17 [(2, 3), (7, 1), (43, 1), (47, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_172999 : Nat.Prime 172999 :=
  prime_of_lucas 172999 6 17 [(2, 1), (3, 2), (7, 1), (1373, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_235607 : Nat.Prime 235607 :=
  prime_of_lucas 235607 5 17 [(2, 1), (7, 1), (16829, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_241663 : Nat.Prime 241663 :=
  prime_of_lucas 241663 5 17 [(2, 1), (3, 1), (40277, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_852521 : Nat.Prime 852521 :=
  prime_of_lucas 852521 3 17 [(2, 3), (5, 1), (21313, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_1135133 : Nat.Prime 1135133 :=
  prime_of_lucas 1135133 2 17 [(2, 2), (163, 1), (1741, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_1297799 : Nat.Prime 1297799 :=
  prime_of_lucas 1297799 19 17 [(2, 1), (23, 1), (89, 1), (317, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_4281049 : Nat.Prime 4281049 :=
  prime_of_lucas 4281049 14 17 [(2, 3), (3, 2), (37, 1), (1607, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_4511753 : Nat.Prime 4511753 :=
  prime_of_lucas 4511753 3 17 [(2, 3), (7, 1), (80567, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_5767169 : Nat.Prime 5767169 :=
  prime_of_lucas 5767169 3 17 [(2, 19), (11, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_6508181 : Nat.Prime 6508181 :=
  prime_of_lucas 6508181 2 17 [(2, 2), (5, 1), (7, 2), (29, 1), (229, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_6581831 : Nat.Prime 6581831 :=
  prime_of_lucas 6581831 7 17 [(2, 1), (5, 1), (179, 1), (3677, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_7340033 : Nat.Prime 7340033 :=
  prime_of_lucas 7340033 3 17 [(2, 20), (7, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_1132639 : Nat.Prime 1132639 :=
  prime_of_lucas 1132639 3 17 [(2, 1), (3, 1), (13, 2), (1117, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_20387503 : Nat.Prime 20387503 :=
  prime_of_lucas 20387503 3 17 [(2, 1), (3, 2), (1132639, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact prime_1132639)
    (by decide +kernel) (by decide +kernel)

theorem prime_32472031 : Nat.Prime 32472031 :=
  prime_of_lucas 32472031 6 17 [(2, 1), (3, 1), (5, 1), (601, 1), (1801, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_37224449 : Nat.Prime 37224449 :=
  prime_of_lucas 37224449 3 17 [(2, 19), (71, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_5476687 : Nat.Prime 5476687 :=
  prime_of_lucas 5476687 3 17 [(2, 1), (3, 1), (17, 1), (53693, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_54766871 : Nat.Prime 54766871 :=
  prime_of_lucas 54766871 11 17 [(2, 1), (5, 1), (5476687, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact prime_5476687)
    (by decide +kernel) (by decide +kernel)

theorem prime_5484859 : Nat.Prime 5484859 :=
  prime_of_lucas 5484859 2 17 [(2, 1), (3, 1), (739, 1), (1237, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_65818309 : Nat.Prime 65818309 :=
  prime_of_lucas 65818309 14 17 [(2, 2), (3, 1), (5484859, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact prime_5484859)
    (by decide +kernel) (by decide +kernel)

theorem prime_338263 : Nat.Prime 338263 :=
  prime_of_lucas 338263 3 17 [(2, 1), (3, 1), (56377, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_83212699 : Nat.Prime 83212699 :=
  prime_of_lucas 83212699 2 17 [(2, 1), (3, 1), (41, 1), (338263, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · exact prime_338263)
    (by decide +kernel) (by decide +kernel)

theorem prime_104857601 : Nat.Prime 104857601 :=
  prime_of_lucas 104857601 3 17 [(2, 22), (5, 2)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_120324097 : Nat.Prime 120324097 :=
  prime_of_lucas 120324097 7 17 [(2, 18), (3, 3), (17, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_136314881 : Nat.Prime 136314881 :=
  prime_of_lucas 136314881 3 17 [(2, 21), (5, 1), (13, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_4593761 : Nat.Prime 4593761 :=
  prime_of_lucas 4593761 6 17 [(2, 5), (5, 1), (28711, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_9187523 : Nat.Prime 9187523 :=
  prime_of_lucas 9187523 2 17 [(2, 1), (4593761, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · norm_num
      · exact prime_4593761)
    (by decide +kernel) (by decide +kernel)

theorem prime_183750461 : Nat.Prime 183750461 :=
  prime_of_lucas 183750461 2 17 [(2, 2), (5, 1), (9187523, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact prime_9187523)
    (by decide +kernel) (by decide +kernel)

theorem prime_240648193 : Nat.Prime 240648193 :=
  prime_of_lucas 240648193 5 17 [(2, 19), (3, 3), (17, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_4058371 : Nat.Prime 4058371 :=
  prime_of_lucas 4058371 7 17 [(2, 1), (3, 3), (5, 1), (15031, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_308436197 : Nat.Prime 308436197 :=
  prime_of_lucas 308436197 2 17 [(2, 2), (19, 1), (4058371, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact prime_4058371)
    (by decide +kernel) (by decide +kernel)

theorem prime_391643137 : Nat.Prime 391643137 :=
  prime_of_lucas 391643137 5 17 [(2, 19), (3, 2), (83, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_640584611 : Nat.Prime 640584611 :=
  prime_of_lucas 640584611 2 17 [(2, 1), (5, 1), (3331, 1), (19231, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_1108775861 : Nat.Prime 1108775861 :=
  prime_of_lucas 1108775861 3 17 [(2, 2), (5, 1), (4231, 1), (13103, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_1711276033 : Nat.Prime 1711276033 :=
  prime_of_lucas 1711276033 29 17 [(2, 25), (3, 1), (17, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_2013265921 : Nat.Prime 2013265921 :=
  prime_of_lucas 2013265921 31 17 [(2, 27), (3, 1), (5, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_1651787 : Nat.Prime 1651787 :=
  prime_of_lucas 1651787 2 17 [(2, 1), (109, 1), (7577, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_2071340899 : Nat.Prime 2071340899 :=
  prime_of_lucas 2071340899 3 17 [(2, 1), (3, 1), (11, 1), (19, 1), (1651787, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact prime_1651787)
    (by decide +kernel) (by decide +kernel)

theorem prime_454579 : Nat.Prime 454579 :=
  prime_of_lucas 454579 2 17 [(2, 1), (3, 1), (239, 1), (317, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_2238346997 : Nat.Prime 2238346997 :=
  prime_of_lucas 2238346997 2 17 [(2, 2), (1231, 1), (454579, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact prime_454579)
    (by decide +kernel) (by decide +kernel)

theorem prime_2281701377 : Nat.Prime 2281701377 :=
  prime_of_lucas 2281701377 3 17 [(2, 27), (17, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_2633223997 : Nat.Prime 2633223997 :=
  prime_of_lucas 2633223997 2 17 [(2, 2), (3, 2), (13, 1), (677, 1), (8311, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_2885681153 : Nat.Prime 2885681153 :=
  prime_of_lucas 2885681153 3 17 [(2, 26), (43, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_3221225473 : Nat.Prime 3221225473 :=
  prime_of_lucas 3221225473 5 17 [(2, 30), (3, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_3489660929 : Nat.Prime 3489660929 :=
  prime_of_lucas 3489660929 3 17 [(2, 28), (13, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_4142681797 : Nat.Prime 4142681797 :=
  prime_of_lucas 4142681797 2 17 [(2, 2), (3, 1), (11, 1), (19, 1), (1651787, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact prime_1651787)
    (by decide +kernel) (by decide +kernel)

theorem prime_4194304001 : Nat.Prime 4194304001 :=
  prime_of_lucas 4194304001 3 17 [(2, 25), (5, 3)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_7717519361 : Nat.Prime 7717519361 :=
  prime_of_lucas 7717519361 3 17 [(2, 26), (5, 1), (23, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_7918845953 : Nat.Prime 7918845953 :=
  prime_of_lucas 7918845953 3 17 [(2, 27), (59, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_1444973 : Nat.Prime 1444973 :=
  prime_of_lucas 1444973 2 17 [(2, 2), (31, 1), (43, 1), (271, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_8534010539 : Nat.Prime 8534010539 :=
  prime_of_lucas 8534010539 2 17 [(2, 1), (2953, 1), (1444973, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact prime_1444973)
    (by decide +kernel) (by decide +kernel)

theorem prime_8858370049 : Nat.Prime 8858370049 :=
  prime_of_lucas 8858370049 23 17 [(2, 28), (3, 1), (11, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_8939147333 : Nat.Prime 8939147333 :=
  prime_of_lucas 8939147333 3 17 [(2, 2), (17, 1), (2143, 1), (61343, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_9529458689 : Nat.Prime 9529458689 :=
  prime_of_lucas 9529458689 3 17 [(2, 27), (71, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_9898033153 : Nat.Prime 9898033153 :=
  prime_of_lucas 9898033153 10 17 [(2, 19), (3, 1), (7, 1), (29, 1), (31, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_10871635969 : Nat.Prime 10871635969 :=
  prime_of_lucas 10871635969 7 17 [(2, 27), (3, 4)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_11341398017 : Nat.Prime 11341398017 :=
  prime_of_lucas 11341398017 3 17 [(2, 26), (13, 2)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_12348030977 : Nat.Prime 12348030977 :=
  prime_of_lucas 12348030977 5 17 [(2, 29), (23, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_13555990529 : Nat.Prime 13555990529 :=
  prime_of_lucas 13555990529 3 17 [(2, 27), (101, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_14092861441 : Nat.Prime 14092861441 :=
  prime_of_lucas 14092861441 19 17 [(2, 27), (3, 1), (5, 1), (7, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_19477823489 : Nat.Prime 19477823489 :=
  prime_of_lucas 19477823489 3 17 [(2, 19), (97, 1), (383, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_24159191041 : Nat.Prime 24159191041 :=
  prime_of_lucas 24159191041 7 17 [(2, 29), (3, 2), (5, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_26944208897 : Nat.Prime 26944208897 :=
  prime_of_lucas 26944208897 3 17 [(2, 25), (11, 1), (73, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_29393682433 : Nat.Prime 29393682433 :=
  prime_of_lucas 29393682433 5 17 [(2, 27), (3, 1), (73, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_31491883009 : Nat.Prime 31491883009 :=
  prime_of_lucas 31491883009 13 17 [(2, 20), (3, 2), (47, 1), (71, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_31876710401 : Nat.Prime 31876710401 :=
  prime_of_lucas 31876710401 3 17 [(2, 26), (5, 2), (19, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_35903242241 : Nat.Prime 35903242241 :=
  prime_of_lucas 35903242241 3 17 [(2, 26), (5, 1), (107, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_42446356481 : Nat.Prime 42446356481 :=
  prime_of_lucas 42446356481 6 17 [(2, 25), (5, 1), (11, 1), (23, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_18630067 : Nat.Prime 18630067 :=
  prime_of_lucas 18630067 2 17 [(2, 1), (3, 1), (7, 1), (13, 1), (149, 1), (229, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_46165306027 : Nat.Prime 46165306027 :=
  prime_of_lucas 46165306027 2 17 [(2, 1), (3, 1), (7, 1), (59, 1), (18630067, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact prime_18630067)
    (by decide +kernel) (by decide +kernel)

theorem prime_51204063233 : Nat.Prime 51204063233 :=
  prime_of_lucas 51204063233 3 17 [(2, 26), (7, 1), (109, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_77879836673 : Nat.Prime 77879836673 :=
  prime_of_lucas 77879836673 3 17 [(2, 25), (11, 1), (211, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_78383153153 : Nat.Prime 78383153153 :=
  prime_of_lucas 78383153153 3 17 [(2, 30), (73, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_83751862273 : Nat.Prime 83751862273 :=
  prime_of_lucas 83751862273 11 17 [(2, 31), (3, 1), (13, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_107709726721 : Nat.Prime 107709726721 :=
  prime_of_lucas 107709726721 29 17 [(2, 26), (3, 1), (5, 1), (107, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_108984795137 : Nat.Prime 108984795137 :=
  prime_of_lucas 108984795137 3 17 [(2, 29), (7, 1), (29, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_110595407873 : Nat.Prime 110595407873 :=
  prime_of_lucas 110595407873 3 17 [(2, 30), (103, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_134351945729 : Nat.Prime 134351945729 :=
  prime_of_lucas 134351945729 3 17 [(2, 27), (7, 1), (11, 1), (13, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_140123308033 : Nat.Prime 140123308033 :=
  prime_of_lucas 140123308033 5 17 [(2, 29), (3, 2), (29, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_146198757377 : Nat.Prime 146198757377 :=
  prime_of_lucas 146198757377 3 17 [(2, 21), (7, 1), (23, 1), (433, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_183676960769 : Nat.Prime 183676960769 :=
  prime_of_lucas 183676960769 3 17 [(2, 26), (7, 1), (17, 1), (23, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_192971538433 : Nat.Prime 192971538433 :=
  prime_of_lucas 192971538433 5 17 [(2, 25), (3, 4), (71, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_194884141057 : Nat.Prime 194884141057 :=
  prime_of_lucas 194884141057 10 17 [(2, 29), (3, 1), (11, 2)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_4835357 : Nat.Prime 4835357 :=
  prime_of_lucas 4835357 2 17 [(2, 2), (191, 1), (6329, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_195870641357 : Nat.Prime 195870641357 :=
  prime_of_lucas 195870641357 2 17 [(2, 2), (13, 1), (19, 1), (41, 1), (4835357, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact prime_4835357)
    (by decide +kernel) (by decide +kernel)

theorem prime_203608293377 : Nat.Prime 203608293377 :=
  prime_of_lucas 203608293377 3 17 [(2, 27), (37, 1), (41, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_240786604033 : Nat.Prime 240786604033 :=
  prime_of_lucas 240786604033 5 17 [(2, 28), (3, 1), (13, 1), (23, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_246423748609 : Nat.Prime 246423748609 :=
  prime_of_lucas 246423748609 7 17 [(2, 29), (3, 3), (17, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_276991836161 : Nat.Prime 276991836161 :=
  prime_of_lucas 276991836161 3 17 [(2, 25), (5, 1), (13, 1), (127, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_286554849281 : Nat.Prime 286554849281 :=
  prime_of_lucas 286554849281 3 17 [(2, 27), (5, 1), (7, 1), (61, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_315042562049 : Nat.Prime 315042562049 :=
  prime_of_lucas 315042562049 3 17 [(2, 25), (41, 1), (229, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_315176779777 : Nat.Prime 315176779777 :=
  prime_of_lucas 315176779777 5 17 [(2, 25), (3, 1), (31, 1), (101, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_333665271809 : Nat.Prime 333665271809 :=
  prime_of_lucas 333665271809 3 17 [(2, 28), (11, 1), (113, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_351113576449 : Nat.Prime 351113576449 :=
  prime_of_lucas 351113576449 7 17 [(2, 30), (3, 1), (109, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_352321536001 : Nat.Prime 352321536001 :=
  prime_of_lucas 352321536001 11 17 [(2, 27), (3, 1), (5, 3), (7, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_368696098817 : Nat.Prime 368696098817 :=
  prime_of_lucas 368696098817 5 17 [(2, 27), (41, 1), (67, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_401109680129 : Nat.Prime 401109680129 :=
  prime_of_lucas 401109680129 3 17 [(2, 26), (43, 1), (139, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_418759311361 : Nat.Prime 418759311361 :=
  prime_of_lucas 418759311361 7 17 [(2, 31), (3, 1), (5, 1), (13, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_459494391809 : Nat.Prime 459494391809 :=
  prime_of_lucas 459494391809 3 17 [(2, 26), (41, 1), (167, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_483854909441 : Nat.Prime 483854909441 :=
  prime_of_lucas 483854909441 11 17 [(2, 27), (5, 1), (7, 1), (103, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_734439407617 : Nat.Prime 734439407617 :=
  prime_of_lucas 734439407617 5 17 [(2, 32), (3, 2), (19, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_800474529793 : Nat.Prime 800474529793 :=
  prime_of_lucas 800474529793 5 17 [(2, 29), (3, 1), (7, 1), (71, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_1350767214593 : Nat.Prime 1350767214593 :=
  prime_of_lucas 1350767214593 3 17 [(2, 31), (17, 1), (37, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_1483542102017 : Nat.Prime 1483542102017 :=
  prime_of_lucas 1483542102017 3 17 [(2, 25), (13, 1), (19, 1), (179, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_1540819517441 : Nat.Prime 1540819517441 :=
  prime_of_lucas 1540819517441 6 17 [(2, 30), (5, 1), (7, 1), (41, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_1802544087041 : Nat.Prime 1802544087041 :=
  prime_of_lucas 1802544087041 6 17 [(2, 28), (5, 1), (17, 1), (79, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_1805496877057 : Nat.Prime 1805496877057 :=
  prime_of_lucas 1805496877057 7 17 [(2, 29), (3, 1), (19, 1), (59, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_1958706413569 : Nat.Prime 1958706413569 :=
  prime_of_lucas 1958706413569 7 17 [(2, 26), (3, 3), (23, 1), (47, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_2541949550593 : Nat.Prime 2541949550593 :=
  prime_of_lucas 2541949550593 5 17 [(2, 27), (3, 1), (59, 1), (107, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_3341786546177 : Nat.Prime 3341786546177 :=
  prime_of_lucas 3341786546177 3 17 [(2, 25), (13, 1), (47, 1), (163, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_3917412827137 : Nat.Prime 3917412827137 :=
  prime_of_lucas 3917412827137 5 17 [(2, 27), (3, 3), (23, 1), (47, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_4008915763201 : Nat.Prime 4008915763201 :=
  prime_of_lucas 4008915763201 7 17 [(2, 25), (3, 4), (5, 2), (59, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_5102622474241 : Nat.Prime 5102622474241 :=
  prime_of_lucas 5102622474241 11 17 [(2, 26), (3, 1), (5, 1), (37, 1), (137, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_5524569456641 : Nat.Prime 5524569456641 :=
  prime_of_lucas 5524569456641 6 17 [(2, 25), (5, 1), (13, 1), (17, 1), (149, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_5851683225601 : Nat.Prime 5851683225601 :=
  prime_of_lucas 5851683225601 23 17 [(2, 23), (3, 1), (5, 2), (71, 1), (131, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_6146500853761 : Nat.Prime 6146500853761 :=
  prime_of_lucas 6146500853761 17 17 [(2, 27), (3, 1), (5, 1), (43, 1), (71, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_6643777536001 : Nat.Prime 6643777536001 :=
  prime_of_lucas 6643777536001 13 17 [(2, 29), (3, 2), (5, 3), (11, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_9475234725889 : Nat.Prime 9475234725889 :=
  prime_of_lucas 9475234725889 17 17 [(2, 29), (3, 2), (37, 1), (53, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_11674526416897 : Nat.Prime 11674526416897 :=
  prime_of_lucas 11674526416897 20 17 [(2, 28), (3, 1), (7, 1), (19, 1), (109, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_11703366451201 : Nat.Prime 11703366451201 :=
  prime_of_lucas 11703366451201 21 17 [(2, 24), (3, 1), (5, 2), (71, 1), (131, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_22548242759681 : Nat.Prime 22548242759681 :=
  prime_of_lucas 22548242759681 6 17 [(2, 26), (5, 1), (11, 1), (41, 1), (149, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_23406732902401 : Nat.Prime 23406732902401 :=
  prime_of_lucas 23406732902401 23 17 [(2, 25), (3, 1), (5, 2), (71, 1), (131, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_67332470734849 : Nat.Prime 67332470734849 :=
  prime_of_lucas 67332470734849 7 17 [(2, 28), (3, 1), (11, 2), (691, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_69215042142209 : Nat.Prime 69215042142209 :=
  prime_of_lucas 69215042142209 3 17 [(2, 25), (79, 1), (26111, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_105301525135361 : Nat.Prime 105301525135361 :=
  prime_of_lucas 105301525135361 15 17 [(2, 26), (5, 1), (19, 1), (83, 1), (199, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_459135527157761 : Nat.Prime 459135527157761 :=
  prime_of_lucas 459135527157761 3 17 [(2, 25), (5, 1), (89, 1), (97, 1), (317, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_616507088306177 : Nat.Prime 616507088306177 :=
  prime_of_lucas 616507088306177 5 17 [(2, 25), (23, 1), (67, 1), (11923, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_725138119065601 : Nat.Prime 725138119065601 :=
  prime_of_lucas 725138119065601 7 17 [(2, 29), (3, 4), (5, 2), (23, 1), (29, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_1313517466550273 : Nat.Prime 1313517466550273 :=
  prime_of_lucas 1313517466550273 3 17 [(2, 25), (19, 1), (83, 1), (103, 1), (241, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

theorem row_18_5 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 18 * 5)) = 2 ^ 18 * 5) : False := by
  have h104857601 : 104857601 ∣ n := seed h unique level prime_104857601 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 18 * 5) 104857601 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h1291 : 1291 ∣ n := chain_step h unique prime_104857601 (by decide) (by decide) h104857601
    (by norm_num) (by decide) (by decide)
  have h17 : 17 ∣ n := chain_step h unique (by norm_num) (by decide) (by decide) h1291
    (by norm_num) (by decide) (by decide)
  exact square h unique (by norm_num) (by decide) (by decide) h17
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_18_7 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 18 * 7)) = 2 ^ 18 * 7) : False := by
  have h7340033 : 7340033 ∣ n := seed h unique level prime_7340033 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 18 * 7) 7340033 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h13 : 13 ∣ n := chain_step h unique prime_7340033 (by decide) (by decide) h7340033
    (by norm_num) (by decide) (by decide)
  have h139 : 139 ∣ n := chain_step h unique prime_7340033 (by decide) (by decide) h7340033
    (by norm_num) (by decide) (by decide)
  exact collision h unique (by norm_num) (by decide) (by decide) h13
    (by norm_num) (by decide) (by decide) h139 (by decide)
    (r := 7) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem row_18_11 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 18 * 11)) = 2 ^ 18 * 11) : False := by
  have h5767169 : 5767169 ∣ n := seed h unique level prime_5767169 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 18 * 11) 5767169 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h5 : 5 ∣ n := chain_step h unique prime_5767169 (by decide) (by decide) h5767169
    (by norm_num) (by decide) (by decide)
  exact collision h unique prime_5767169 (by decide) (by decide) h5767169
    (by norm_num) (by decide) (by decide) h5 (by decide)
    (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem row_18_13 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 18 * 13)) = 2 ^ 18 * 13) : False := by
  have h136314881 : 136314881 ∣ n := seed h unique level prime_136314881 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 18 * 13) 136314881 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_136314881 (by decide) (by decide) h136314881
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_18_17 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 18 * 17)) = 2 ^ 18 * 17) : False := by
  have h240648193 : 240648193 ∣ n := seed h unique level prime_240648193 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 18 * 17) 240648193 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h120324097 : 120324097 ∣ n := chain_step h unique prime_240648193 (by decide) (by decide) h240648193
    prime_120324097 (by decide) (by decide)
  have h1135133 : 1135133 ∣ n := chain_step h unique prime_120324097 (by decide) (by decide) h120324097
    prime_1135133 (by decide) (by decide)
  exact square h unique prime_1135133 (by decide) (by decide) h1135133
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_18_23 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 18 * 23)) = 2 ^ 18 * 23) : False := by
  have h146198757377 : 146198757377 ∣ n := seed h unique level prime_146198757377 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 18 * 23) 146198757377 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h308436197 : 308436197 ∣ n := chain_step h unique prime_146198757377 (by decide) (by decide) h146198757377
    prime_308436197 (by decide) (by decide)
  exact collision h unique prime_146198757377 (by decide) (by decide) h146198757377
    prime_308436197 (by decide) (by decide) h308436197 (by decide)
    (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem row_18_47 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 18 * 47)) = 2 ^ 18 * 47) : False := by
  have h31491883009 : 31491883009 ∣ n := seed h unique level prime_31491883009 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 18 * 47) 31491883009 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_31491883009 (by decide) (by decide) h31491883009
    (r := 7) (by norm_num) (by decide) (by decide) (by decide)

theorem row_18_71 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 18 * 71)) = 2 ^ 18 * 71) : False := by
  have h37224449 : 37224449 ∣ n := seed h unique level prime_37224449 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 18 * 71) 37224449 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_37224449 (by decide) (by decide) h37224449
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_18_83 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 18 * 83)) = 2 ^ 18 * 83) : False := by
  have h391643137 : 391643137 ∣ n := seed h unique level prime_391643137 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 18 * 83) 391643137 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_391643137 (by decide) (by decide) h391643137
    (r := 293) (by norm_num) (by decide) (by decide) (by decide)

theorem row_18_93 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 18 * 93)) = 2 ^ 18 * 93) : False := by
  have h9898033153 : 9898033153 ∣ n := seed h unique level prime_9898033153 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 18 * 93) 9898033153 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h20479 : 20479 ∣ n := chain_step h unique prime_9898033153 (by decide) (by decide) h9898033153
    (by norm_num) (by decide) (by decide)
  have h5 : 5 ∣ n := chain_step h unique (by norm_num) (by decide) (by decide) h20479
    (by norm_num) (by decide) (by decide)
  have h241663 : 241663 ∣ n := chain_step h unique prime_9898033153 (by decide) (by decide) h9898033153
    prime_241663 (by decide) (by decide)
  have h59 : 59 ∣ n := chain_step h unique prime_241663 (by decide) (by decide) h241663
    (by norm_num) (by decide) (by decide)
  exact collision h unique (by norm_num) (by decide) (by decide) h5
    (by norm_num) (by decide) (by decide) h59 (by decide)
    (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem row_18_97 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 18 * 97)) = 2 ^ 18 * 97) : False := by
  have h19477823489 : 19477823489 ∣ n := seed h unique level prime_19477823489 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 18 * 97) 19477823489 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_19477823489 (by decide) (by decide) h19477823489
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_24_3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 3)) = 2 ^ 24 * 3) : False := by
  have h4008915763201 : 4008915763201 ∣ n := seed h unique level prime_4008915763201 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 3) 4008915763201 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h17 : 17 ∣ n := chain_step h unique prime_4008915763201 (by decide) (by decide) h4008915763201
    (by norm_num) (by decide) (by decide)
  exact square h unique (by norm_num) (by decide) (by decide) h17
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_24_11 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 11)) = 2 ^ 24 * 11) : False := by
  have h77879836673 : 77879836673 ∣ n := seed h unique level prime_77879836673 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 11) 77879836673 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_77879836673 (by decide) (by decide) h77879836673
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_24_13 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 13)) = 2 ^ 24 * 13) : False := by
  have h11341398017 : 11341398017 ∣ n := seed h unique level prime_11341398017 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 13) 11341398017 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h107 : 107 ∣ n := chain_step h unique prime_11341398017 (by decide) (by decide) h11341398017
    (by norm_num) (by decide) (by decide)
  exact square h unique (by norm_num) (by decide) (by decide) h107
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_24_17 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 17)) = 2 ^ 24 * 17) : False := by
  have h1711276033 : 1711276033 ∣ n := seed h unique level prime_1711276033 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 17) 1711276033 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h65818309 : 65818309 ∣ n := chain_step h unique prime_1711276033 (by decide) (by decide) h1711276033
    prime_65818309 (by decide) (by decide)
  have h5 : 5 ∣ n := chain_step h unique prime_65818309 (by decide) (by decide) h65818309
    (by norm_num) (by decide) (by decide)
  have h6581831 : 6581831 ∣ n := chain_step h unique prime_65818309 (by decide) (by decide) h65818309
    prime_6581831 (by decide) (by decide)
  exact collision h unique (by norm_num) (by decide) (by decide) h5
    prime_6581831 (by decide) (by decide) h6581831 (by decide)
    (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem row_24_23 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 23)) = 2 ^ 24 * 23) : False := by
  have h42446356481 : 42446356481 ∣ n := seed h unique level prime_42446356481 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 23) 42446356481 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h6508181 : 6508181 ∣ n := chain_step h unique prime_42446356481 (by decide) (by decide) h42446356481
    prime_6508181 (by decide) (by decide)
  exact collision h unique prime_42446356481 (by decide) (by decide) h42446356481
    prime_6508181 (by decide) (by decide) h6508181 (by decide)
    (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem row_24_29 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 29)) = 2 ^ 24 * 29) : False := by
  have h725138119065601 : 725138119065601 ∣ n := seed h unique level prime_725138119065601 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 29) 725138119065601 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h4511753 : 4511753 ∣ n := chain_step h unique prime_725138119065601 (by decide) (by decide) h725138119065601
    prime_4511753 (by decide) (by decide)
  exact square h unique prime_4511753 (by decide) (by decide) h4511753
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_24_31 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 31)) = 2 ^ 24 * 31) : False := by
  have h315176779777 : 315176779777 ∣ n := seed h unique level prime_315176779777 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 31) 315176779777 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h2267 : 2267 ∣ n := chain_step h unique prime_315176779777 (by decide) (by decide) h315176779777
    (by norm_num) (by decide) (by decide)
  exact square h unique (by norm_num) (by decide) (by decide) h2267
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_24_35 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 35)) = 2 ^ 24 * 35) : False := by
  have h483854909441 : 483854909441 ∣ n := seed h unique level prime_483854909441 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 35) 483854909441 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h10529 : 10529 ∣ n := chain_step h unique prime_483854909441 (by decide) (by decide) h483854909441
    (by norm_num) (by decide) (by decide)
  exact square h unique (by norm_num) (by decide) (by decide) h10529
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_24_43 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 43)) = 2 ^ 24 * 43) : False := by
  have h2885681153 : 2885681153 ∣ n := seed h unique level prime_2885681153 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 43) 2885681153 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h23 : 23 ∣ n := chain_step h unique prime_2885681153 (by decide) (by decide) h2885681153
    (by norm_num) (by decide) (by decide)
  exact collision h unique prime_2885681153 (by decide) (by decide) h2885681153
    (by norm_num) (by decide) (by decide) h23 (by decide)
    (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem row_24_47 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 47)) = 2 ^ 24 * 47) : False := by
  have h3341786546177 : 3341786546177 ∣ n := seed h unique level prime_3341786546177 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 47) 3341786546177 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_3341786546177 (by decide) (by decide) h3341786546177
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_24_59 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 59)) = 2 ^ 24 * 59) : False := by
  have h7918845953 : 7918845953 ∣ n := seed h unique level prime_7918845953 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 59) 7918845953 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h293 : 293 ∣ n := chain_step h unique prime_7918845953 (by decide) (by decide) h7918845953
    (by norm_num) (by decide) (by decide)
  exact collision h unique prime_7918845953 (by decide) (by decide) h7918845953
    (by norm_num) (by decide) (by decide) h293 (by decide)
    (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem row_24_67 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 67)) = 2 ^ 24 * 67) : False := by
  have h616507088306177 : 616507088306177 ∣ n := seed h unique level prime_616507088306177 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 67) 616507088306177 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h967 : 967 ∣ n := chain_step h unique prime_616507088306177 (by decide) (by decide) h616507088306177
    (by norm_num) (by decide) (by decide)
  exact square h unique (by norm_num) (by decide) (by decide) h967
    (r := 11) (by norm_num) (by decide) (by decide) (by decide)

theorem row_24_71 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 71)) = 2 ^ 24 * 71) : False := by
  have h192971538433 : 192971538433 ∣ n := seed h unique level prime_192971538433 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 71) 192971538433 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h113177 : 113177 ∣ n := chain_step h unique prime_192971538433 (by decide) (by decide) h192971538433
    prime_113177 (by decide) (by decide)
  have h852521 : 852521 ∣ n := chain_step h unique prime_192971538433 (by decide) (by decide) h192971538433
    prime_852521 (by decide) (by decide)
  exact collision h unique prime_113177 (by decide) (by decide) h113177
    prime_852521 (by decide) (by decide) h852521 (by decide)
    (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem row_24_73 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 73)) = 2 ^ 24 * 73) : False := by
  have h26944208897 : 26944208897 ∣ n := seed h unique level prime_26944208897 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 73) 26944208897 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h197 : 197 ∣ n := chain_step h unique prime_26944208897 (by decide) (by decide) h26944208897
    (by norm_num) (by decide) (by decide)
  exact square h unique (by norm_num) (by decide) (by decide) h197
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_24_79 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 79)) = 2 ^ 24 * 79) : False := by
  have h69215042142209 : 69215042142209 ∣ n := seed h unique level prime_69215042142209 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 79) 69215042142209 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h5 : 5 ∣ n := chain_step h unique prime_69215042142209 (by decide) (by decide) h69215042142209
    (by norm_num) (by decide) (by decide)
  exact collision h unique prime_69215042142209 (by decide) (by decide) h69215042142209
    (by norm_num) (by decide) (by decide) h5 (by decide)
    (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem row_24_89 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 89)) = 2 ^ 24 * 89) : False := by
  have h459135527157761 : 459135527157761 ∣ n := seed h unique level prime_459135527157761 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 89) 459135527157761 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_459135527157761 (by decide) (by decide) h459135527157761
    (r := 7) (by norm_num) (by decide) (by decide) (by decide)

theorem row_24_103 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 103)) = 2 ^ 24 * 103) : False := by
  have h1313517466550273 : 1313517466550273 ∣ n := seed h unique level prime_1313517466550273 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 103) 1313517466550273 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h89 : 89 ∣ n := chain_step h unique prime_1313517466550273 (by decide) (by decide) h1313517466550273
    (by norm_num) (by decide) (by decide)
  exact square h unique (by norm_num) (by decide) (by decide) h89
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_24_107 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 107)) = 2 ^ 24 * 107) : False := by
  have h35903242241 : 35903242241 ∣ n := seed h unique level prime_35903242241 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 107) 35903242241 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_35903242241 (by decide) (by decide) h35903242241
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_24_125 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 125)) = 2 ^ 24 * 125) : False := by
  have h4194304001 : 4194304001 ∣ n := seed h unique level prime_4194304001 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 125) 4194304001 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_4194304001 (by decide) (by decide) h4194304001
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_24_127 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 127)) = 2 ^ 24 * 127) : False := by
  have h276991836161 : 276991836161 ∣ n := seed h unique level prime_276991836161 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 127) 276991836161 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h46165306027 : 46165306027 ∣ n := chain_step h unique prime_276991836161 (by decide) (by decide) h276991836161
    prime_46165306027 (by decide) (by decide)
  have h1297799 : 1297799 ∣ n := chain_step h unique prime_46165306027 (by decide) (by decide) h46165306027
    prime_1297799 (by decide) (by decide)
  exact square h unique prime_1297799 (by decide) (by decide) h1297799
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_24_131 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 131)) = 2 ^ 24 * 131) : False := by
  have h23406732902401 : 23406732902401 ∣ n := seed h unique level prime_23406732902401 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 131) 23406732902401 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h11703366451201 : 11703366451201 ∣ n := chain_step h unique prime_23406732902401 (by decide) (by decide) h23406732902401
    prime_11703366451201 (by decide) (by decide)
  have h5851683225601 : 5851683225601 ∣ n := chain_step h unique prime_11703366451201 (by decide) (by decide) h11703366451201
    prime_5851683225601 (by decide) (by decide)
  have h67 : 67 ∣ n := chain_step h unique prime_5851683225601 (by decide) (by decide) h5851683225601
    (by norm_num) (by decide) (by decide)
  have h17 : 17 ∣ n := chain_step h unique (by norm_num) (by decide) (by decide) h67
    (by norm_num) (by decide) (by decide)
  exact square h unique (by norm_num) (by decide) (by decide) h17
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_24_133 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 133)) = 2 ^ 24 * 133) : False := by
  have h11674526416897 : 11674526416897 ∣ n := seed h unique level prime_11674526416897 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 133) 11674526416897 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h653 : 653 ∣ n := chain_step h unique prime_11674526416897 (by decide) (by decide) h11674526416897
    (by norm_num) (by decide) (by decide)
  have h8939147333 : 8939147333 ∣ n := chain_step h unique prime_11674526416897 (by decide) (by decide) h11674526416897
    prime_8939147333 (by decide) (by decide)
  exact collision h unique (by norm_num) (by decide) (by decide) h653
    prime_8939147333 (by decide) (by decide) h8939147333 (by decide)
    (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem row_24_139 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 139)) = 2 ^ 24 * 139) : False := by
  have h401109680129 : 401109680129 ∣ n := seed h unique level prime_401109680129 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 139) 401109680129 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_401109680129 (by decide) (by decide) h401109680129
    (r := 41) (by norm_num) (by decide) (by decide) (by decide)

theorem row_24_149 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 149)) = 2 ^ 24 * 149) : False := by
  have h5524569456641 : 5524569456641 ∣ n := seed h unique level prime_5524569456641 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 149) 5524569456641 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_5524569456641 (by decide) (by decide) h5524569456641
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_24_167 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 167)) = 2 ^ 24 * 167) : False := by
  have h459494391809 : 459494391809 ∣ n := seed h unique level prime_459494391809 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 167) 459494391809 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h5 : 5 ∣ n := chain_step h unique prime_459494391809 (by decide) (by decide) h459494391809
    (by norm_num) (by decide) (by decide)
  exact collision h unique prime_459494391809 (by decide) (by decide) h459494391809
    (by norm_num) (by decide) (by decide) h5 (by decide)
    (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem row_24_179 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 179)) = 2 ^ 24 * 179) : False := by
  have h1483542102017 : 1483542102017 ∣ n := seed h unique level prime_1483542102017 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 179) 1483542102017 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h1108775861 : 1108775861 ∣ n := chain_step h unique prime_1483542102017 (by decide) (by decide) h1483542102017
    prime_1108775861 (by decide) (by decide)
  exact square h unique prime_1108775861 (by decide) (by decide) h1108775861
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_24_199 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 199)) = 2 ^ 24 * 199) : False := by
  have h105301525135361 : 105301525135361 ∣ n := seed h unique level prime_105301525135361 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 199) 105301525135361 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h73883 : 73883 ∣ n := chain_step h unique prime_105301525135361 (by decide) (by decide) h105301525135361
    (by norm_num) (by decide) (by decide)
  exact collision h unique prime_105301525135361 (by decide) (by decide) h105301525135361
    (by norm_num) (by decide) (by decide) h73883 (by decide)
    (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem row_24_229 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 24 * 229)) = 2 ^ 24 * 229) : False := by
  have h315042562049 : 315042562049 ∣ n := seed h unique level prime_315042562049 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 24 * 229) 315042562049 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_315042562049 (by decide) (by decide) h315042562049
    (r := 5) (by norm_num) (by decide) (by decide) (by decide)

theorem row_25_3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 25 * 3)) = 2 ^ 25 * 3) : False := by
  have h2013265921 : 2013265921 ∣ n := seed h unique level prime_2013265921 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 25 * 3) 2013265921 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h32472031 : 32472031 ∣ n := chain_step h unique prime_2013265921 (by decide) (by decide) h2013265921
    prime_32472031 (by decide) (by decide)
  have h179 : 179 ∣ n := chain_step h unique prime_32472031 (by decide) (by decide) h32472031
    (by norm_num) (by decide) (by decide)
  exact square h unique (by norm_num) (by decide) (by decide) h179
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_25_11 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 25 * 11)) = 2 ^ 25 * 11) : False := by
  have h22548242759681 : 22548242759681 ∣ n := seed h unique level prime_22548242759681 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 25 * 11) 22548242759681 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h1907 : 1907 ∣ n := chain_step h unique prime_22548242759681 (by decide) (by decide) h22548242759681
    (by norm_num) (by decide) (by decide)
  exact square h unique (by norm_num) (by decide) (by decide) h1907
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_25_13 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 25 * 13)) = 2 ^ 25 * 13) : False := by
  have h134351945729 : 134351945729 ∣ n := seed h unique level prime_134351945729 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 25 * 13) 134351945729 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_134351945729 (by decide) (by decide) h134351945729
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_25_37 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 25 * 37)) = 2 ^ 25 * 37) : False := by
  have h5102622474241 : 5102622474241 ∣ n := seed h unique level prime_5102622474241 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 25 * 37) 5102622474241 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h241 : 241 ∣ n := chain_step h unique prime_5102622474241 (by decide) (by decide) h5102622474241
    (by norm_num) (by decide) (by decide)
  exact square h unique (by norm_num) (by decide) (by decide) h241
    (r := 11) (by norm_num) (by decide) (by decide) (by decide)

theorem row_25_61 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 25 * 61)) = 2 ^ 25 * 61) : False := by
  have h286554849281 : 286554849281 ∣ n := seed h unique level prime_286554849281 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 25 * 61) 286554849281 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_286554849281 (by decide) (by decide) h286554849281
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_25_73 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 25 * 73)) = 2 ^ 25 * 73) : False := by
  have h29393682433 : 29393682433 ∣ n := seed h unique level prime_29393682433 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 25 * 73) 29393682433 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h4281049 : 4281049 ∣ n := chain_step h unique prime_29393682433 (by decide) (by decide) h29393682433
    prime_4281049 (by decide) (by decide)
  exact square h unique prime_4281049 (by decide) (by decide) h4281049
    (r := 5) (by norm_num) (by decide) (by decide) (by decide)

theorem row_25_95 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 25 * 95)) = 2 ^ 25 * 95) : False := by
  have h31876710401 : 31876710401 ∣ n := seed h unique level prime_31876710401 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 25 * 95) 31876710401 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h93323 : 93323 ∣ n := chain_step h unique prime_31876710401 (by decide) (by decide) h31876710401
    (by norm_num) (by decide) (by decide)
  exact collision h unique prime_31876710401 (by decide) (by decide) h31876710401
    (by norm_num) (by decide) (by decide) h93323 (by decide)
    (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem row_25_101 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 25 * 101)) = 2 ^ 25 * 101) : False := by
  have h13555990529 : 13555990529 ∣ n := seed h unique level prime_13555990529 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 25 * 101) 13555990529 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_13555990529 (by decide) (by decide) h13555990529
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_25_107 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 25 * 107)) = 2 ^ 25 * 107) : False := by
  have h107709726721 : 107709726721 ∣ n := seed h unique level prime_107709726721 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 25 * 107) 107709726721 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h4142681797 : 4142681797 ∣ n := chain_step h unique prime_107709726721 (by decide) (by decide) h107709726721
    prime_4142681797 (by decide) (by decide)
  have h2071340899 : 2071340899 ∣ n := chain_step h unique prime_4142681797 (by decide) (by decide) h4142681797
    prime_2071340899 (by decide) (by decide)
  exact square h unique prime_2071340899 (by decide) (by decide) h2071340899
    (r := 5) (by norm_num) (by decide) (by decide) (by decide)

theorem row_25_109 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 25 * 109)) = 2 ^ 25 * 109) : False := by
  have h51204063233 : 51204063233 ∣ n := seed h unique level prime_51204063233 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 25 * 109) 51204063233 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h8534010539 : 8534010539 ∣ n := chain_step h unique prime_51204063233 (by decide) (by decide) h51204063233
    prime_8534010539 (by decide) (by decide)
  exact collision h unique prime_51204063233 (by decide) (by decide) h51204063233
    prime_8534010539 (by decide) (by decide) h8534010539 (by decide)
    (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem row_25_115 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 25 * 115)) = 2 ^ 25 * 115) : False := by
  have h7717519361 : 7717519361 ∣ n := seed h unique level prime_7717519361 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 25 * 115) 7717519361 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h183750461 : 183750461 ∣ n := chain_step h unique prime_7717519361 (by decide) (by decide) h7717519361
    prime_183750461 (by decide) (by decide)
  exact square h unique prime_183750461 (by decide) (by decide) h183750461
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_25_119 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 25 * 119)) = 2 ^ 25 * 119) : False := by
  have h183676960769 : 183676960769 ∣ n := seed h unique level prime_183676960769 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 25 * 119) 183676960769 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h5 : 5 ∣ n := chain_step h unique prime_183676960769 (by decide) (by decide) h183676960769
    (by norm_num) (by decide) (by decide)
  exact collision h unique prime_183676960769 (by decide) (by decide) h183676960769
    (by norm_num) (by decide) (by decide) h5 (by decide)
    (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem row_26_17 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 26 * 17)) = 2 ^ 26 * 17) : False := by
  have h2281701377 : 2281701377 ∣ n := seed h unique level prime_2281701377 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 26 * 17) 2281701377 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h11 : 11 ∣ n := chain_step h unique prime_2281701377 (by decide) (by decide) h2281701377
    (by norm_num) (by decide) (by decide)
  exact collision h unique prime_2281701377 (by decide) (by decide) h2281701377
    (by norm_num) (by decide) (by decide) h11 (by decide)
    (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem row_26_21 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 26 * 21)) = 2 ^ 26 * 21) : False := by
  have h14092861441 : 14092861441 ∣ n := seed h unique level prime_14092861441 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 26 * 21) 14092861441 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h640584611 : 640584611 ∣ n := chain_step h unique prime_14092861441 (by decide) (by decide) h14092861441
    prime_640584611 (by decide) (by decide)
  exact square h unique prime_640584611 (by decide) (by decide) h640584611
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_26_25 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 26 * 25)) = 2 ^ 26 * 25) : False := by
  have h352321536001 : 352321536001 ∣ n := seed h unique level prime_352321536001 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 26 * 25) 352321536001 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h587 : 587 ∣ n := chain_step h unique prime_352321536001 (by decide) (by decide) h352321536001
    (by norm_num) (by decide) (by decide)
  exact square h unique (by norm_num) (by decide) (by decide) h587
    (r := 7) (by norm_num) (by decide) (by decide) (by decide)

theorem row_26_33 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 26 * 33)) = 2 ^ 26 * 33) : False := by
  have h8858370049 : 8858370049 ∣ n := seed h unique level prime_8858370049 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 26 * 33) 8858370049 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_8858370049 (by decide) (by decide) h8858370049
    (r := 5) (by norm_num) (by decide) (by decide) (by decide)

theorem row_26_37 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 26 * 37)) = 2 ^ 26 * 37) : False := by
  have h203608293377 : 203608293377 ∣ n := seed h unique level prime_203608293377 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 26 * 37) 203608293377 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h17 : 17 ∣ n := chain_step h unique prime_203608293377 (by decide) (by decide) h203608293377
    (by norm_num) (by decide) (by decide)
  exact square h unique (by norm_num) (by decide) (by decide) h17
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_26_41 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 26 * 41)) = 2 ^ 26 * 41) : False := by
  have h368696098817 : 368696098817 ∣ n := seed h unique level prime_368696098817 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 26 * 41) 368696098817 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_368696098817 (by decide) (by decide) h368696098817
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_26_43 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 26 * 43)) = 2 ^ 26 * 43) : False := by
  have h6146500853761 : 6146500853761 ∣ n := seed h unique level prime_6146500853761 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 26 * 43) 6146500853761 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h2238346997 : 2238346997 ∣ n := chain_step h unique prime_6146500853761 (by decide) (by decide) h6146500853761
    prime_2238346997 (by decide) (by decide)
  exact square h unique prime_2238346997 (by decide) (by decide) h2238346997
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_26_47 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 26 * 47)) = 2 ^ 26 * 47) : False := by
  have h3917412827137 : 3917412827137 ∣ n := seed h unique level prime_3917412827137 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 26 * 47) 3917412827137 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h1958706413569 : 1958706413569 ∣ n := chain_step h unique prime_3917412827137 (by decide) (by decide) h3917412827137
    prime_1958706413569 (by decide) (by decide)
  have h5 : 5 ∣ n := chain_step h unique prime_1958706413569 (by decide) (by decide) h1958706413569
    (by norm_num) (by decide) (by decide)
  have h195870641357 : 195870641357 ∣ n := chain_step h unique prime_1958706413569 (by decide) (by decide) h1958706413569
    prime_195870641357 (by decide) (by decide)
  exact collision h unique (by norm_num) (by decide) (by decide) h5
    prime_195870641357 (by decide) (by decide) h195870641357 (by decide)
    (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem row_26_53 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 26 * 53)) = 2 ^ 26 * 53) : False := by
  have h9475234725889 : 9475234725889 ∣ n := seed h unique level prime_9475234725889 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 26 * 53) 9475234725889 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h5 : 5 ∣ n := chain_step h unique prime_9475234725889 (by decide) (by decide) h9475234725889
    (by norm_num) (by decide) (by decide)
  have h235607 : 235607 ∣ n := chain_step h unique prime_9475234725889 (by decide) (by decide) h9475234725889
    prime_235607 (by decide) (by decide)
  exact collision h unique (by norm_num) (by decide) (by decide) h5
    prime_235607 (by decide) (by decide) h235607 (by decide)
    (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem row_26_69 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 26 * 69)) = 2 ^ 26 * 69) : False := by
  have h240786604033 : 240786604033 ∣ n := seed h unique level prime_240786604033 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 26 * 69) 240786604033 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_240786604033 (by decide) (by decide) h240786604033
    (r := 29) (by norm_num) (by decide) (by decide) (by decide)

theorem row_26_71 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 26 * 71)) = 2 ^ 26 * 71) : False := by
  have h9529458689 : 9529458689 ∣ n := seed h unique level prime_9529458689 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 26 * 71) 9529458689 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h5 : 5 ∣ n := chain_step h unique prime_9529458689 (by decide) (by decide) h9529458689
    (by norm_num) (by decide) (by decide)
  exact collision h unique prime_9529458689 (by decide) (by decide) h9529458689
    (by norm_num) (by decide) (by decide) h5 (by decide)
    (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem row_26_81 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 26 * 81)) = 2 ^ 26 * 81) : False := by
  have h10871635969 : 10871635969 ∣ n := seed h unique level prime_10871635969 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 26 * 81) 10871635969 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h14669 : 14669 ∣ n := chain_step h unique prime_10871635969 (by decide) (by decide) h10871635969
    (by norm_num) (by decide) (by decide)
  exact square h unique (by norm_num) (by decide) (by decide) h14669
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_26_107 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 26 * 107)) = 2 ^ 26 * 107) : False := by
  have h2541949550593 : 2541949550593 ∣ n := seed h unique level prime_2541949550593 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 26 * 107) 2541949550593 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h54766871 : 54766871 ∣ n := chain_step h unique prime_2541949550593 (by decide) (by decide) h2541949550593
    prime_54766871 (by decide) (by decide)
  exact square h unique prime_54766871 (by decide) (by decide) h54766871
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_26_113 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 26 * 113)) = 2 ^ 26 * 113) : False := by
  have h333665271809 : 333665271809 ∣ n := seed h unique level prime_333665271809 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 26 * 113) 333665271809 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_333665271809 (by decide) (by decide) h333665271809
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_27_3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 27 * 3)) = 2 ^ 27 * 3) : False := by
  have h3221225473 : 3221225473 ∣ n := seed h unique level prime_3221225473 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 27 * 3) 3221225473 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h79 : 79 ∣ n := chain_step h unique prime_3221225473 (by decide) (by decide) h3221225473
    (by norm_num) (by decide) (by decide)
  have h5 : 5 ∣ n := chain_step h unique (by norm_num) (by decide) (by decide) h79
    (by norm_num) (by decide) (by decide)
  have h20387503 : 20387503 ∣ n := chain_step h unique prime_3221225473 (by decide) (by decide) h3221225473
    prime_20387503 (by decide) (by decide)
  have h29633 : 29633 ∣ n := chain_step h unique prime_20387503 (by decide) (by decide) h20387503
    (by norm_num) (by decide) (by decide)
  exact collision h unique (by norm_num) (by decide) (by decide) h5
    (by norm_num) (by decide) (by decide) h29633 (by decide)
    (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem row_27_5 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 27 * 5)) = 2 ^ 27 * 5) : False := by
  have h1802544087041 : 1802544087041 ∣ n := seed h unique level prime_1802544087041 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 27 * 5) 1802544087041 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_1802544087041 (by decide) (by decide) h1802544087041
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_27_13 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 27 * 13)) = 2 ^ 27 * 13) : False := by
  have h3489660929 : 3489660929 ∣ n := seed h unique level prime_3489660929 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 27 * 13) 3489660929 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_3489660929 (by decide) (by decide) h3489660929
    (r := 7) (by norm_num) (by decide) (by decide) (by decide)

theorem row_27_23 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 27 * 23)) = 2 ^ 27 * 23) : False := by
  have h12348030977 : 12348030977 ∣ n := seed h unique level prime_12348030977 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 27 * 23) 12348030977 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_12348030977 (by decide) (by decide) h12348030977
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_27_121 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 27 * 121)) = 2 ^ 27 * 121) : False := by
  have h67332470734849 : 67332470734849 ∣ n := seed h unique level prime_67332470734849 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 27 * 121) 67332470734849 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_67332470734849 (by decide) (by decide) h67332470734849
    (r := 5) (by norm_num) (by decide) (by decide) (by decide)

theorem row_28_7 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 28 * 7)) = 2 ^ 28 * 7) : False := by
  have h108984795137 : 108984795137 ∣ n := seed h unique level prime_108984795137 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 28 * 7) 108984795137 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_108984795137 (by decide) (by decide) h108984795137
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_28_9 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 28 * 9)) = 2 ^ 28 * 9) : False := by
  have h246423748609 : 246423748609 ∣ n := seed h unique level prime_246423748609 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 28 * 9) 246423748609 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_246423748609 (by decide) (by decide) h246423748609
    (r := 13) (by norm_num) (by decide) (by decide) (by decide)

theorem row_28_11 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 28 * 11)) = 2 ^ 28 * 11) : False := by
  have h194884141057 : 194884141057 ∣ n := seed h unique level prime_194884141057 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 28 * 11) 194884141057 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h83212699 : 83212699 ∣ n := chain_step h unique prime_194884141057 (by decide) (by decide) h194884141057
    prime_83212699 (by decide) (by decide)
  exact square h unique prime_83212699 (by decide) (by decide) h83212699
    (r := 5) (by norm_num) (by decide) (by decide) (by decide)

theorem row_28_15 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 28 * 15)) = 2 ^ 28 * 15) : False := by
  have h24159191041 : 24159191041 ∣ n := seed h unique level prime_24159191041 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 28 * 15) 24159191041 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h41 : 41 ∣ n := chain_step h unique prime_24159191041 (by decide) (by decide) h24159191041
    (by norm_num) (by decide) (by decide)
  exact collision h unique prime_24159191041 (by decide) (by decide) h24159191041
    (by norm_num) (by decide) (by decide) h41 (by decide)
    (r := 7) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem row_28_19 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 28 * 19)) = 2 ^ 28 * 19) : False := by
  have h734439407617 : 734439407617 ∣ n := seed h unique level prime_734439407617 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 28 * 19) 734439407617 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h307 : 307 ∣ n := chain_step h unique prime_734439407617 (by decide) (by decide) h734439407617
    (by norm_num) (by decide) (by decide)
  exact collision h unique prime_734439407617 (by decide) (by decide) h734439407617
    (by norm_num) (by decide) (by decide) h307 (by decide)
    (r := 7) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem row_28_29 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 28 * 29)) = 2 ^ 28 * 29) : False := by
  have h140123308033 : 140123308033 ∣ n := seed h unique level prime_140123308033 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 28 * 29) 140123308033 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h172999 : 172999 ∣ n := chain_step h unique prime_140123308033 (by decide) (by decide) h140123308033
    prime_172999 (by decide) (by decide)
  exact square h unique prime_172999 (by decide) (by decide) h172999
    (r := 5) (by norm_num) (by decide) (by decide) (by decide)

theorem row_28_37 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 28 * 37)) = 2 ^ 28 * 37) : False := by
  have h1350767214593 : 1350767214593 ∣ n := seed h unique level prime_1350767214593 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 28 * 37) 1350767214593 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_1350767214593 (by decide) (by decide) h1350767214593
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_28_39 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 28 * 39)) = 2 ^ 28 * 39) : False := by
  have h83751862273 : 83751862273 ∣ n := seed h unique level prime_83751862273 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 28 * 39) 83751862273 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h71 : 71 ∣ n := chain_step h unique prime_83751862273 (by decide) (by decide) h83751862273
    (by norm_num) (by decide) (by decide)
  exact square h unique (by norm_num) (by decide) (by decide) h71
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_28_41 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 28 * 41)) = 2 ^ 28 * 41) : False := by
  have h1540819517441 : 1540819517441 ∣ n := seed h unique level prime_1540819517441 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 28 * 41) 1540819517441 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h29 : 29 ∣ n := chain_step h unique prime_1540819517441 (by decide) (by decide) h1540819517441
    (by norm_num) (by decide) (by decide)
  exact collision h unique prime_1540819517441 (by decide) (by decide) h1540819517441
    (by norm_num) (by decide) (by decide) h29 (by decide)
    (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem row_28_59 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 28 * 59)) = 2 ^ 28 * 59) : False := by
  have h1805496877057 : 1805496877057 ∣ n := seed h unique level prime_1805496877057 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 28 * 59) 1805496877057 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_1805496877057 (by decide) (by decide) h1805496877057
    (r := 7) (by norm_num) (by decide) (by decide) (by decide)

theorem row_28_65 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 28 * 65)) = 2 ^ 28 * 65) : False := by
  have h418759311361 : 418759311361 ∣ n := seed h unique level prime_418759311361 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 28 * 65) 418759311361 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h577 : 577 ∣ n := chain_step h unique prime_418759311361 (by decide) (by decide) h418759311361
    (by norm_num) (by decide) (by decide)
  exact square h unique (by norm_num) (by decide) (by decide) h577
    (r := 17) (by norm_num) (by decide) (by decide) (by decide)

theorem row_28_71 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 28 * 71)) = 2 ^ 28 * 71) : False := by
  have h800474529793 : 800474529793 ∣ n := seed h unique level prime_800474529793 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 28 * 71) 800474529793 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h101 : 101 ∣ n := chain_step h unique prime_800474529793 (by decide) (by decide) h800474529793
    (by norm_num) (by decide) (by decide)
  have h59023 : 59023 ∣ n := chain_step h unique prime_800474529793 (by decide) (by decide) h800474529793
    (by norm_num) (by decide) (by decide)
  exact collision h unique (by norm_num) (by decide) (by decide) h101
    (by norm_num) (by decide) (by decide) h59023 (by decide)
    (r := 17) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem row_28_73 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 28 * 73)) = 2 ^ 28 * 73) : False := by
  have h78383153153 : 78383153153 ∣ n := seed h unique level prime_78383153153 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 28 * 73) 78383153153 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h89 : 89 ∣ n := chain_step h unique prime_78383153153 (by decide) (by decide) h78383153153
    (by norm_num) (by decide) (by decide)
  exact square h unique (by norm_num) (by decide) (by decide) h89
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem row_28_103 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 28 * 103)) = 2 ^ 28 * 103) : False := by
  have h110595407873 : 110595407873 ∣ n := seed h unique level prime_110595407873 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 28 * 103) 110595407873 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h2633223997 : 2633223997 ∣ n := chain_step h unique prime_110595407873 (by decide) (by decide) h110595407873
    prime_2633223997 (by decide) (by decide)
  have h499 : 499 ∣ n := chain_step h unique prime_2633223997 (by decide) (by decide) h2633223997
    (by norm_num) (by decide) (by decide)
  exact square h unique (by norm_num) (by decide) (by decide) h499
    (r := 5) (by norm_num) (by decide) (by decide) (by decide)

theorem row_28_109 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 28 * 109)) = 2 ^ 28 * 109) : False := by
  have h351113576449 : 351113576449 ∣ n := seed h unique level prime_351113576449 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 28 * 109) 351113576449 17 (by norm_num) (by norm_num) (by decide +kernel))
  exact square h unique prime_351113576449 (by decide) (by decide) h351113576449
    (r := 5) (by norm_num) (by decide) (by decide) (by decide)

theorem row_28_125 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * (2 ^ 28 * 125)) = 2 ^ 28 * 125) : False := by
  have h6643777536001 : 6643777536001 ∣ n := seed h unique level prime_6643777536001 (by decide)
    (dvd_pow_add_one_of_powMod 53 (2 ^ 28 * 125) 6643777536001 17 (by norm_num) (by norm_num) (by decide +kernel))
  have h197 : 197 ∣ n := chain_step h unique prime_6643777536001 (by decide) (by decide) h6643777536001
    (by norm_num) (by decide) (by decide)
  exact square h unique (by norm_num) (by decide) (by decide) h197
    (r := 3) (by norm_num) (by decide) (by decide) (by decide)

theorem all_rows {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ row ∈ ([(18, [5, 7, 11, 13, 17, 23, 47, 71, 83, 93, 97]),
           (24, [3, 11, 13, 17, 23, 29, 31, 35, 43, 47, 59, 67, 71, 73, 79, 89, 103, 107, 125, 127, 131, 133, 139, 149, 167, 179, 199, 229]),
           (25, [3, 11, 13, 37, 61, 73, 95, 101, 107, 109, 115, 119]),
           (26, [17, 21, 25, 33, 37, 41, 43, 47, 53, 69, 71, 81, 107, 113]),
           (27, [3, 5, 13, 23, 121]),
           (28, [7, 9, 11, 15, 19, 29, 37, 39, 41, 59, 65, 71, 73, 103, 109, 125])] : List (ℕ × List ℕ)),
      ∀ d ∈ row.2, n.factorization 53 % (2 * (2 ^ row.1 * d)) ≠ 2 ^ row.1 * d := by
  intro row hrow d hd level
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row_18_5 h unique level
    · exact row_18_7 h unique level
    · exact row_18_11 h unique level
    · exact row_18_13 h unique level
    · exact row_18_17 h unique level
    · exact row_18_23 h unique level
    · exact row_18_47 h unique level
    · exact row_18_71 h unique level
    · exact row_18_83 h unique level
    · exact row_18_93 h unique level
    · exact row_18_97 h unique level
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row_24_3 h unique level
    · exact row_24_11 h unique level
    · exact row_24_13 h unique level
    · exact row_24_17 h unique level
    · exact row_24_23 h unique level
    · exact row_24_29 h unique level
    · exact row_24_31 h unique level
    · exact row_24_35 h unique level
    · exact row_24_43 h unique level
    · exact row_24_47 h unique level
    · exact row_24_59 h unique level
    · exact row_24_67 h unique level
    · exact row_24_71 h unique level
    · exact row_24_73 h unique level
    · exact row_24_79 h unique level
    · exact row_24_89 h unique level
    · exact row_24_103 h unique level
    · exact row_24_107 h unique level
    · exact row_24_125 h unique level
    · exact row_24_127 h unique level
    · exact row_24_131 h unique level
    · exact row_24_133 h unique level
    · exact row_24_139 h unique level
    · exact row_24_149 h unique level
    · exact row_24_167 h unique level
    · exact row_24_179 h unique level
    · exact row_24_199 h unique level
    · exact row_24_229 h unique level
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row_25_3 h unique level
    · exact row_25_11 h unique level
    · exact row_25_13 h unique level
    · exact row_25_37 h unique level
    · exact row_25_61 h unique level
    · exact row_25_73 h unique level
    · exact row_25_95 h unique level
    · exact row_25_101 h unique level
    · exact row_25_107 h unique level
    · exact row_25_109 h unique level
    · exact row_25_115 h unique level
    · exact row_25_119 h unique level
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row_26_17 h unique level
    · exact row_26_21 h unique level
    · exact row_26_25 h unique level
    · exact row_26_33 h unique level
    · exact row_26_37 h unique level
    · exact row_26_41 h unique level
    · exact row_26_43 h unique level
    · exact row_26_47 h unique level
    · exact row_26_53 h unique level
    · exact row_26_69 h unique level
    · exact row_26_71 h unique level
    · exact row_26_81 h unique level
    · exact row_26_107 h unique level
    · exact row_26_113 h unique level
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact row_27_3 h unique level
    · exact row_27_5 h unique level
    · exact row_27_13 h unique level
    · exact row_27_23 h unique level
    · exact row_27_121 h unique level
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row_28_7 h unique level
    · exact row_28_9 h unique level
    · exact row_28_11 h unique level
    · exact row_28_15 h unique level
    · exact row_28_19 h unique level
    · exact row_28_29 h unique level
    · exact row_28_37 h unique level
    · exact row_28_39 h unique level
    · exact row_28_41 h unique level
    · exact row_28_59 h unique level
    · exact row_28_65 h unique level
    · exact row_28_71 h unique level
    · exact row_28_73 h unique level
    · exact row_28_103 h unique level
    · exact row_28_109 h unique level
    · exact row_28_125 h unique level

end OMA.Repeated53Rows

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R3_H2_R1.H1 := by
  intro n h unique
  exact OMA.Repeated53Rows.all_rows h unique
