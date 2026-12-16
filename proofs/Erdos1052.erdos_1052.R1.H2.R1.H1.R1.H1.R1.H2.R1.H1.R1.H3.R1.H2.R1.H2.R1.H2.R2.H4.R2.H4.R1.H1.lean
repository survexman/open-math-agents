import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R2_H4_R1
-- Chain lemmas adapted from proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R2.H3.lean
-- (by @perturbedmuffin). For each class k, 2^(8k)+1 divides 2^a+1 and hence 2n; its prime factors
-- (257 and a primitive factor q = 16km+1) are forced into n exactly once, every odd prime p != 3 of a
-- forced q+1 is forced, and two forced shifts sharing such p (or p^2 dividing one shift) give p^2 | n.

namespace OMAH1C50
theorem q2 {q : ℕ} (hq : q.Prime) :
    ∀ l : List ℕ, (∀ r ∈ l, r.Prime) → q ∣ l.prod → q ∈ l
  | [], _, h => by
    have h1 : q ∣ 1 := by simpa using h
    exact absurd (Nat.le_of_dvd one_pos h1) (by have := hq.two_le; omega)
  | r :: l, hl, h => by
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · exact List.mem_cons.mpr
        (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hl r (List.mem_cons_self ..))).mp h1))
    · exact List.mem_cons.mpr
        (Or.inr (q2 hq l (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h1))

theorem q3 (p : ℕ) (a : ZMod p) (l : List ℕ) (hl : ∀ r ∈ l, r.Prime)
    (hprod : p - 1 = l.prod) (h1 : a ^ (p - 1) = 1)
    (h2 : ∀ r ∈ l, a ^ ((p - 1) / r) ≠ 1) : p.Prime :=
  lucas_primality p a h1 (fun q hq hqd =>
    h2 q (q2 hq l hl (hprod ▸ hqd)))

theorem q4 {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hqn : q ∣ n) : n.factorization q = 1 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h1 : 1 ≤ n.factorization q := (hq.dvd_iff_one_le_factorization hn0).mp hqn
  by_contra hne
  have h2 : 2 ≤ n.factorization q := by omega
  have hsq : q ^ 2 ∣ n := (hq.pow_dvd_iff_le_factorization hn0).mpr h2
  exact hq3 ((hS q).mp ⟨hq, hq2, hsq⟩)

theorem q5 {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors) :
    1 + q ^ n.factorization q ∣ 2 * n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq

theorem q6 {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors)
    (hr : r ∈ n.primeFactors) (hqr : q ≠ r) :
    (1 + q ^ n.factorization q) * (1 + r ^ n.factorization r) ∣ 2 * n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  have hsub : ({q, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hq
    · exact hr
  have h := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hsub
  rwa [Finset.prod_pair hqr] at h

theorem q7 {n p : ℕ} (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (h : p ^ 2 ∣ 2 * n) : False := by
  have hcop : Nat.Coprime (p ^ 2) 2 :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
  have h' : p ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left h
  exact hp3 ((hS p).mp ⟨hp, hp2, h'⟩)

theorem q8 {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hqn : q ∣ n) (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ∣ 1 + q) : r ∣ n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have e := q4 hn hS hq hq2 hq3 hqn
  have hd := q5 hn (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩)
  rw [e, pow_one] at hd
  exact Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_primes hr Nat.prime_two).mpr hr2)
    (hrq.trans hd)

theorem q9 {n q r p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hqn : q ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hrn : r ∣ n) (hqr : q ≠ r)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpq : p ∣ 1 + q) (hpr : p ∣ 1 + r) : False := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have eq := q4 hn hS hq hq2 hq3 hqn
  have er := q4 hn hS hr hr2 hr3 hrn
  have hd := q6 hn (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩)
    (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩) hqr
  rw [eq, er, pow_one, pow_one] at hd
  apply q7 hS hp hp2 hp3
  have hpp : p ^ 2 ∣ (1 + q) * (1 + r) := by
    rw [pow_two]
    exact Nat.mul_dvd_mul hpq hpr
  exact hpp.trans hd

theorem qsq {n f p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hf : f.Prime) (hf2 : f ≠ 2) (hf3 : f ≠ 3) (hfn : f ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (h : p ^ 2 ∣ 1 + f) : False := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have e := q4 hn hS hf hf2 hf3 hfn
  have hd := q5 hn (Nat.mem_primeFactors.mpr ⟨hf, hfn, hn0⟩)
  rw [e, pow_one] at hd
  exact q7 hS hp hp2 hp3 (h.trans hd)

theorem q10 {n k q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % (16 * k) = 8 * k) (hk : 0 < k) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqs : q ∣ 2 ^ (8 * k) + 1) : q ∣ n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hfa : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨d, hd⟩ : ∃ d, padicValNat 2 n = 8 * k * (2 * d + 1) := by
    refine ⟨padicValNat 2 n / (16 * k), ?_⟩
    have h := Nat.div_add_mod (padicValNat 2 n) (16 * k)
    rw [ha] at h
    calc padicValNat 2 n = 16 * k * (padicValNat 2 n / (16 * k)) + 8 * k := h.symm
      _ = 8 * k * (2 * (padicValNat 2 n / (16 * k)) + 1) := by ring
  have hodd : Odd (2 * d + 1) := ⟨d, rfl⟩
  have hdvd : 2 ^ (8 * k) + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    have h := hodd.nat_add_dvd_pow_add_pow (2 ^ (8 * k)) 1
    rw [one_pow, ← pow_mul, ← hd] at h
    exact h
  have hapos : 0 < padicValNat 2 n := by
    rw [hd]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) hk) (by omega)
  have h2 : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hn0⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by rw [hfa]; omega)
  have hs := q5 hn h2
  rw [hfa, add_comm] at hs
  exact Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_primes hq Nat.prime_two).mpr hq2)
    (hqs.trans (hdvd.trans hs))

theorem L3094873 : Nat.Prime 3094873 :=
  q3 3094873 7 [2, 2, 2, 3, 11, 19, 617]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L3302177 : Nat.Prime 3302177 :=
  q3 3302177 3 [2, 2, 2, 2, 2, 37, 2789]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L3610693 : Nat.Prime 3610693 :=
  q3 3610693 2 [2, 2, 3, 3, 100297]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L3647393 : Nat.Prime 3647393 :=
  q3 3647393 5 [2, 2, 2, 2, 2, 7, 19, 857]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L5095009 : Nat.Prime 5095009 :=
  q3 5095009 11 [2, 2, 2, 2, 2, 3, 3, 3, 5897]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L5533529 : Nat.Prime 5533529 :=
  q3 5533529 3 [2, 2, 2, 7, 11, 13, 691]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L6002849 : Nat.Prime 6002849 :=
  q3 6002849 3 [2, 2, 2, 2, 2, 109, 1721]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L6106931 : Nat.Prime 6106931 :=
  q3 6106931 2 [2, 5, 233, 2621]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L6270769 : Nat.Prime 6270769 :=
  q3 6270769 13 [2, 2, 2, 2, 3, 3, 7, 6221]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L6925153 : Nat.Prime 6925153 :=
  q3 6925153 5 [2, 2, 2, 2, 2, 3, 13, 31, 179]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L11802977 : Nat.Prime 11802977 :=
  q3 11802977 3 [2, 2, 2, 2, 2, 103, 3581]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L12213863 : Nat.Prime 12213863 :=
  q3 12213863 5 [2, 6106931]
    (by intro r hr; fin_cases hr <;> first | exact L6106931 | norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L12541537 : Nat.Prime 12541537 :=
  q3 12541537 5 [2, 2, 2, 2, 2, 3, 3, 7, 6221]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L13329889 : Nat.Prime 13329889 :=
  q3 13329889 7 [2, 2, 2, 2, 2, 3, 11, 13, 971]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L19419649 : Nat.Prime 19419649 :=
  q3 19419649 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 47, 269]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L26321153 : Nat.Prime 26321153 :=
  q3 26321153 3 [2, 2, 2, 2, 2, 2, 2, 2, 11, 13, 719]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L49284901 : Nat.Prime 49284901 :=
  q3 49284901 2 [2, 2, 3, 3, 5, 5, 7, 7823]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L222830857 : Nat.Prime 222830857 :=
  q3 222830857 5 [2, 2, 2, 3, 3, 3094873]
    (by intro r hr; fin_cases hr <;> first | exact L3094873 | norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L286314449 : Nat.Prime 286314449 :=
  q3 286314449 3 [2, 2, 2, 2, 7, 7, 7, 7, 29, 257]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L371316733 : Nat.Prime 371316733 :=
  q3 371316733 2 [2, 2, 3, 47, 571, 1153]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L405458497 : Nat.Prime 405458497 :=
  q3 405458497 5 [2, 2, 2, 2, 2, 2, 3, 3, 839, 839]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L1254512033 : Nat.Prime 1254512033 :=
  q3 1254512033 3 [2, 2, 2, 2, 2, 863, 45427]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L3909843799 : Nat.Prime 3909843799 :=
  q3 3909843799 3 [2, 3, 7, 37, 509, 4943]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L13369851421 : Nat.Prime 13369851421 :=
  q3 13369851421 6 [2, 2, 3, 5, 222830857]
    (by intro r hr; fin_cases hr <;> first | exact L222830857 | norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L36883872251 : Nat.Prime 36883872251 :=
  q3 36883872251 7 [2, 5, 5, 5, 1733, 85133]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L281508753527 : Nat.Prime 281508753527 :=
  q3 281508753527 7 [2, 7, 11, 13, 3823, 36781]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L457024161409 : Nat.Prime 457024161409 :=
  q3 457024161409 11 [2, 2, 2, 2, 2, 2, 2, 3, 19, 137, 457229]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L1443943953469 : Nat.Prime 1443943953469 :=
  q3 1443943953469 2 [2, 2, 3, 3, 3, 13369851421]
    (by intro r hr; fin_cases hr <;> first | exact L13369851421 | norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L17599749180031 : Nat.Prime 17599749180031 :=
  q3 17599749180031 3 [2, 3, 3, 5, 683, 286314449]
    (by intro r hr; fin_cases hr <;> first | exact L286314449 | norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L38134973197753921 : Nat.Prime 38134973197753921 :=
  q3 38134973197753921 7 [2, 2, 2, 2, 2, 2, 3, 3, 5, 359, 36883872251]
    (by intro r hr; fin_cases hr <;> first | exact L36883872251 | norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L71469409281476993 : Nat.Prime 71469409281476993 :=
  q3 71469409281476993 3 [2, 2, 2, 2, 2, 2, 2, 29, 43, 269, 461, 3610693]
    (by intro r hr; fin_cases hr <;> first | exact L3610693 | norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L346637541139803649 : Nat.Prime 346637541139803649 :=
  q3 346637541139803649 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 107, 257, 3221, 121327]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L11060896584475326863 : Nat.Prime 11060896584475326863 :=
  q3 11060896584475326863 5 [2, 7, 13, 42089, 1443943953469]
    (by intro r hr; fin_cases hr <;> first | exact L1443943953469 | norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L4911038083507045127173 : Nat.Prime 4911038083507045127173 :=
  q3 4911038083507045127173 2 [2, 2, 3, 37, 11060896584475326863]
    (by intro r hr; fin_cases hr <;> first | exact L11060896584475326863 | norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L127686990171183173306497 : Nat.Prime 127686990171183173306497 :=
  q3 127686990171183173306497 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 73, 149, 193, 17599749180031]
    (by intro r hr; fin_cases hr <;> first | exact L17599749180031 | norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L255373980342366346612993 : Nat.Prime 255373980342366346612993 :=
  q3 255373980342366346612993 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 73, 149, 193, 17599749180031]
    (by intro r hr; fin_cases hr <;> first | exact L17599749180031 | norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L16655723119873239323195041 : Nat.Prime 16655723119873239323195041 :=
  q3 16655723119873239323195041 21 [2, 2, 2, 2, 2, 3, 5, 13, 197, 1879, 19419649, 371316733]
    (by intro r hr; fin_cases hr <;> first | exact L19419649 | exact L371316733 | norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem L957329954441330777289506711969 : Nat.Prime 957329954441330777289506711969 :=
  q3 957329954441330777289506711969 3 [2, 2, 2, 2, 2, 11, 157, 587, 5477, 8951, 12213863, 49284901]
    (by intro r hr; fin_cases hr <;> first | exact L12213863 | exact L49284901 | norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem c89 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 89) = 8 * 89) : False := by
  have P19 : Nat.Prime 19 := by norm_num
  have P37 : Nat.Prime 37 := by norm_num
  have P151 : Nat.Prime 151 := by norm_num
  have P11173 : Nat.Prime 11173 := by norm_num
  have P290497 : Nat.Prime 290497 := by norm_num
  have D290497 : 290497 ∣ n := q10 hn ha (by norm_num) P290497 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D11173 : 11173 ∣ n := q8 hn hS P290497 (by norm_num) (by norm_num) D290497 P11173 (by norm_num) (by norm_num)
  have D37 : 37 ∣ n := q8 hn hS P11173 (by norm_num) (by norm_num) D11173 P37 (by norm_num) (by norm_num)
  have D151 : 151 ∣ n := q8 hn hS P11173 (by norm_num) (by norm_num) D11173 P151 (by norm_num) (by norm_num)
  exact q9 hn hS P37 (by norm_num) (by norm_num) D37 P151 (by norm_num) (by norm_num) D151 (by norm_num) P19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c107 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 107) = 8 * 107) : False := by
  have P11 : Nat.Prime 11 := by norm_num
  have P43 : Nat.Prime 43 := by norm_num
  have P257 : Nat.Prime 257 := by norm_num
  have P744721 : Nat.Prime 744721 := by norm_num
  have P1489441 : Nat.Prime 1489441 := by norm_num
  have D257 : 257 ∣ n := q10 hn ha (by norm_num) P257 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D43 : 43 ∣ n := q8 hn hS P257 (by norm_num) (by norm_num) D257 P43 (by norm_num) (by norm_num)
  have D1489441 : 1489441 ∣ n := q10 hn ha (by norm_num) P1489441 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D744721 : 744721 ∣ n := q8 hn hS P1489441 (by norm_num) (by norm_num) D1489441 P744721 (by norm_num) (by norm_num)
  exact q9 hn hS P43 (by norm_num) (by norm_num) D43 P744721 (by norm_num) (by norm_num) D744721 (by norm_num) P11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c137 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 137) = 8 * 137) : False := by
  have P43 : Nat.Prime 43 := by norm_num
  have P257 : Nat.Prime 257 := by norm_num
  have P457024161409 : Nat.Prime 457024161409 := L457024161409
  have D257 : 257 ∣ n := q10 hn ha (by norm_num) P257 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D457024161409 : 457024161409 ∣ n := q10 hn ha (by norm_num) P457024161409 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact q9 hn hS P257 (by norm_num) (by norm_num) D257 P457024161409 (by norm_num) (by norm_num) D457024161409 (by norm_num) P43 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c149 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 149) = 8 * 149) : False := by
  have P29 : Nat.Prime 29 := by norm_num
  have P4911038083507045127173 : Nat.Prime 4911038083507045127173 := L4911038083507045127173
  have P127686990171183173306497 : Nat.Prime 127686990171183173306497 := L127686990171183173306497
  have P255373980342366346612993 : Nat.Prime 255373980342366346612993 := L255373980342366346612993
  have D255373980342366346612993 : 255373980342366346612993 ∣ n := q10 hn ha (by norm_num) P255373980342366346612993 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D127686990171183173306497 : 127686990171183173306497 ∣ n := q8 hn hS P255373980342366346612993 (by norm_num) (by norm_num) D255373980342366346612993 P127686990171183173306497 (by norm_num) (by norm_num)
  have D4911038083507045127173 : 4911038083507045127173 ∣ n := q8 hn hS P127686990171183173306497 (by norm_num) (by norm_num) D127686990171183173306497 P4911038083507045127173 (by norm_num) (by norm_num)
  exact qsq hn hS P4911038083507045127173 (by norm_num) (by norm_num) D4911038083507045127173 P29 (by norm_num) (by norm_num) (by norm_num)

theorem c173 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 173) = 8 * 173) : False := by
  have P7 : Nat.Prime 7 := by norm_num
  have P1483 : Nat.Prime 1483 := by norm_num
  have P11863 : Nat.Prime 11863 := by norm_num
  have P166081 : Nat.Prime 166081 := by norm_num
  have D166081 : 166081 ∣ n := q10 hn ha (by norm_num) P166081 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D11863 : 11863 ∣ n := q8 hn hS P166081 (by norm_num) (by norm_num) D166081 P11863 (by norm_num) (by norm_num)
  have D1483 : 1483 ∣ n := q8 hn hS P11863 (by norm_num) (by norm_num) D11863 P1483 (by norm_num) (by norm_num)
  exact q9 hn hS P166081 (by norm_num) (by norm_num) D166081 P1483 (by norm_num) (by norm_num) D1483 (by norm_num) P7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c179 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 179) = 8 * 179) : False := by
  have P17 : Nat.Prime 17 := by norm_num
  have P577 : Nat.Prime 577 := by norm_num
  have P6925153 : Nat.Prime 6925153 := L6925153
  have D6925153 : 6925153 ∣ n := q10 hn ha (by norm_num) P6925153 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D577 : 577 ∣ n := q8 hn hS P6925153 (by norm_num) (by norm_num) D6925153 P577 (by norm_num) (by norm_num)
  exact qsq hn hS P577 (by norm_num) (by norm_num) D577 P17 (by norm_num) (by norm_num) (by norm_num)

theorem c197 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 197) = 8 * 197) : False := by
  have P5 : Nat.Prime 5 := by norm_num
  have P3909843799 : Nat.Prime 3909843799 := L3909843799
  have P281508753527 : Nat.Prime 281508753527 := L281508753527
  have P16655723119873239323195041 : Nat.Prime 16655723119873239323195041 := L16655723119873239323195041
  have D16655723119873239323195041 : 16655723119873239323195041 ∣ n := q10 hn ha (by norm_num) P16655723119873239323195041 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D281508753527 : 281508753527 ∣ n := q8 hn hS P16655723119873239323195041 (by norm_num) (by norm_num) D16655723119873239323195041 P281508753527 (by norm_num) (by norm_num)
  have D3909843799 : 3909843799 ∣ n := q8 hn hS P281508753527 (by norm_num) (by norm_num) D281508753527 P3909843799 (by norm_num) (by norm_num)
  exact qsq hn hS P3909843799 (by norm_num) (by norm_num) D3909843799 P5 (by norm_num) (by norm_num) (by norm_num)

theorem c227 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 227) = 8 * 227) : False := by
  have P5 : Nat.Prime 5 := by norm_num
  have P50849 : Nat.Prime 50849 := by norm_num
  have D50849 : 50849 ∣ n := q10 hn ha (by norm_num) P50849 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact qsq hn hS P50849 (by norm_num) (by norm_num) D50849 P5 (by norm_num) (by norm_num) (by norm_num)

theorem c233 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 233) = 8 * 233) : False := by
  have P11 : Nat.Prime 11 := by norm_num
  have P43 : Nat.Prime 43 := by norm_num
  have P257 : Nat.Prime 257 := by norm_num
  have P7457 : Nat.Prime 7457 := by norm_num
  have D7457 : 7457 ∣ n := q10 hn ha (by norm_num) P7457 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D257 : 257 ∣ n := q10 hn ha (by norm_num) P257 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D43 : 43 ∣ n := q8 hn hS P257 (by norm_num) (by norm_num) D257 P43 (by norm_num) (by norm_num)
  exact q9 hn hS P7457 (by norm_num) (by norm_num) D7457 P43 (by norm_num) (by norm_num) D43 (by norm_num) P11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c239 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 239) = 8 * 239) : False := by
  have P5 : Nat.Prime 5 := by norm_num
  have P7649 : Nat.Prime 7649 := by norm_num
  have D7649 : 7649 ∣ n := q10 hn ha (by norm_num) P7649 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact qsq hn hS P7649 (by norm_num) (by norm_num) D7649 P5 (by norm_num) (by norm_num) (by norm_num)

theorem c257 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 257) = 8 * 257) : False := by
  have P5 : Nat.Prime 5 := by norm_num
  have P346637541139803649 : Nat.Prime 346637541139803649 := L346637541139803649
  have D346637541139803649 : 346637541139803649 ∣ n := q10 hn ha (by norm_num) P346637541139803649 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact qsq hn hS P346637541139803649 (by norm_num) (by norm_num) D346637541139803649 P5 (by norm_num) (by norm_num) (by norm_num)

theorem c263 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 263) = 8 * 263) : False := by
  have P7 : Nat.Prime 7 := by norm_num
  have P13 : Nat.Prime 13 := by norm_num
  have P1091 : Nat.Prime 1091 := by norm_num
  have P58913 : Nat.Prime 58913 := by norm_num
  have D58913 : 58913 ∣ n := q10 hn ha (by norm_num) P58913 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D1091 : 1091 ∣ n := q8 hn hS P58913 (by norm_num) (by norm_num) D58913 P1091 (by norm_num) (by norm_num)
  have D13 : 13 ∣ n := q8 hn hS P1091 (by norm_num) (by norm_num) D1091 P13 (by norm_num) (by norm_num)
  exact q9 hn hS P1091 (by norm_num) (by norm_num) D1091 P13 (by norm_num) (by norm_num) D13 (by norm_num) P7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c269 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 269) = 8 * 269) : False := by
  have P5 : Nat.Prime 5 := by norm_num
  have P19 : Nat.Prime 19 := by norm_num
  have P12653 : Nat.Prime 12653 := by norm_num
  have P5533529 : Nat.Prime 5533529 := L5533529
  have P71469409281476993 : Nat.Prime 71469409281476993 := L71469409281476993
  have D71469409281476993 : 71469409281476993 ∣ n := q10 hn ha (by norm_num) P71469409281476993 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D5533529 : 5533529 ∣ n := q8 hn hS P71469409281476993 (by norm_num) (by norm_num) D71469409281476993 P5533529 (by norm_num) (by norm_num)
  have D12653 : 12653 ∣ n := q8 hn hS P71469409281476993 (by norm_num) (by norm_num) D71469409281476993 P12653 (by norm_num) (by norm_num)
  have D19 : 19 ∣ n := q8 hn hS P12653 (by norm_num) (by norm_num) D12653 P19 (by norm_num) (by norm_num)
  exact q9 hn hS P5533529 (by norm_num) (by norm_num) D5533529 P19 (by norm_num) (by norm_num) D19 (by norm_num) P5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c359 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 359) = 8 * 359) : False := by
  have P11 : Nat.Prime 11 := by norm_num
  have P43 : Nat.Prime 43 := by norm_num
  have P257 : Nat.Prime 257 := by norm_num
  have P7457 : Nat.Prime 7457 := by norm_num
  have P38134973197753921 : Nat.Prime 38134973197753921 := L38134973197753921
  have D257 : 257 ∣ n := q10 hn ha (by norm_num) P257 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D43 : 43 ∣ n := q8 hn hS P257 (by norm_num) (by norm_num) D257 P43 (by norm_num) (by norm_num)
  have D38134973197753921 : 38134973197753921 ∣ n := q10 hn ha (by norm_num) P38134973197753921 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D7457 : 7457 ∣ n := q8 hn hS P38134973197753921 (by norm_num) (by norm_num) D38134973197753921 P7457 (by norm_num) (by norm_num)
  exact q9 hn hS P43 (by norm_num) (by norm_num) D43 P7457 (by norm_num) (by norm_num) D7457 (by norm_num) P11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c443 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 443) = 8 * 443) : False := by
  have P5 : Nat.Prime 5 := by norm_num
  have P149 : Nat.Prime 149 := by norm_num
  have P99233 : Nat.Prime 99233 := by norm_num
  have D99233 : 99233 ∣ n := q10 hn ha (by norm_num) P99233 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D149 : 149 ∣ n := q8 hn hS P99233 (by norm_num) (by norm_num) D99233 P149 (by norm_num) (by norm_num)
  exact qsq hn hS P149 (by norm_num) (by norm_num) D149 P5 (by norm_num) (by norm_num) (by norm_num)

theorem c449 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 449) = 8 * 449) : False := by
  have P7 : Nat.Prime 7 := by norm_num
  have P41 : Nat.Prime 41 := by norm_num
  have P83 : Nat.Prime 83 := by norm_num
  have P129313 : Nat.Prime 129313 := by norm_num
  have D129313 : 129313 ∣ n := q10 hn ha (by norm_num) P129313 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D83 : 83 ∣ n := q8 hn hS P129313 (by norm_num) (by norm_num) D129313 P83 (by norm_num) (by norm_num)
  have D41 : 41 ∣ n := q8 hn hS P129313 (by norm_num) (by norm_num) D129313 P41 (by norm_num) (by norm_num)
  exact q9 hn hS P83 (by norm_num) (by norm_num) D83 P41 (by norm_num) (by norm_num) D41 (by norm_num) P7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c479 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 479) = 8 * 479) : False := by
  have P5 : Nat.Prime 5 := by norm_num
  have P19 : Nat.Prime 19 := by norm_num
  have P37 : Nat.Prime 37 := by norm_num
  have P73 : Nat.Prime 73 := by norm_num
  have P15329 : Nat.Prime 15329 := by norm_num
  have D15329 : 15329 ∣ n := q10 hn ha (by norm_num) P15329 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D73 : 73 ∣ n := q8 hn hS P15329 (by norm_num) (by norm_num) D15329 P73 (by norm_num) (by norm_num)
  have D37 : 37 ∣ n := q8 hn hS P73 (by norm_num) (by norm_num) D73 P37 (by norm_num) (by norm_num)
  have D19 : 19 ∣ n := q8 hn hS P37 (by norm_num) (by norm_num) D37 P19 (by norm_num) (by norm_num)
  exact q9 hn hS P15329 (by norm_num) (by norm_num) D15329 P19 (by norm_num) (by norm_num) D19 (by norm_num) P5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c503 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 503) = 8 * 503) : False := by
  have P11 : Nat.Prime 11 := by norm_num
  have P43 : Nat.Prime 43 := by norm_num
  have P257 : Nat.Prime 257 := by norm_num
  have P2683 : Nat.Prime 2683 := by norm_num
  have P16097 : Nat.Prime 16097 := by norm_num
  have D257 : 257 ∣ n := q10 hn ha (by norm_num) P257 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D43 : 43 ∣ n := q8 hn hS P257 (by norm_num) (by norm_num) D257 P43 (by norm_num) (by norm_num)
  have D16097 : 16097 ∣ n := q10 hn ha (by norm_num) P16097 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D2683 : 2683 ∣ n := q8 hn hS P16097 (by norm_num) (by norm_num) D16097 P2683 (by norm_num) (by norm_num)
  exact q9 hn hS P43 (by norm_num) (by norm_num) D43 P2683 (by norm_num) (by norm_num) D2683 (by norm_num) P11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c587 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 587) = 8 * 587) : False := by
  have P5 : Nat.Prime 5 := by norm_num
  have P131489 : Nat.Prime 131489 := by norm_num
  have P957329954441330777289506711969 : Nat.Prime 957329954441330777289506711969 := L957329954441330777289506711969
  have D131489 : 131489 ∣ n := q10 hn ha (by norm_num) P131489 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D957329954441330777289506711969 : 957329954441330777289506711969 ∣ n := q10 hn ha (by norm_num) P957329954441330777289506711969 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact q9 hn hS P131489 (by norm_num) (by norm_num) D131489 P957329954441330777289506711969 (by norm_num) (by norm_num) D957329954441330777289506711969 (by norm_num) P5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c701 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 701) = 8 * 701) : False := by
  have P11 : Nat.Prime 11 := by norm_num
  have P43 : Nat.Prime 43 := by norm_num
  have P257 : Nat.Prime 257 := by norm_num
  have P3739 : Nat.Prime 3739 := by norm_num
  have P22433 : Nat.Prime 22433 := by norm_num
  have D257 : 257 ∣ n := q10 hn ha (by norm_num) P257 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D43 : 43 ∣ n := q8 hn hS P257 (by norm_num) (by norm_num) D257 P43 (by norm_num) (by norm_num)
  have D22433 : 22433 ∣ n := q10 hn ha (by norm_num) P22433 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D3739 : 3739 ∣ n := q8 hn hS P22433 (by norm_num) (by norm_num) D22433 P3739 (by norm_num) (by norm_num)
  exact q9 hn hS P43 (by norm_num) (by norm_num) D43 P3739 (by norm_num) (by norm_num) D3739 (by norm_num) P11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c719 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 719) = 8 * 719) : False := by
  have P11 : Nat.Prime 11 := by norm_num
  have P43 : Nat.Prime 43 := by norm_num
  have P257 : Nat.Prime 257 := by norm_num
  have P6577 : Nat.Prime 6577 := by norm_num
  have P26321153 : Nat.Prime 26321153 := L26321153
  have D257 : 257 ∣ n := q10 hn ha (by norm_num) P257 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D43 : 43 ∣ n := q8 hn hS P257 (by norm_num) (by norm_num) D257 P43 (by norm_num) (by norm_num)
  have D26321153 : 26321153 ∣ n := q10 hn ha (by norm_num) P26321153 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D6577 : 6577 ∣ n := q8 hn hS P26321153 (by norm_num) (by norm_num) D26321153 P6577 (by norm_num) (by norm_num)
  exact q9 hn hS P43 (by norm_num) (by norm_num) D43 P6577 (by norm_num) (by norm_num) D6577 (by norm_num) P11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c821 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 821) = 8 * 821) : False := by
  have P11 : Nat.Prime 11 := by norm_num
  have P43 : Nat.Prime 43 := by norm_num
  have P257 : Nat.Prime 257 := by norm_num
  have P1287329 : Nat.Prime 1287329 := by norm_num
  have D1287329 : 1287329 ∣ n := q10 hn ha (by norm_num) P1287329 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D257 : 257 ∣ n := q10 hn ha (by norm_num) P257 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D43 : 43 ∣ n := q8 hn hS P257 (by norm_num) (by norm_num) D257 P43 (by norm_num) (by norm_num)
  exact q9 hn hS P1287329 (by norm_num) (by norm_num) D1287329 P43 (by norm_num) (by norm_num) D43 (by norm_num) P11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c839 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 839) = 8 * 839) : False := by
  have P11 : Nat.Prime 11 := by norm_num
  have P43 : Nat.Prime 43 := by norm_num
  have P257 : Nat.Prime 257 := by norm_num
  have P439 : Nat.Prime 439 := by norm_num
  have P2777113 : Nat.Prime 2777113 := by norm_num
  have P405458497 : Nat.Prime 405458497 := L405458497
  have D257 : 257 ∣ n := q10 hn ha (by norm_num) P257 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D43 : 43 ∣ n := q8 hn hS P257 (by norm_num) (by norm_num) D257 P43 (by norm_num) (by norm_num)
  have D405458497 : 405458497 ∣ n := q10 hn ha (by norm_num) P405458497 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D2777113 : 2777113 ∣ n := q8 hn hS P405458497 (by norm_num) (by norm_num) D405458497 P2777113 (by norm_num) (by norm_num)
  have D439 : 439 ∣ n := q8 hn hS P2777113 (by norm_num) (by norm_num) D2777113 P439 (by norm_num) (by norm_num)
  exact q9 hn hS P43 (by norm_num) (by norm_num) D43 P439 (by norm_num) (by norm_num) D439 (by norm_num) P11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c857 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 857) = 8 * 857) : False := by
  have P7 : Nat.Prime 7 := by norm_num
  have P97 : Nat.Prime 97 := by norm_num
  have P3647393 : Nat.Prime 3647393 := L3647393
  have D3647393 : 3647393 ∣ n := q10 hn ha (by norm_num) P3647393 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D97 : 97 ∣ n := q8 hn hS P3647393 (by norm_num) (by norm_num) D3647393 P97 (by norm_num) (by norm_num)
  exact qsq hn hS P97 (by norm_num) (by norm_num) D97 P7 (by norm_num) (by norm_num) (by norm_num)

theorem c863 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 863) = 8 * 863) : False := by
  have P5 : Nat.Prime 5 := by norm_num
  have P19 : Nat.Prime 19 := by norm_num
  have P59 : Nat.Prime 59 := by norm_num
  have P1823 : Nat.Prime 1823 := by norm_num
  have P38231 : Nat.Prime 38231 := by norm_num
  have P1254512033 : Nat.Prime 1254512033 := L1254512033
  have D1254512033 : 1254512033 ∣ n := q10 hn ha (by norm_num) P1254512033 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D38231 : 38231 ∣ n := q8 hn hS P1254512033 (by norm_num) (by norm_num) D1254512033 P38231 (by norm_num) (by norm_num)
  have D59 : 59 ∣ n := q8 hn hS P38231 (by norm_num) (by norm_num) D38231 P59 (by norm_num) (by norm_num)
  have D1823 : 1823 ∣ n := q8 hn hS P1254512033 (by norm_num) (by norm_num) D1254512033 P1823 (by norm_num) (by norm_num)
  have D19 : 19 ∣ n := q8 hn hS P1823 (by norm_num) (by norm_num) D1823 P19 (by norm_num) (by norm_num)
  exact q9 hn hS P59 (by norm_num) (by norm_num) D59 P19 (by norm_num) (by norm_num) D19 (by norm_num) P5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c881 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 881) = 8 * 881) : False := by
  have P11 : Nat.Prime 11 := by norm_num
  have P43 : Nat.Prime 43 := by norm_num
  have P257 : Nat.Prime 257 := by norm_num
  have P211441 : Nat.Prime 211441 := by norm_num
  have P422881 : Nat.Prime 422881 := by norm_num
  have D257 : 257 ∣ n := q10 hn ha (by norm_num) P257 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D43 : 43 ∣ n := q8 hn hS P257 (by norm_num) (by norm_num) D257 P43 (by norm_num) (by norm_num)
  have D422881 : 422881 ∣ n := q10 hn ha (by norm_num) P422881 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D211441 : 211441 ∣ n := q8 hn hS P422881 (by norm_num) (by norm_num) D422881 P211441 (by norm_num) (by norm_num)
  exact q9 hn hS P43 (by norm_num) (by norm_num) D43 P211441 (by norm_num) (by norm_num) D211441 (by norm_num) P11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c971 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 971) = 8 * 971) : False := by
  have P5 : Nat.Prime 5 := by norm_num
  have P499 : Nat.Prime 499 := by norm_num
  have P997 : Nat.Prime 997 := by norm_num
  have P13329889 : Nat.Prime 13329889 := L13329889
  have D13329889 : 13329889 ∣ n := q10 hn ha (by norm_num) P13329889 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D997 : 997 ∣ n := q8 hn hS P13329889 (by norm_num) (by norm_num) D13329889 P997 (by norm_num) (by norm_num)
  have D499 : 499 ∣ n := q8 hn hS P997 (by norm_num) (by norm_num) D997 P499 (by norm_num) (by norm_num)
  exact qsq hn hS P499 (by norm_num) (by norm_num) D499 P5 (by norm_num) (by norm_num) (by norm_num)

theorem c1091 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 1091) = 8 * 1091) : False := by
  have P23 : Nat.Prime 23 := by norm_num
  have P34913 : Nat.Prime 34913 := by norm_num
  have D34913 : 34913 ∣ n := q10 hn ha (by norm_num) P34913 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact qsq hn hS P34913 (by norm_num) (by norm_num) D34913 P23 (by norm_num) (by norm_num) (by norm_num)

theorem c1499 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 1499) = 8 * 1499) : False := by
  have P7 : Nat.Prime 7 := by norm_num
  have P13 : Nat.Prime 13 := by norm_num
  have P41 : Nat.Prime 41 := by norm_num
  have P47969 : Nat.Prime 47969 := by norm_num
  have D47969 : 47969 ∣ n := q10 hn ha (by norm_num) P47969 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D41 : 41 ∣ n := q8 hn hS P47969 (by norm_num) (by norm_num) D47969 P41 (by norm_num) (by norm_num)
  have D13 : 13 ∣ n := q8 hn hS P47969 (by norm_num) (by norm_num) D47969 P13 (by norm_num) (by norm_num)
  exact q9 hn hS P41 (by norm_num) (by norm_num) D41 P13 (by norm_num) (by norm_num) D13 (by norm_num) P7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c1553 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 1553) = 8 * 1553) : False := by
  have P11 : Nat.Prime 11 := by norm_num
  have P43 : Nat.Prime 43 := by norm_num
  have P257 : Nat.Prime 257 := by norm_num
  have P49697 : Nat.Prime 49697 := by norm_num
  have D49697 : 49697 ∣ n := q10 hn ha (by norm_num) P49697 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D257 : 257 ∣ n := q10 hn ha (by norm_num) P257 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D43 : 43 ∣ n := q8 hn hS P257 (by norm_num) (by norm_num) D257 P43 (by norm_num) (by norm_num)
  exact q9 hn hS P49697 (by norm_num) (by norm_num) D49697 P43 (by norm_num) (by norm_num) D43 (by norm_num) P11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c1667 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 1667) = 8 * 1667) : False := by
  have P7 : Nat.Prime 7 := by norm_num
  have P160033 : Nat.Prime 160033 := by norm_num
  have D160033 : 160033 ∣ n := q10 hn ha (by norm_num) P160033 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact qsq hn hS P160033 (by norm_num) (by norm_num) D160033 P7 (by norm_num) (by norm_num) (by norm_num)

theorem c1721 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 1721) = 8 * 1721) : False := by
  have P5 : Nat.Prime 5 := by norm_num
  have P6002849 : Nat.Prime 6002849 := L6002849
  have D6002849 : 6002849 ∣ n := q10 hn ha (by norm_num) P6002849 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact qsq hn hS P6002849 (by norm_num) (by norm_num) D6002849 P5 (by norm_num) (by norm_num) (by norm_num)

theorem c2099 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 2099) = 8 * 2099) : False := by
  have P5 : Nat.Prime 5 := by norm_num
  have P2239 : Nat.Prime 2239 := by norm_num
  have P67169 : Nat.Prime 67169 := by norm_num
  have D67169 : 67169 ∣ n := q10 hn ha (by norm_num) P67169 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D2239 : 2239 ∣ n := q8 hn hS P67169 (by norm_num) (by norm_num) D67169 P2239 (by norm_num) (by norm_num)
  exact q9 hn hS P67169 (by norm_num) (by norm_num) D67169 P2239 (by norm_num) (by norm_num) D2239 (by norm_num) P5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c2411 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 2411) = 8 * 2411) : False := by
  have P11 : Nat.Prime 11 := by norm_num
  have P43 : Nat.Prime 43 := by norm_num
  have P257 : Nat.Prime 257 := by norm_num
  have P77153 : Nat.Prime 77153 := by norm_num
  have D77153 : 77153 ∣ n := q10 hn ha (by norm_num) P77153 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D257 : 257 ∣ n := q10 hn ha (by norm_num) P257 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D43 : 43 ∣ n := q8 hn hS P257 (by norm_num) (by norm_num) D257 P43 (by norm_num) (by norm_num)
  exact q9 hn hS P77153 (by norm_num) (by norm_num) D77153 P43 (by norm_num) (by norm_num) D43 (by norm_num) P11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c2699 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 2699) = 8 * 2699) : False := by
  have P5 : Nat.Prime 5 := by norm_num
  have P2879 : Nat.Prime 2879 := by norm_num
  have P86369 : Nat.Prime 86369 := by norm_num
  have D86369 : 86369 ∣ n := q10 hn ha (by norm_num) P86369 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D2879 : 2879 ∣ n := q8 hn hS P86369 (by norm_num) (by norm_num) D86369 P2879 (by norm_num) (by norm_num)
  exact q9 hn hS P86369 (by norm_num) (by norm_num) D86369 P2879 (by norm_num) (by norm_num) D2879 (by norm_num) P5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c2789 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 2789) = 8 * 2789) : False := by
  have P11 : Nat.Prime 11 := by norm_num
  have P43 : Nat.Prime 43 := by norm_num
  have P257 : Nat.Prime 257 := by norm_num
  have P3302177 : Nat.Prime 3302177 := L3302177
  have D3302177 : 3302177 ∣ n := q10 hn ha (by norm_num) P3302177 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D257 : 257 ∣ n := q10 hn ha (by norm_num) P257 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D43 : 43 ∣ n := q8 hn hS P257 (by norm_num) (by norm_num) D257 P43 (by norm_num) (by norm_num)
  exact q9 hn hS P3302177 (by norm_num) (by norm_num) D3302177 P43 (by norm_num) (by norm_num) D43 (by norm_num) P11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c2819 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 2819) = 8 * 2819) : False := by
  have P11 : Nat.Prime 11 := by norm_num
  have P43 : Nat.Prime 43 := by norm_num
  have P257 : Nat.Prime 257 := by norm_num
  have P2706241 : Nat.Prime 2706241 := by norm_num
  have D2706241 : 2706241 ∣ n := q10 hn ha (by norm_num) P2706241 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D257 : 257 ∣ n := q10 hn ha (by norm_num) P257 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D43 : 43 ∣ n := q8 hn hS P257 (by norm_num) (by norm_num) D257 P43 (by norm_num) (by norm_num)
  exact q9 hn hS P2706241 (by norm_num) (by norm_num) D2706241 P43 (by norm_num) (by norm_num) D43 (by norm_num) P11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c3083 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 3083) = 8 * 3083) : False := by
  have P43 : Nat.Prime 43 := by norm_num
  have P257 : Nat.Prime 257 := by norm_num
  have P591937 : Nat.Prime 591937 := by norm_num
  have D257 : 257 ∣ n := q10 hn ha (by norm_num) P257 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D591937 : 591937 ∣ n := q10 hn ha (by norm_num) P591937 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact q9 hn hS P257 (by norm_num) (by norm_num) D257 P591937 (by norm_num) (by norm_num) D591937 (by norm_num) P43 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c3203 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 3203) = 8 * 3203) : False := by
  have P11 : Nat.Prime 11 := by norm_num
  have P43 : Nat.Prime 43 := by norm_num
  have P257 : Nat.Prime 257 := by norm_num
  have P102497 : Nat.Prime 102497 := by norm_num
  have D102497 : 102497 ∣ n := q10 hn ha (by norm_num) P102497 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D257 : 257 ∣ n := q10 hn ha (by norm_num) P257 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D43 : 43 ∣ n := q8 hn hS P257 (by norm_num) (by norm_num) D257 P43 (by norm_num) (by norm_num)
  exact q9 hn hS P102497 (by norm_num) (by norm_num) D102497 P43 (by norm_num) (by norm_num) D43 (by norm_num) P11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c3581 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 3581) = 8 * 3581) : False := by
  have P11 : Nat.Prime 11 := by norm_num
  have P43 : Nat.Prime 43 := by norm_num
  have P257 : Nat.Prime 257 := by norm_num
  have P11802977 : Nat.Prime 11802977 := L11802977
  have D11802977 : 11802977 ∣ n := q10 hn ha (by norm_num) P11802977 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D257 : 257 ∣ n := q10 hn ha (by norm_num) P257 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D43 : 43 ∣ n := q8 hn hS P257 (by norm_num) (by norm_num) D257 P43 (by norm_num) (by norm_num)
  exact q9 hn hS P11802977 (by norm_num) (by norm_num) D11802977 P43 (by norm_num) (by norm_num) D43 (by norm_num) P11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c3989 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 3989) = 8 * 3989) : False := by
  have P5 : Nat.Prime 5 := by norm_num
  have P127649 : Nat.Prime 127649 := by norm_num
  have D127649 : 127649 ∣ n := q10 hn ha (by norm_num) P127649 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact qsq hn hS P127649 (by norm_num) (by norm_num) D127649 P5 (by norm_num) (by norm_num) (by norm_num)

theorem c4349 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 4349) = 8 * 4349) : False := by
  have P7 : Nat.Prime 7 := by norm_num
  have P1670017 : Nat.Prime 1670017 := by norm_num
  have D1670017 : 1670017 ∣ n := q10 hn ha (by norm_num) P1670017 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact qsq hn hS P1670017 (by norm_num) (by norm_num) D1670017 P7 (by norm_num) (by norm_num) (by norm_num)

theorem c4799 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 4799) = 8 * 4799) : False := by
  have P11 : Nat.Prime 11 := by norm_num
  have P43 : Nat.Prime 43 := by norm_num
  have P257 : Nat.Prime 257 := by norm_num
  have P307 : Nat.Prime 307 := by norm_num
  have P1382113 : Nat.Prime 1382113 := by norm_num
  have D257 : 257 ∣ n := q10 hn ha (by norm_num) P257 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D43 : 43 ∣ n := q8 hn hS P257 (by norm_num) (by norm_num) D257 P43 (by norm_num) (by norm_num)
  have D1382113 : 1382113 ∣ n := q10 hn ha (by norm_num) P1382113 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D307 : 307 ∣ n := q8 hn hS P1382113 (by norm_num) (by norm_num) D1382113 P307 (by norm_num) (by norm_num)
  exact q9 hn hS P43 (by norm_num) (by norm_num) D43 P307 (by norm_num) (by norm_num) D307 (by norm_num) P11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c5099 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 5099) = 8 * 5099) : False := by
  have P7 : Nat.Prime 7 := by norm_num
  have P163169 : Nat.Prime 163169 := by norm_num
  have D163169 : 163169 ∣ n := q10 hn ha (by norm_num) P163169 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact qsq hn hS P163169 (by norm_num) (by norm_num) D163169 P7 (by norm_num) (by norm_num) (by norm_num)

theorem c5309 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 5309) = 8 * 5309) : False := by
  have P5 : Nat.Prime 5 := by norm_num
  have P809 : Nat.Prime 809 := by norm_num
  have P169889 : Nat.Prime 169889 := by norm_num
  have D169889 : 169889 ∣ n := q10 hn ha (by norm_num) P169889 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D809 : 809 ∣ n := q8 hn hS P169889 (by norm_num) (by norm_num) D169889 P809 (by norm_num) (by norm_num)
  exact q9 hn hS P169889 (by norm_num) (by norm_num) D169889 P809 (by norm_num) (by norm_num) D809 (by norm_num) P5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c5519 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 5519) = 8 * 5519) : False := by
  have P29 : Nat.Prime 29 := by norm_num
  have P176609 : Nat.Prime 176609 := by norm_num
  have D176609 : 176609 ∣ n := q10 hn ha (by norm_num) P176609 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact qsq hn hS P176609 (by norm_num) (by norm_num) D176609 P29 (by norm_num) (by norm_num) (by norm_num)

theorem c5897 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 5897) = 8 * 5897) : False := by
  have P5 : Nat.Prime 5 := by norm_num
  have P17569 : Nat.Prime 17569 := by norm_num
  have P5095009 : Nat.Prime 5095009 := L5095009
  have D5095009 : 5095009 ∣ n := q10 hn ha (by norm_num) P5095009 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D17569 : 17569 ∣ n := q8 hn hS P5095009 (by norm_num) (by norm_num) D5095009 P17569 (by norm_num) (by norm_num)
  exact q9 hn hS P5095009 (by norm_num) (by norm_num) D5095009 P17569 (by norm_num) (by norm_num) D17569 (by norm_num) P5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c6221 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 6221) = 8 * 6221) : False := by
  have P11 : Nat.Prime 11 := by norm_num
  have P43 : Nat.Prime 43 := by norm_num
  have P257 : Nat.Prime 257 := by norm_num
  have P6270769 : Nat.Prime 6270769 := L6270769
  have P12541537 : Nat.Prime 12541537 := L12541537
  have D257 : 257 ∣ n := q10 hn ha (by norm_num) P257 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D43 : 43 ∣ n := q8 hn hS P257 (by norm_num) (by norm_num) D257 P43 (by norm_num) (by norm_num)
  have D12541537 : 12541537 ∣ n := q10 hn ha (by norm_num) P12541537 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D6270769 : 6270769 ∣ n := q8 hn hS P12541537 (by norm_num) (by norm_num) D12541537 P6270769 (by norm_num) (by norm_num)
  exact q9 hn hS P43 (by norm_num) (by norm_num) D43 P6270769 (by norm_num) (by norm_num) D6270769 (by norm_num) P11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c6287 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 6287) = 8 * 6287) : False := by
  have P5 : Nat.Prime 5 := by norm_num
  have P19 : Nat.Prime 19 := by norm_num
  have P2269 : Nat.Prime 2269 := by norm_num
  have P603553 : Nat.Prime 603553 := by norm_num
  have D603553 : 603553 ∣ n := q10 hn ha (by norm_num) P603553 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D19 : 19 ∣ n := q8 hn hS P603553 (by norm_num) (by norm_num) D603553 P19 (by norm_num) (by norm_num)
  have D2269 : 2269 ∣ n := q8 hn hS P603553 (by norm_num) (by norm_num) D603553 P2269 (by norm_num) (by norm_num)
  exact q9 hn hS P19 (by norm_num) (by norm_num) D19 P2269 (by norm_num) (by norm_num) D2269 (by norm_num) P5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem c6311 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 6311) = 8 * 6311) : False := by
  have P7 : Nat.Prime 7 := by norm_num
  have P97 : Nat.Prime 97 := by norm_num
  have P201953 : Nat.Prime 201953 := by norm_num
  have D201953 : 201953 ∣ n := q10 hn ha (by norm_num) P201953 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have D97 : 97 ∣ n := q8 hn hS P201953 (by norm_num) (by norm_num) D201953 P97 (by norm_num) (by norm_num)
  exact qsq hn hS P97 (by norm_num) (by norm_num) D97 P7 (by norm_num) (by norm_num) (by norm_num)

end OMAH1C50

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R2_H4_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R2_H4_R1.H1
  refine ⟨0, fun n hn hS hk => ?_⟩
  exfalso
  obtain ⟨k, hk, ha⟩ := hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMAH1C50.c89 hn hS ha
  · exact OMAH1C50.c107 hn hS ha
  · exact OMAH1C50.c137 hn hS ha
  · exact OMAH1C50.c149 hn hS ha
  · exact OMAH1C50.c173 hn hS ha
  · exact OMAH1C50.c179 hn hS ha
  · exact OMAH1C50.c197 hn hS ha
  · exact OMAH1C50.c227 hn hS ha
  · exact OMAH1C50.c233 hn hS ha
  · exact OMAH1C50.c239 hn hS ha
  · exact OMAH1C50.c257 hn hS ha
  · exact OMAH1C50.c263 hn hS ha
  · exact OMAH1C50.c269 hn hS ha
  · exact OMAH1C50.c359 hn hS ha
  · exact OMAH1C50.c443 hn hS ha
  · exact OMAH1C50.c449 hn hS ha
  · exact OMAH1C50.c479 hn hS ha
  · exact OMAH1C50.c503 hn hS ha
  · exact OMAH1C50.c587 hn hS ha
  · exact OMAH1C50.c701 hn hS ha
  · exact OMAH1C50.c719 hn hS ha
  · exact OMAH1C50.c821 hn hS ha
  · exact OMAH1C50.c839 hn hS ha
  · exact OMAH1C50.c857 hn hS ha
  · exact OMAH1C50.c863 hn hS ha
  · exact OMAH1C50.c881 hn hS ha
  · exact OMAH1C50.c971 hn hS ha
  · exact OMAH1C50.c1091 hn hS ha
  · exact OMAH1C50.c1499 hn hS ha
  · exact OMAH1C50.c1553 hn hS ha
  · exact OMAH1C50.c1667 hn hS ha
  · exact OMAH1C50.c1721 hn hS ha
  · exact OMAH1C50.c2099 hn hS ha
  · exact OMAH1C50.c2411 hn hS ha
  · exact OMAH1C50.c2699 hn hS ha
  · exact OMAH1C50.c2789 hn hS ha
  · exact OMAH1C50.c2819 hn hS ha
  · exact OMAH1C50.c3083 hn hS ha
  · exact OMAH1C50.c3203 hn hS ha
  · exact OMAH1C50.c3581 hn hS ha
  · exact OMAH1C50.c3989 hn hS ha
  · exact OMAH1C50.c4349 hn hS ha
  · exact OMAH1C50.c4799 hn hS ha
  · exact OMAH1C50.c5099 hn hS ha
  · exact OMAH1C50.c5309 hn hS ha
  · exact OMAH1C50.c5519 hn hS ha
  · exact OMAH1C50.c5897 hn hS ha
  · exact OMAH1C50.c6221 hn hS ha
  · exact OMAH1C50.c6287 hn hS ha
  · exact OMAH1C50.c6311 hn hS ha
