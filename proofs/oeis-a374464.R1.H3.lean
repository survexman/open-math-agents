import OMAReductions.R_oeis_a374464_R1

-- Step oeis-a374464.R1.H3: hypothesis H3 of reduction oeis-a374464.R1
-- Credit: @survexman
-- H3 := ∀ q a : ℕ, q.Prime → Odd q → 2 ≤ a →     ∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ ArithmeticFunction.sigma 1 (q ^ a) ∧ a + 2 ≤ r
-- Zsigmondy for an odd base q >= 3, adapted from the base-2 argument in proofs/Erdos977.erdos_977.variants.schinzel.lean (credit @sebastianbachmaier).

open Polynomial

namespace OMAZq

lemma P_lemma (a : ℤ) (ha : 2 ≤ |a|) (m q : ℕ) (hm : 0 < m) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqm : q ∣ m) (hqd : (q : ℤ) ∣ eval a (cyclotomic m ℤ)) :
    (∀ t, t.Prime → t ∣ m → t ≤ q) ∧ ¬ ((q : ℤ) ^ 2 ∣ eval a (cyclotomic m ℤ)) := by
  have := Fact.mk hq
  obtain ⟨s, m', hm'q, hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' q hq.one_lt.ne'
  have hm'0 : m' ≠ 0 := by grind
  have : NeZero (m' : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hm'q⟩
  have hroot : IsRoot (cyclotomic (q ^ s * m') (ZMod q)) (a : ZMod q) := by
    rw [IsRoot.def, ← hmeq]
    have := cyclotomic.eval_apply a m (Int.castRingHom (ZMod q))
    simp only [eq_intCast] at this
    rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hqd
  have hprim : IsPrimitiveRoot (a : ZMod q) m' :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).1 hroot
  have ha0 : (a : ZMod q) ≠ 0 := hprim.ne_zero hm'0
  have hdvd : m' ∣ q - 1 := by grind [hprim.eq_orderOf, ZMod.orderOf_dvd_card_sub_one]
  have hm'le : m' ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
  refine ⟨fun t ht htm => ?_, ?_⟩
  · rw [hmeq] at htm
    rcases (Nat.Prime.dvd_mul ht).1 htm with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq ht hq).1 (ht.dvd_of_dvd_pow h))
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm'0) h; omega
  · have hs : s ≠ 0 := by
      rintro rfl; simp at hmeq; exact hm'q (hmeq ▸ hqm)
    have hmd : m = (q ^ (s - 1) * m') * q := by
      rw [hmeq]
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
      simp [pow_succ]; ring
    have hdpos : 0 < q ^ (s - 1) * m' := by
      have := hq.pos; positivity
    have hb1 : (q : ℤ) ∣ a ^ (q ^ (s - 1) * m') - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
    obtain ⟨c, hc⟩ := hb1
    have hbne : a ^ (q ^ (s - 1) * m') - 1 ≠ 0 := by
      intro h0
      have h2 : |a ^ (q ^ (s - 1) * m')| = |a| ^ (q ^ (s - 1) * m') := abs_pow _ _
      have h3 : (2:ℤ) ≤ |a| ^ (q ^ (s - 1) * m') :=
        le_trans ha (le_self_pow₀ (by linarith) hdpos.ne')
      rw [show a ^ (q ^ (s - 1) * m') = 1 by linarith] at h2
      simp at h2; linarith
    have hdiv : (a ^ (q ^ (s - 1) * m') - 1) * eval a (cyclotomic m ℤ) ∣
        (a ^ (q ^ (s - 1) * m')) ^ q - 1 := by
      have hmem : q ^ (s - 1) * m' ∈ m.properDivisors := by
        rw [Nat.mem_properDivisors]; refine ⟨⟨q, hmd⟩, ?_⟩
        rw [hmd]; have := hq.two_le
        nlinarith
      have := eval_dvd (x := a) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
      rw [← pow_mul, ← hmd]
      simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_one] using this
    have hS : eval a (cyclotomic m ℤ) ∣ ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
      have hgeom : (a ^ (q ^ (s - 1) * m')) ^ q - 1 = (a ^ (q ^ (s - 1) * m') - 1) *
          ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
        rw [← geom_sum_mul]; ring
      rw [hgeom] at hdiv
      exact (mul_dvd_mul_iff_left hbne).1 hdiv
    have key := odd_sq_dvd_geom_sum₂_sub (R := ℤ) 1 c (hq.odd_of_ne_two hq2)
    simp only [one_pow, mul_one] at key
    rw [show (1:ℤ) + q * c = a ^ (q ^ (s - 1) * m') by linarith] at key
    intro hsq
    have h3 : (q:ℤ) ^ 2 ∣ (q : ℤ) := by
      have := (dvd_sub (hsq.trans hS) key)
      simpa using this
    have h4 : q ^ 2 ∣ q := by exact_mod_cast h3
    have := Nat.le_of_dvd hq.pos h4
    have := hq.two_le
    nlinarith

lemma le_of_prime_factors (N n e : ℕ) (hN : 1 < N) (hn : 0 < n)
    (h : ∀ q, q.Prime → q ∣ N → q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧ N.factorization q ≤ e) :
    ∃ t, t.Prime ∧ t ∣ n ∧ N ≤ t ^ e := by
  obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd hN.ne'
  obtain ⟨hqn, hqmax, hqe⟩ := h q hq hqN
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ N → d = q := by grind
  have hNe := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) huniq
  have hf : N.factorization q = N.primeFactorsList.length := by
    conv_lhs => rw [hNe]
    simp [hq.factorization_pow]
  refine ⟨q, hq, hqn, ?_⟩
  rw [hNe, ← hf]
  exact Nat.pow_le_pow_right hq.pos hqe

lemma two_pow_ge (p : ℕ) : p < 2 ^ p := Nat.lt_two_pow_self

/-- The power-of-two case. -/
lemma zsig_two_pow (q k : ℕ) (hq : Odd q) (hq3 : 3 ≤ q) (hk : 2 ≤ k) :
    ∃ r, r.Prime ∧ orderOf (q : ZMod r) = 2 ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  set m := q ^ 2 ^ (j + 1) with hm
  have hmodd : Odd m := hq.pow
  have hm4 : m % 4 = 1 := by
    have : m = (q ^ 2 ^ j) ^ 2 := by rw [hm, ← pow_mul, pow_succ]
    obtain ⟨x, hx⟩ : Odd (q ^ 2 ^ j) := hq.pow
    rw [this, hx]; ring_nf; omega
  have hm9 : 9 ≤ m := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq3 2
      _ ≤ q ^ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega)
          (by have := Nat.one_lt_two_pow (n := j + 1) (by omega); omega)
  -- odd part of m + 1
  obtain ⟨u, hu⟩ : 2 ∣ m + 1 := by omega
  have hu1 : u ≠ 1 := by omega
  obtain ⟨r, hr, hru⟩ := Nat.exists_prime_and_dvd hu1
  have hr2 : r ≠ 2 := by
    rintro rfl
    obtain ⟨v, hv⟩ := hru
    omega
  have := Fact.mk hr
  refine ⟨r, hr, ?_⟩
  have hdiv : r ∣ m + 1 := hu ▸ Dvd.dvd.mul_left hru 2
  have hneg : (q : ZMod r) ^ 2 ^ (j + 1) = -1 := by
    have : ((m + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdiv
    push_cast [hm] at this
    linear_combination this
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime_pow
  · rw [hneg]
    intro h
    have : (2 : ZMod r) = 0 := by linear_combination -h
    have h2 : ((2 : ℕ) : ZMod r) = 0 := by exact_mod_cast this
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h2
    exact hr2 this
  · rw [pow_succ, pow_mul, hneg]; norm_num

lemma zsig (q n : ℕ) (hq : Odd q) (hq3 : 3 ≤ q) (hn : 3 ≤ n) :
    ∃ r, r.Prime ∧ orderOf (q : ZMod r) = n := by
  by_cases h2 : ∃ k, n = 2 ^ k
  · obtain ⟨k, rfl⟩ := h2
    have hk : 2 ≤ k := by
      by_contra hk
      interval_cases k <;> simp at hn
    exact zsig_two_pow q k hq hq3 hk
  push Not at h2
  set N := (eval (q:ℤ) (cyclotomic n ℤ)).natAbs with hNdef
  have hNlb := sub_one_pow_totient_lt_natAbs_cyclotomic_eval (n := n) (q := q) (by omega)
    (by omega)
  have hN1 : 1 < N := by
    have := Nat.one_le_pow (Nat.totient n) (q - 1) (by omega)
    omega
  -- N is odd
  have hodd : ¬ (2:ℤ) ∣ eval (q:ℤ) (cyclotomic n ℤ) := by
    have h := sub_dvd_eval_sub (q:ℤ) 1 (cyclotomic n ℤ)
    have h2q : (2:ℤ) ∣ (q:ℤ) - 1 := by
      obtain ⟨x, hx⟩ := hq
      exact ⟨x, by rw [hx]; push_cast; ring⟩
    have h1 : ¬ (2:ℤ) ∣ eval 1 (cyclotomic n ℤ) := by
      by_cases hpp : ∃ p k, p.Prime ∧ p ^ k = n
      · obtain ⟨p, k, hp, hpk⟩ := hpp
        have := Fact.mk hp
        have hk : k ≠ 0 := by rintro rfl; simp at hpk; omega
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        rw [← hpk, eval_one_cyclotomic_prime_pow]
        have hp2 : p ≠ 2 := by rintro rfl; exact h2 _ hpk.symm
        have := hp.odd_of_ne_two hp2
        intro hd
        have : (2:ℕ) ∣ p := by exact_mod_cast hd
        exact (Nat.not_even_iff_odd.2 (hp.odd_of_ne_two hp2)) (even_iff_two_dvd.2 this)
      · push Not at hpp
        rw [eval_one_cyclotomic_not_prime_pow (fun hp k => hpp _ k hp)]
        norm_num
    intro hd
    exact h1 (by have := dvd_sub hd (h2q.trans h); simpa using this)
  by_contra hcon
  push Not at hcon
  have hall : ∀ t, t.Prime → t ∣ N → t ∣ n := by
    intro t ht htN
    by_contra htn
    apply hcon t ht
    have := Fact.mk ht
    have : NeZero (n : ZMod t) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact htn⟩
    have hroot : IsRoot (cyclotomic n (ZMod t)) (q : ZMod t) := by
      rw [IsRoot.def]
      have := cyclotomic.eval_apply (q:ℤ) n (Int.castRingHom (ZMod t))
      simp only [eq_intCast, Int.cast_natCast] at this
      rw [this, ← Int.cast_natCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natCast_dvd.2 htN
    exact ((isRoot_cyclotomic_iff).1 hroot).eq_orderOf.symm
  have hP : ∀ t, t.Prime → t ∣ N →
      t ∣ n ∧ (∀ s, s.Prime → s ∣ n → s ≤ t) ∧ N.factorization t ≤ 1 := by
    intro t ht htN
    have htn := hall t ht htN
    have htΦ : (t:ℤ) ∣ eval (q:ℤ) (cyclotomic n ℤ) := Int.natCast_dvd.2 htN
    have ht2 : t ≠ 2 := by rintro rfl; exact hodd htΦ
    obtain ⟨h1, h2⟩ := P_lemma q (by rw [Nat.abs_cast]; exact_mod_cast (by omega : 2 ≤ q))
      n t (by omega) ht ht2 htn htΦ
    refine ⟨htn, h1, ?_⟩
    by_contra hf
    push Not at hf
    apply h2
    have : t ^ 2 ∣ N := (ht.pow_dvd_iff_le_factorization (by omega)).2 hf
    exact Int.natCast_dvd.2 (by exact_mod_cast this)
  obtain ⟨P, hPp, hPn, hle⟩ := le_of_prime_factors _ n 1 hN1 (by omega) hP
  rw [pow_one] at hle
  have htot : P - 1 ≤ Nat.totient n := by
    have := Nat.totient_dvd_of_dvd hPn
    rw [Nat.totient_prime hPp] at this
    exact Nat.le_of_dvd (Nat.totient_pos.2 (by omega)) this
  have h2le : 2 ^ (P - 1) ≤ (q - 1) ^ Nat.totient n :=
    calc 2 ^ (P - 1) ≤ 2 ^ Nat.totient n := Nat.pow_le_pow_right (by omega) htot
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have hP2 : P ≤ 2 ^ (P - 1) := by
    have := hPp.two_le
    have := Nat.lt_two_pow_self (n := P - 1)
    omega
  omega

theorem H3 : ∀ q a : ℕ, q.Prime → Odd q → 2 ≤ a →
    ∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ ArithmeticFunction.sigma 1 (q ^ a) ∧ a + 2 ≤ r := by
  intro q a hq hqo ha
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    rcases (by omega : q = 2 ∨ 3 ≤ q) with h | h
    · subst h; exact absurd hqo (by decide)
    · exact h
  obtain ⟨r, hr, hord⟩ := zsig q (a + 1) hqo hq3 (by omega)
  have := Fact.mk hr
  have hx0 : (q : ZMod r) ≠ 0 := by
    intro h; rw [h, orderOf_eq_zero_iff'.2] at hord
    · omega
    · intro n hn h'; rw [zero_pow hn.ne'] at h'; exact zero_ne_one h'
  have hdvd : a + 1 ∣ r - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hx0
  have hrle : a + 2 ≤ r := by
    have := Nat.le_of_dvd (by have := hr.two_le; omega) hdvd
    omega
  refine ⟨r, hr, hr.odd_of_ne_two (by omega), ?_, hrle⟩
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hq, ← ZMod.natCast_eq_zero_iff]
  push_cast
  have hx1 : (q : ZMod r) ≠ 1 := by
    intro h; rw [h, orderOf_one] at hord; omega
  have hpow : (q : ZMod r) ^ (a + 1) = 1 := hord ▸ pow_orderOf_eq_one _
  rw [geom_sum_eq hx1, hpow, sub_self, zero_div]

end OMAZq

theorem OMA.solution : OMA.R_oeis_a374464_R1.H3 := OMAZq.H3
