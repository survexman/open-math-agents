import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1
-- Credit: @survexman

/-!
Join `closed(…,71,6) → closed(…,55,6)`. A first new prime `q₁ ≥ 71` is the hypothesis, so
`q₁ ∈ {59, 61, 67}` and `n = D·q₁^a·p₁^e₁⋯p₅^e₅ < 10²¹` with `D = 3·5·13·19·23·31` and
`q₁ < p₁ < ⋯ < p₅`. The proper divisor `d = D·q₁^a·p₁^e₁⋯p₄^e₄` is deficient, which gives
`5160960·(q₁+1)·∏(pᵢ+1) < 5283330·q₁·∏pᵢ` (`i ≤ 4`). With `Π = p₁p₂p₃p₄` and `e₃` the sum of the
triple products, AM-GM (`e₃⁴ ≥ 256·Π³`) forces `Π` large, while `Π⁵ ≤ (Π·p₅)⁴ ≤ M⁴` with
`M = 10²¹/(D·q₁)` bounds it; the two clash for each `q₁`. No weirdness and no search is needed.
-/

namespace E470K2

private def sigmaPE_u2 (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE_u2 p e + p ^ (e + 1)
private lemma sigmaPE_eq_sum_u2 (p e : ℕ) :
    sigmaPE_u2 p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE_u2]
  | succ e ih => rw [sigmaPE_u2, Finset.sum_range_succ, ih]
private lemma sigmaPE_ge_pow_u2 (p e : ℕ) : p ^ e ≤ sigmaPE_u2 p e := by
  cases e with
  | zero => simp [sigmaPE_u2]
  | succ e => simp only [sigmaPE_u2]; exact Nat.le_add_left _ _
private lemma sum_divisors_prime_pow_eq_sigmaPE_u2 {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE_u2 p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum_u2]
private lemma sum_divisors_mul_coprime_u2 {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1
private lemma coprime_prod_prime_pow_u2 {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, e) => q ^ e).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop_hd.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
private lemma sum_divisors_eq_prod_sigmaPE_u2 : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE_u2 p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow_u2 hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime_u2 hcop, sum_divisors_prime_pow_eq_sigmaPE_u2 hp e,
      sum_divisors_eq_prod_sigmaPE_u2 tl htl_primes hpw'.2]

private lemma sPE_mulQ (p e : ℕ) (he : 0 < e) : (p + 1) * p ^ e ≤ p * sigmaPE_u2 p e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have h := sigmaPE_ge_pow_u2 p k
  simp only [sigmaPE_u2]
  have : p * p ^ k = p ^ (k + 1) := by rw [pow_succ']
  nlinarith

private lemma pow_ge_self' {p e : ℕ} (hp : 0 < p) (he : 0 < e) : p ≤ p ^ e := by
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ e := Nat.pow_le_pow_right hp he

/-- AM-GM for four naturals, in polynomial form. -/
private lemma amgm4 (a b c d : ℕ) : 256 * (a * b * c * d) ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  have h2 : 4 * (c * d) ≤ (c + d) ^ 2 := by nlinarith [sq_nonneg ((c : ℤ) - d)]
  have h3 : 4 * ((a + b) * (c + d)) ≤ (a + b + c + d) ^ 2 := by
    nlinarith [sq_nonneg (((a : ℤ) + b) - (c + d))]
  calc 256 * (a * b * c * d) = 16 * ((4 * (a * b)) * (4 * (c * d))) := by ring
    _ ≤ 16 * ((a + b) ^ 2 * (c + d) ^ 2) := by gcongr
    _ = (4 * ((a + b) * (c + d))) ^ 2 := by ring
    _ ≤ ((a + b + c + d) ^ 2) ^ 2 := by gcongr
    _ = (a + b + c + d) ^ 4 := by ring

private lemma foldr_facts : ∀ (ys : List (ℕ × ℕ)) (c : ℕ),
    ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) c →
    ∀ y ∈ ys, c ≤ y.1 ∧ 0 < y.2
  | [], _, _ => by simp
  | (q, a) :: t, c, h => by
    simp only [List.foldr_cons] at h
    obtain ⟨hc, _, _, _, ha, hr⟩ := h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hc, ha⟩
    · have h2 := foldr_facts t (q + 2) hr y hy
      exact ⟨by omega, h2.2⟩

/-- The arithmetic core: four primes cannot be both this small in product and this sparse. -/
private lemma key (A B M p1 p2 p3 p4 p5 : ℕ) (h1 : 0 < p1) (h12 : p1 < p2) (h23 : p2 < p3)
    (h34 : p3 < p4) (h45 : p4 < p5)
    (hsize : p1 * p2 * p3 * p4 * p5 ≤ M)
    (hineq : A * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) < B * (p1 * p2 * p3 * p4))
    (hnum : (B - A) ^ 20 * M ^ 4 ≤ (256 * A ^ 4) ^ 5) : False := by
  set P := p1 * p2 * p3 * p4 with hP
  set e3 := p2 * p3 * p4 + p1 * p3 * p4 + p1 * p2 * p4 + p1 * p2 * p3 with he3
  have hexp : P + e3 ≤ (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
    rw [hP, he3]; ring_nf; omega
  have hA0 : A * P + A * e3 < B * P := by
    calc A * P + A * e3 = A * (P + e3) := by ring
      _ ≤ A * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) := Nat.mul_le_mul_left _ hexp
      _ < B * P := hineq
  have hA : A * e3 < (B - A) * P := by
    rw [Nat.sub_mul]; omega
  have hg : 256 * (P ^ 3) ≤ e3 ^ 4 := by
    have := amgm4 (p2 * p3 * p4) (p1 * p3 * p4) (p1 * p2 * p4) (p1 * p2 * p3)
    calc 256 * P ^ 3 = 256 * ((p2 * p3 * p4) * (p1 * p3 * p4) * (p1 * p2 * p4) * (p1 * p2 * p3)) := by
          rw [hP]; ring
      _ ≤ _ := this
  have hB : (A * e3) ^ 4 < ((B - A) * P) ^ 4 :=
    Nat.pow_lt_pow_left hA (by norm_num : (4 : ℕ) ≠ 0)
  have hC : (256 * A ^ 4) * P ^ 3 < ((B - A) ^ 4 * P) * P ^ 3 := by
    calc (256 * A ^ 4) * P ^ 3 = A ^ 4 * (256 * P ^ 3) := by ring
      _ ≤ A ^ 4 * e3 ^ 4 := Nat.mul_le_mul_left _ hg
      _ = (A * e3) ^ 4 := by ring
      _ < ((B - A) * P) ^ 4 := hB
      _ = _ := by ring
  have hD : 256 * A ^ 4 < (B - A) ^ 4 * P := Nat.lt_of_mul_lt_mul_right hC
  have hP5 : P ≤ p5 ^ 4 := by
    calc P = p1 * p2 * p3 * p4 := rfl
      _ ≤ p5 * p5 * p5 * p5 := by gcongr <;> omega
      _ = p5 ^ 4 := by ring
  have hS : P * p5 ≤ M := by
    have : p1 * p2 * p3 * p4 * p5 = P * p5 := by rw [hP]
    rw [this] at hsize; exact hsize
  have hE : P ^ 5 ≤ M ^ 4 := by
    calc P ^ 5 = P ^ 4 * P := by ring
      _ ≤ P ^ 4 * p5 ^ 4 := Nat.mul_le_mul_left _ hP5
      _ = (P * p5) ^ 4 := by ring
      _ ≤ M ^ 4 := Nat.pow_le_pow_left hS 4
  have hF : (256 * A ^ 4) ^ 5 < (B - A) ^ 20 * M ^ 4 :=
    calc (256 * A ^ 4) ^ 5 < ((B - A) ^ 4 * P) ^ 5 :=
          Nat.pow_lt_pow_left hD (by norm_num : (5 : ℕ) ≠ 0)
      _ = (B - A) ^ 20 * P ^ 5 := by ring
      _ ≤ (B - A) ^ 20 * M ^ 4 := Nat.mul_le_mul_left _ hE
  omega

/-- The case of a first new prime `q` below the hypothesis bound: deficiency of the proper
divisor that drops `p₅^e₅`, plus the size bound. -/
private theorem caseQ (q a : ℕ) (hqp : q.Prime) (hq31 : 31 < q) (ha : 0 < a)
    (p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 : ℕ)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (f1 : 0 < e1) (f2 : 0 < e2) (f3 : 0 < e3) (f4 : 0 < e4) (f5 : 0 < e5)
    (h1 : q < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (n : ℕ) (hn : n = 2641665 * (q ^ a * (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * (p4 ^ e4 * p5 ^ e5))))))
    (hlt : n < 10 ^ 21) (hD : ∀ d ∈ n.properDivisors, d.Deficient) :
    5160960 * (q + 1) * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) <
      5283330 * q * (p1 * p2 * p3 * p4) ∧
    2641665 * q * (p1 * p2 * p3 * p4 * p5) < 10 ^ 21 := by
  have hq0 : 0 < q := hqp.pos
  set Y := q ^ a * (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * p4 ^ e4))) with hY
  have g0 := pow_ge_self' (p := q) hq0 ha
  have g1 := pow_ge_self' (p := p1) (by omega) f1
  have g2 := pow_ge_self' (p := p2) (by omega) f2
  have g3 := pow_ge_self' (p := p3) (by omega) f3
  have g4 := pow_ge_self' (p := p4) (by omega) f4
  have g5 := pow_ge_self' (p := p5) (by omega) f5
  have hYpos : 0 < Y := by
    rw [hY]
    exact Nat.mul_pos (pow_pos hq0 a) (Nat.mul_pos (pow_pos (by omega) e1)
      (Nat.mul_pos (pow_pos (by omega) e2) (Nat.mul_pos (pow_pos (by omega) e3) (pow_pos (by omega) e4))))
  have hn' : n = (2641665 * Y) * p5 ^ e5 := by rw [hn, hY]; ring
  have hdmem : 2641665 * Y ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p5 ^ e5, hn'⟩, ?_⟩
    rw [hn']
    have : 2 ≤ p5 ^ e5 := by omega
    have : 0 < 2641665 * Y := Nat.mul_pos (by norm_num) hYpos
    nlinarith
  have hdef := hD _ hdmem
  have hsig := sum_divisors_eq_prod_sigmaPE_u2
    [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (q, a), (p1, e1), (p2, e2), (p3, e3),
      (p4, e4)]
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | assumption | norm_num)
    (by
      simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
        implies_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> norm_num <;> omega)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    pow_one] at hsig
  have e3' : sigmaPE_u2 3 1 = 4 := by decide
  have e5' : sigmaPE_u2 5 1 = 6 := by decide
  have e13 : sigmaPE_u2 13 1 = 14 := by decide
  have e19 : sigmaPE_u2 19 1 = 20 := by decide
  have e23 : sigmaPE_u2 23 1 = 24 := by decide
  have e31 : sigmaPE_u2 31 1 = 32 := by decide
  rw [e3', e5', e13, e19, e23, e31] at hsig
  have hdY : 3 * (5 * (13 * (19 * (23 * (31 * (q ^ a * (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 *
      p4 ^ e4))))))))) = 2641665 * Y := by rw [hY]; ring
  rw [hdY] at hsig
  set X := sigmaPE_u2 q a * (sigmaPE_u2 p1 e1 * (sigmaPE_u2 p2 e2 * (sigmaPE_u2 p3 e3 *
    sigmaPE_u2 p4 e4))) with hX
  have hsig' : ∑ i ∈ (2641665 * Y).divisors, i = 5160960 * X := by
    rw [hsig, hX]; ring
  have hdefX : 5160960 * X < 2 * (2641665 * Y) := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 2641665 * Y)
    unfold Nat.Deficient at hdef
    omega
  have r0 := sPE_mulQ q a ha
  have r1 := sPE_mulQ p1 e1 f1
  have r2 := sPE_mulQ p2 e2 f2
  have r3 := sPE_mulQ p3 e3 f3
  have r4 := sPE_mulQ p4 e4 f4
  have hR : ((q + 1) * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1))) * Y ≤
      (q * (p1 * p2 * p3 * p4)) * X := by
    calc ((q + 1) * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1))) * Y
        = ((q + 1) * q ^ a) * (((p1 + 1) * p1 ^ e1) * (((p2 + 1) * p2 ^ e2) *
            (((p3 + 1) * p3 ^ e3) * ((p4 + 1) * p4 ^ e4)))) := by rw [hY]; ring
      _ ≤ (q * sigmaPE_u2 q a) * ((p1 * sigmaPE_u2 p1 e1) * ((p2 * sigmaPE_u2 p2 e2) *
            ((p3 * sigmaPE_u2 p3 e3) * (p4 * sigmaPE_u2 p4 e4)))) := by gcongr
      _ = _ := by rw [hX]; ring
  refine ⟨?_, ?_⟩
  · have hpos : 0 < q * (p1 * p2 * p3 * p4) :=
      Nat.mul_pos hq0 (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega))
    have hc : (5160960 * (q + 1) * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1))) * Y <
        (5283330 * q * (p1 * p2 * p3 * p4)) * Y := by
      calc (5160960 * (q + 1) * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1))) * Y
          = 5160960 * (((q + 1) * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1))) * Y) := by ring
        _ ≤ 5160960 * ((q * (p1 * p2 * p3 * p4)) * X) := Nat.mul_le_mul_left _ hR
        _ = (q * (p1 * p2 * p3 * p4)) * (5160960 * X) := by ring
        _ < (q * (p1 * p2 * p3 * p4)) * (2 * (2641665 * Y)) :=
            Nat.mul_lt_mul_of_pos_left hdefX hpos
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_right hc
  · have : q * (p1 * (p2 * (p3 * (p4 * p5)))) ≤
        q ^ a * (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * (p4 ^ e4 * p5 ^ e5)))) := by gcongr
    have e : 2641665 * q * (p1 * p2 * p3 * p4 * p5) =
        2641665 * (q * (p1 * (p2 * (p3 * (p4 * p5))))) := by ring
    rw [e]
    rw [hn] at hlt
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ this) hlt

theorem core : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h71 xs ys ⟨hxs0, hys, hlen⟩ ⟨hpr, hpw⟩ n hlt hW hD
  rcases ys with _ | ⟨⟨q, a⟩, ys'⟩
  · simp at hlen
  simp only [List.foldr_cons] at hys
  obtain ⟨hq55, hq2, hqp, hqodd, ha, hrest⟩ := hys
  by_cases hq71 : 71 ≤ q
  · exact h71 xs ((q, a) :: ys') ⟨hxs0, ⟨hq71, hq2, hqp, hqodd, ha, hrest⟩, hlen⟩ ⟨hpr, hpw⟩
      hlt hW hD
  rcases List.forall₂_cons_left_iff.mp hxs0 with ⟨⟨p0, e0⟩, xs1, hs0, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p1, e1⟩, xs2, hs1, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p2, e2⟩, xs3, hs2, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p3, e3⟩, xs4, hs3, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨p4, e4⟩, xs5, hs4, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨p5, e5⟩, xs6, hs5, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases hs0 with ⟨_, rfl, _, he0⟩
  obtain rfl : e0 = 1 := (he0 rfl).symm
  rcases hs1 with ⟨_, rfl, _, he1⟩
  obtain rfl : e1 = 1 := (he1 rfl).symm
  rcases hs2 with ⟨_, rfl, _, he2⟩
  obtain rfl : e2 = 1 := (he2 rfl).symm
  rcases hs3 with ⟨_, rfl, _, he3⟩
  obtain rfl : e3 = 1 := (he3 rfl).symm
  rcases hs4 with ⟨_, rfl, _, he4⟩
  obtain rfl : e4 = 1 := (he4 rfl).symm
  rcases hs5 with ⟨_, rfl, _, he5⟩
  obtain rfl : e5 = 1 := (he5 rfl).symm
  have hfacts := foldr_facts ys' (q + 2) hrest
  have hpw' : ys'.Pairwise (fun x y => x.1 < y.1) :=
    (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).2
  have hlen' : ys'.length = 5 := by simpa using hlen
  have hprs : ∀ y ∈ ys', y.1.Prime := fun y hy =>
    hpr y (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
  obtain ⟨y1, y2, y3, y4, y5, rfl⟩ : ∃ y1 y2 y3 y4 y5 : ℕ × ℕ, ys' = [y1, y2, y3, y4, y5] := by
    match ys', hlen' with
    | [y1, y2, y3, y4, y5], _ => exact ⟨y1, y2, y3, y4, y5, rfl⟩
  obtain ⟨r1, f1⟩ := y1
  obtain ⟨r2, f2⟩ := y2
  obtain ⟨r3, f3⟩ := y3
  obtain ⟨r4, f4⟩ := y4
  obtain ⟨r5, f5⟩ := y5
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hfacts hprs
  simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
    implies_true] at hpw'
  obtain ⟨⟨k1, g1⟩, ⟨k2, g2⟩, ⟨k3, g3⟩, ⟨k4, g4⟩, ⟨k5, g5⟩⟩ := hfacts
  obtain ⟨q1, q2, q3, q4, q5⟩ := hprs
  obtain ⟨⟨l12, -, -, -⟩, ⟨l23, -, -⟩, ⟨l34, -⟩, l45⟩ := hpw'
  obtain ⟨hi, hs⟩ := caseQ q a hqp (by omega) ha r1 f1 r2 f2 r3 f3 r4 f4 r5 f5 q1 q2 q3 q4
    g1 g2 g3 g4 g5 (by omega) l12 l23 l34 l45 n (by
      simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, pow_one]
      ring) hlt hD
  have hq : q = 59 ∨ q = 61 ∨ q = 67 := by
    interval_cases q <;> first | (left; rfl) | (right; left; rfl) | (right; right; rfl) |
      exact absurd hqp (by norm_num)
  rcases hq with rfl | rfl | rfl
  · exact key _ _ 6416087029344 r1 r2 r3 r4 r5 (by omega) l12 l23 l34 l45 (by omega) hi
      (by norm_num)
  · exact key _ _ 6205723520185 r1 r2 r3 r4 r5 (by omega) l12 l23 l34 l45 (by omega) hi
      (by norm_num)
  · exact key _ _ 5649987085542 r1 r2 r3 r4 r5 (by omega) l12 l23 l34 l45 (by omega) hi
      (by norm_num)

end E470K2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := E470K2.core
