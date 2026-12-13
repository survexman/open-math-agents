import OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R2_H2_R1
import Mathlib.Tactic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting

/-!
The exact 352 strict prime ranks in this file certify the original 850-step
forward bounds for slopes 16 and 17. The segmented sieve and popcount are
due to @tushargupta-hy. @tharunekam certified all query ranks and both
trajectories for @Wrosoly's reduction of the counterexample found by
Khai-Hoan Nguyen-Dang to Zhi-Wei Sun's conjecture.
-/

/-!
# Certified lower trajectories for the four smallest forward slopes

The forward map and the 850-step target are @Wrosoly's reduction of the
counterexample of Khai-Hoan Nguyen-Dang to Zhi-Wei Sun's conjecture.
-/

namespace W854.Forward

/-- The forward map in the upstream statement. -/
def step (k a : ℕ) : ℕ :=
  max a (min 1748116320732 (Nat.primeCounting' (k * (a + 1322164) - 20868473) + 1))

theorem step_mono (k : ℕ) : Monotone (step k) := by
  intro a b hab
  apply max_le_max hab
  apply min_le_min_left
  exact Nat.succ_le_succ (Nat.monotone_primeCounting'
    (Nat.sub_le_sub_right (Nat.mul_le_mul_left k (Nat.add_le_add_right hab 1322164)) 20868473))

theorem step_grows (k a : ℕ) : a ≤ step k a := le_max_left _ _

theorem rank_step {k a b : ℕ} (cap : b ≤ 1748116320732)
    (rank : b ≤ Nat.primeCounting' (k * (a + 1322164) - 20868473) + 1) :
    b ≤ step k a := (le_min cap rank).trans (le_max_right _ _)

/-- Successive lower bounds for the values of a monotone forward iteration. -/
def Valid (k : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | a, b :: tail => b ≤ step k a ∧ Valid k b tail

/-- The last lower bound in a certificate, including the empty one. -/
def lastFrom : ℕ → List ℕ → ℕ
  | a, [] => a
  | _, b :: tail => lastFrom b tail

theorem follow (k : ℕ) (values : List ℕ) {a start : ℕ} (lower : a ≤ start)
    (valid : Valid k a values) : lastFrom a values ≤ (step k)^[values.length] start := by
  induction values generalizing a start with
  | nil => exact lower
  | cons b tail ih =>
    obtain ⟨next, rest⟩ := valid
    simpa only [lastFrom, List.length_cons, Function.iterate_succ_apply] using
      ih (a := b) (start := step k start) (next.trans (step_mono k lower)) rest

theorem pad (k start n extra : ℕ) : (step k)^[n] start ≤ (step k)^[n+extra] start := by
  induction extra with
  | zero => exact le_rfl
  | succ extra ih =>
    rw [Nat.add_succ, Function.iterate_succ_apply']
    exact ih.trans (step_grows k _)

theorem certified {k target : ℕ} (values : List ℕ) (valid : Valid k 1 values)
    (length : values.length ≤ 850) (terminal : target ≤ lastFrom 1 values) :
    target ≤ (step k)^[850] 1 := by
  have h := pad k 1 values.length (850 - values.length)
  rw [Nat.add_sub_of_le length] at h
  exact terminal.trans ((follow k values (a := 1) (start := 1) le_rfl valid).trans h)

end W854.Forward

/-!
# Turn a finite list of prime-count lower bounds into an 850-step trajectory

The signed proof uses the strict prime-count convention of the original forward reduction.
-/

namespace W854.Forward

/-- Each consecutive pair contributes one required lower bound on a strict prime count. -/
def requirements (k : ℕ) : ℕ → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | a, b :: tail => (k * (a + 1322164) - 20868473, b - 1) :: requirements k b tail

/-- A pointwise lower bound supplied by a certified rank table. -/
def LowerRanks (pairs : List (ℕ × ℕ)) : Prop :=
  ∀ q ∈ pairs, q.2 ≤ Nat.primeCounting' q.1

/-- Conjunction form of the lower-rank table, suitable for assembling concrete kernel proofs. -/
def AllRanks : List (ℕ × ℕ) → Prop
  | [] => True
  | q :: tail => q.2 ≤ Nat.primeCounting' q.1 ∧ AllRanks tail

theorem allRanks_sound {pairs : List (ℕ × ℕ)} (checked : AllRanks pairs) : LowerRanks pairs := by
  induction pairs with
  | nil => simp [LowerRanks]
  | cons q tail ih =>
    intro row hr
    obtain rfl | hm := List.mem_cons.mp hr
    · exact checked.1
    · exact ih checked.2 row hm

theorem fromRanks (k : ℕ) (values : List ℕ) {a : ℕ}
    (bounded : values.all (fun b => decide (b ≤ 1748116320732)) = true)
    (counts : LowerRanks (requirements k a values)) : Valid k a values := by
  induction values generalizing a with
  | nil => trivial
  | cons b tail ih =>
    have cap : b ≤ 1748116320732 :=
      of_decide_eq_true (List.all_eq_true.mp bounded b (List.mem_cons_self ..))
    have sub : b - 1 ≤ Nat.primeCounting' (k * (a + 1322164) - 20868473) := by
      exact counts _ (List.mem_cons_self ..)
    refine ⟨rank_step cap (by omega), ih ?_ ?_⟩
    · apply List.all_eq_true.mpr
      intro j hj
      exact List.all_eq_true.mp bounded j (List.mem_cons_of_mem _ hj)
    · intro q hq
      exact counts q (List.mem_cons_of_mem _ hq)

theorem certifiedRanks {k target : ℕ} (values : List ℕ) (pairs : List (ℕ × ℕ))
    (shape : requirements k 1 values = pairs)
    (bounded : values.all (fun b => decide (b ≤ 1748116320732)) = true)
    (length : values.length ≤ 850) (terminal : target ≤ lastFrom 1 values)
    (counts : LowerRanks pairs) : target ≤ (step k)^[850] 1 := by
  rw [← shape] at counts
  exact certified values (fromRanks k values bounded counts) length terminal

end W854.Forward

-- Credit: @tharunekam computed the absolute prime-count certificates.
-- The segmented sieve and modular identities are due to @tushargupta-hy
-- (#167887, #168753, #188865). @VestigeClub supplied the endpoint reduction
-- for the counterexample found by Khai-Hoan Nguyen-Dang.

section
namespace H2Seg
def periodic (step : ℕ) : ℕ → ℕ
  | 0 => 1
  | depth + 1 =>
    let below := periodic step depth
    Nat.lor below (Nat.shiftLeft below (Nat.mul step (Nat.pow 2 depth)))
theorem testBit_periodic {step : ℕ} (hstep : 0 < step) (depth k : ℕ) :
    (periodic step depth).testBit k =
      decide (k < step * 2 ^ depth ∧ k % step = 0) := by
  induction depth generalizing k with
  | zero =>
    simp only [periodic, pow_zero, Nat.mul_one]
    have hone : (1 : ℕ).testBit k = decide (k = 0) := by
      simpa [eq_comm] using (Nat.testBit_two_pow (n := 0) (m := k))
    rw [hone]
    by_cases h : k < step
    · simp [h, Nat.mod_eq_of_lt h]
    · have hk : k ≠ 0 := by omega
      simp [h, hk]
  | succ depth ih =>
    let span := step * 2 ^ depth
    have hspan : span % step = 0 := by simp [span]
    have hdouble : step * 2 ^ (depth + 1) = span + span := by
      simp only [span, pow_succ, Nat.mul_two, Nat.mul_add]
    have hl : Nat.lor (periodic step depth) (Nat.shiftLeft (periodic step depth)
        (Nat.mul step (Nat.pow 2 depth))) =
        (periodic step depth) ||| ((periodic step depth) <<< (step * 2 ^ depth)) := rfl
    simp only [periodic]
    rw [hl]
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ih, hdouble]
    change
      (decide (k < span ∧ k % step = 0) ||
        (decide (span ≤ k) && decide (k - span < span ∧ (k - span) % step = 0))) =
        decide (k < span + span ∧ k % step = 0)
    by_cases hk : k < span
    · have hk' : ¬span ≤ k := by omega
      have hk'' : k < span + span := by omega
      simp [hk, hk', hk'']
    · have hle : span ≤ k := by omega
      have heq : (k - span) % step = k % step := by
        conv_rhs => rw [← Nat.sub_add_cancel hle]
        simp [Nat.add_mod, hspan]
      have hiff : (k - span < span) ↔ (k < span + span) := by omega
      simp [hk, hle, heq, hiff]
def cpat (p depth len : ℕ) : ℕ := Nat.xor (periodic p depth) (Nat.sub (Nat.pow 2 len) 1)
theorem testBit_cpat {p depth len k : ℕ} (hp : 0 < p) (hlen : len ≤ p * 2 ^ depth)
    (hk : k < len) : (cpat p depth len).testBit k = decide (¬ p ∣ k) := by
  have h : cpat p depth len = periodic p depth ^^^ (2 ^ len - 1) := rfl
  rw [h, Nat.testBit_xor, testBit_periodic hp, Nat.testBit_two_pow_sub_one]
  have hk2 : k < p * 2 ^ depth := lt_of_lt_of_le hk hlen
  by_cases hd : p ∣ k
  · simp [hk, hk2, hd, Nat.mod_eq_zero_of_dvd hd]
  · have : k % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    simp [hk, hk2, hd, this]
theorem dvd_odd_iff {p A j : ℕ} (hp : p % 2 = 1) :
    p ∣ 2 * (A + j) + 1 ↔ p ∣ j + (A + (p + 1) / 2) % p := by
  have hp1 : 0 < p := by omega
  have key : 2 * (j + (A + (p + 1) / 2)) = (2 * (A + j) + 1) + p := by omega
  have hcop : Nat.Coprime p 2 := by
    rw [Nat.coprime_comm, Nat.coprime_two_left]; exact Nat.odd_iff.mpr hp
  have h1 : p ∣ 2 * (A + j) + 1 ↔ p ∣ j + (A + (p + 1) / 2) := by
    constructor
    · intro h
      have : p ∣ 2 * (j + (A + (p + 1) / 2)) := by rw [key]; exact dvd_add h dvd_rfl
      exact hcop.dvd_of_dvd_mul_left this
    · intro h
      have : p ∣ 2 * (j + (A + (p + 1) / 2)) := dvd_mul_of_dvd_right h 2
      rw [key] at this
      exact (Nat.dvd_add_right dvd_rfl).mp (by simpa [add_comm] using this)
  rw [h1, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod,
    Nat.add_mod j ((A + (p + 1) / 2) % p), Nat.mod_mod]
def clr (A s p depth S : ℕ) : ℕ :=
  Nat.land s (Nat.shiftRight (cpat p depth (Nat.add S p)) (Nat.mod (Nat.add A (Nat.div (Nat.add p 1) 2)) p))
theorem testBit_clr {A s p depth S j : ℕ} (hp : p % 2 = 1) (hlen : S + p ≤ p * 2 ^ depth)
    (hj : j < S) :
    (clr A s p depth S).testBit j = (s.testBit j && decide (¬ p ∣ 2 * (A + j) + 1)) := by
  have hp1 : 0 < p := by omega
  have hr : (A + (p + 1) / 2) % p < p := Nat.mod_lt _ hp1
  have hc : clr A s p depth S = s &&& (cpat p depth (S + p) >>> ((A + (p + 1) / 2) % p)) := rfl
  rw [hc, Nat.testBit_and, Nat.testBit_shiftRight, testBit_cpat hp1 hlen (by omega)]
  have := (dvd_odd_iff (A := A) (j := j) hp)
  rw [add_comm j] at this
  simp only [this]
def sieveSeg (A S : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => sieveSeg A S t
      (Nat.land s (Nat.shiftRight e.2 (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1)))
def ValidPat (S : ℕ) (e : ℕ × ℕ) : Prop :=
  e.1 % 2 = 1 ∧ ∃ depth, S + e.1 ≤ e.1 * 2 ^ depth ∧ e.2 = cpat e.1 depth (S + e.1)
theorem testBit_sieveSeg {A S j : ℕ} (hj : j < S) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidPat S e) →
    ((sieveSeg A S L s).testBit j = true ↔
      (s.testBit j = true ∧ ∀ e ∈ L, ¬ e.1 ∣ 2 * (A + j) + 1)) := by
  intro L
  induction L with
  | nil => intro s _; simp [sieveSeg]
  | cons e t ih =>
    intro s hv
    obtain ⟨hodd, depth, hlen, hpat⟩ := hv e (by simp)
    have hstep : Nat.land s (Nat.shiftRight e.2 (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1))
        = clr A s e.1 depth S := by
      rw [hpat]; rfl
    simp only [sieveSeg]
    rw [hstep, ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he')),
      testBit_clr hodd hlen hj]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    tauto
end H2Seg
end

section
namespace H2Enum
noncomputable def enumAcc (d : ℕ) : ℕ → ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → List ℕ)
    (fun m off acc => Bool.rec (List.cons off acc) acc (Nat.beq m 0))
    (fun d ih m off acc => Bool.rec
      (ih (Nat.mod m (Nat.pow 2 (Nat.pow 2 d))) off
        (ih (Nat.shiftRight m (Nat.pow 2 d)) (Nat.add off (Nat.pow 2 d)) acc)) acc (Nat.beq m 0)) d
theorem beq_rec {α : Type} (m : ℕ) (a b : α) :
    Bool.rec (motive := fun _ => α) a b (Nat.beq m 0) = if m = 0 then b else a := by
  by_cases h : m = 0
  · subst h; rfl
  · have hb : Nat.beq m 0 = false := by
      cases h' : Nat.beq m 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h') h
    rw [hb, if_neg h]
theorem enumAcc_zero (m off : ℕ) (acc : List ℕ) :
    enumAcc 0 m off acc = if m = 0 then acc else off :: acc := beq_rec m _ _
theorem enumAcc_succ (d m off : ℕ) (acc : List ℕ) :
    enumAcc (d + 1) m off acc = if m = 0 then acc else
      enumAcc d (m % 2 ^ 2 ^ d) off (enumAcc d (m >>> 2 ^ d) (off + 2 ^ d) acc) :=
  beq_rec m _ _
theorem enumAcc_spec : ∀ (d m off : ℕ) (acc : List ℕ), m < 2 ^ 2 ^ d →
    ∀ i, i ∈ enumAcc d m off acc ↔ (off ≤ i ∧ m.testBit (i - off) = true) ∨ i ∈ acc := by
  intro d
  induction d with
  | zero =>
    intro m off acc hm i
    have hm1 : m = 0 ∨ m = 1 := by simp at hm; omega
    rw [enumAcc_zero]
    rcases hm1 with rfl | rfl
    · simp
    · simp only [one_ne_zero, if_false, List.mem_cons]
      constructor
      · rintro (h | h)
        · left; subst h; simp
        · right; exact h
      · rintro (⟨h1, h2⟩ | h)
        · left
          rcases Nat.eq_or_lt_of_le h1 with h | h
          · exact h.symm
          · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h2; omega
        · right; exact h
  | succ d ih =>
    intro m off acc hm i
    rw [enumAcc_succ]
    by_cases h0 : m = 0
    · subst h0; simp
    · rw [if_neg h0]
      have hpow : 2 ^ 2 ^ (d + 1) = 2 ^ 2 ^ d * 2 ^ 2 ^ d := by
        rw [pow_succ, pow_mul, sq]
      have hlo : m % 2 ^ 2 ^ d < 2 ^ 2 ^ d := Nat.mod_lt _ (by positivity)
      have hhi : m >>> 2 ^ d < 2 ^ 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hm)
      rw [ih _ _ _ hlo, ih _ _ _ hhi]
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      constructor
      · rintro (⟨h1, h2⟩ | (⟨h1, h2⟩ | h))
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          left; exact ⟨h1, h2.2⟩
        · left; refine ⟨by have := Nat.zero_le (2 ^ d); omega, ?_⟩
          have : 2 ^ d + (i - (off + 2 ^ d)) = i - off := by have := Nat.zero_le (2 ^ d); omega
          rw [this] at h2; exact h2
        · right; exact h
      · rintro (⟨h1, h2⟩ | h)
        · by_cases hlt : i - off < 2 ^ d
          · left; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, hlt, h2⟩
          · right; left
            refine ⟨by omega, ?_⟩
            have : 2 ^ d + (i - (off + 2 ^ d)) = i - off := by have := Nat.zero_le (2 ^ d); omega
            rw [this]; exact h2
        · right; right; exact h
theorem enumAcc_nodup : ∀ (d m off : ℕ) (acc : List ℕ), m < 2 ^ 2 ^ d → acc.Nodup →
    (∀ a ∈ acc, off + 2 ^ d ≤ a) → (enumAcc d m off acc).Nodup ∧
      ∀ a ∈ enumAcc d m off acc, off ≤ a := by
  intro d
  induction d with
  | zero =>
    intro m off acc hm hnd hacc
    rw [enumAcc_zero]
    split_ifs
    · exact ⟨hnd, fun a ha => by have := hacc a ha; omega⟩
    · refine ⟨List.nodup_cons.mpr ⟨fun h => by have := hacc off h; simp at this, hnd⟩, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with h | h
      · omega
      · have := hacc a h; omega
  | succ d ih =>
    intro m off acc hm hnd hacc
    rw [enumAcc_succ]
    split_ifs
    · exact ⟨hnd, fun a ha => le_trans (Nat.le_add_right _ _) (hacc a ha)⟩
    · have hpow : 2 ^ 2 ^ (d + 1) = 2 ^ 2 ^ d * 2 ^ 2 ^ d := by
        rw [pow_succ, pow_mul, sq]
      have hlo : m % 2 ^ 2 ^ d < 2 ^ 2 ^ d := Nat.mod_lt _ (by positivity)
      have hhi : m >>> 2 ^ d < 2 ^ 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hm)
      have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      obtain ⟨n1, b1⟩ := ih _ (off + 2 ^ d) acc hhi hnd
        (fun a ha => by have := hacc a ha; rw [h2] at this; linarith)
      obtain ⟨n2, b2⟩ := ih _ off _ hlo n1 b1
      exact ⟨n2, fun a ha => b2 a ha⟩
end H2Enum
end

section
open Finset
namespace H2Phi
def Φ (z k : ℕ) : ℕ := ((Icc 1 z).filter (fun n => ∀ m < k, 2 ≤ m → ¬ m ∣ n)).card
theorem phi_easy {z k : ℕ} (hk : 2 ≤ k) (hz : z < k ^ 2) (hkz : k ≤ z + 1) :
    Φ z k + Nat.primeCounting (k - 1) = 1 + Nat.primeCounting z := by
  have hset : (Icc 1 z).filter (fun n => ∀ m < k, 2 ≤ m → ¬ m ∣ n) =
      insert 1 ((Nat.primesLE z) \ (Nat.primesLE (k - 1))) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_insert, mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hn : n = 1
      · exact Or.inl hn
      · right
        have hmf := Nat.minFac_prime hn
        have hge : k ≤ n.minFac := by
          by_contra hlt
          exact h3 n.minFac (by omega) hmf.two_le (Nat.minFac_dvd n)
        have hprime : n.Prime := by
          by_contra hnp
          have := Nat.minFac_sq_le_self (by omega) hnp
          have : k ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge 2
          omega
        refine ⟨⟨h2, hprime⟩, fun h => ?_⟩
        have := Nat.minFac_le (show 0 < n by omega)
        rw [hprime.minFac_eq] at hge
        omega
    · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
      · subst h
        refine ⟨⟨le_rfl, by omega⟩, fun m hm h2m hdvd => ?_⟩
        have := Nat.le_of_dvd one_pos hdvd
        omega
      · have hkn : k ≤ n := by
          by_contra hlt
          exact h3 ⟨by omega, h2⟩
        refine ⟨⟨h2.one_lt.le, h1⟩, fun m hm h2m hdvd => ?_⟩
        rcases (Nat.dvd_prime h2).mp hdvd with c | c <;> omega
  have hsub : Nat.primesLE (k - 1) ⊆ Nat.primesLE z := Nat.primesLE_mono (by omega)
  have h1 : (1 : ℕ) ∉ (Nat.primesLE z) \ (Nat.primesLE (k - 1)) := by
    simp [Nat.mem_primesLE, Nat.not_prime_one]
  have hc := card_le_card hsub
  unfold Φ
  rw [hset, card_insert_of_notMem h1, card_sdiff_of_subset hsub]
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hc ⊢
  omega
end H2Phi
end

section
open Finset
open H2Seg H2Enum
namespace H2Masks
noncomputable def lmap (f : ℕ → ℕ × ℕ) (l : List ℕ) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ)) [] (fun a _ ih => f a :: ih) l
theorem lmap_eq (f : ℕ → ℕ × ℕ) (l : List ℕ) : lmap f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lmap] at ih ⊢; rw [List.map_cons, ← ih]
structure PrimeList (y : ℕ) (PL : List ℕ) : Prop where
  nodup : PL.Nodup
  mem : ∀ p, p ∈ PL ↔ p.Prime ∧ p ≤ y
end H2Masks
end

section
open Finset
namespace H2Pop
def cntBits (s N : ℕ) : ℕ := ((range N).filter (fun i => s.testBit i)).card
theorem bitIndices_length_eq {t N : ℕ} (hN : t < 2 ^ N) :
    t.bitIndices.length = cntBits t N := by
  unfold cntBits
  rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup]
  congr 1
  ext i
  simp only [List.mem_toFinset, Nat.mem_bitIndices, mem_filter, mem_range]
  constructor
  · intro h
    refine ⟨?_, h⟩
    by_contra hc
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hN
      (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
    exact Bool.false_ne_true h
  · exact fun h => h.2
theorem modEq_count {g M t N : ℕ} (hg : 2 ^ g ≡ 1 [MOD M])
    (hbits : ∀ i, t.testBit i = true → g ∣ i) (hN : t < 2 ^ N) :
    t ≡ cntBits t N [MOD M] := by
  rw [← bitIndices_length_eq hN]
  conv_lhs => rw [← Nat.sum_map_two_pow_bitIndices t]
  have hall : ∀ i ∈ t.bitIndices, g ∣ i := fun i hi => hbits i (Nat.mem_bitIndices.mp hi)
  generalize t.bitIndices = L at hall ⊢
  induction L with
  | nil => simp; rfl
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    obtain ⟨c, hc⟩ := hall a (by simp)
    have h1 : 2 ^ a ≡ 1 [MOD M] := by
      rw [hc, pow_mul]
      simpa using hg.pow c
    have h2 := ih (fun i hi => hall i (List.mem_cons_of_mem _ hi))
    rw [add_comm L.length 1]
    exact h1.add h2
def classPart (s g W r : ℕ) : ℕ :=
  Nat.shiftRight (Nat.land s (Nat.shiftLeft (H2Seg.periodic g W) r)) r
theorem testBit_classPart {s g W r i : ℕ} (hg : 0 < g) :
    (classPart s g W r).testBit i =
      (s.testBit (i + r) && decide (i < g * 2 ^ W ∧ i % g = 0)) := by
  have h : classPart s g W r = (s &&& (H2Seg.periodic g W <<< r)) >>> r := rfl
  rw [h, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft,
    H2Seg.testBit_periodic hg]
  simp [show r ≤ i + r by omega]
  rw [add_comm r i]
theorem cnt_classPart {s g W r : ℕ} (hg : 0 < g) (hr : r < g) :
    cntBits (classPart s g W r) (g * 2 ^ W) =
      ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g = r)).card := by
  unfold cntBits
  apply card_bij (fun i _ => i + r)
  · intro i hi
    simp only [mem_filter, mem_range, testBit_classPart hg, Bool.and_eq_true,
      decide_eq_true_eq] at hi ⊢
    obtain ⟨_, h1, h2, h3⟩ := hi
    have hdiv : g ∣ g * 2 ^ W := dvd_mul_right _ _
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h3
    obtain ⟨d, hd⟩ := hdiv
    refine ⟨?_, h1, ?_⟩
    · have : c < d := by
        by_contra hcd
        have : g * d ≤ g * c := Nat.mul_le_mul_left g (by omega)
        omega
      have : g * c + g ≤ g * d := by nlinarith
      omega
    · rw [hc, Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · intro a _ b _ h; omega
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    obtain ⟨h1, h2, h3⟩ := hk
    have hkr : r ≤ k := by
      have := Nat.mod_le k g; omega
    refine ⟨k - r, ?_, by omega⟩
    simp only [mem_filter, mem_range, testBit_classPart hg, Bool.and_eq_true,
      decide_eq_true_eq, Nat.sub_add_cancel hkr]
    refine ⟨by omega, h2, by omega, ?_⟩
    have := Nat.div_add_mod k g
    have : k - r = g * (k / g) := by omega
    rw [this, Nat.mul_mod_right]
def classSum (s g W : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => Nat.add (classSum s g W r) (classPart s g W r)
theorem classSum_modEq {s g W M : ℕ} (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    ∀ n, n ≤ g → classSum s g W n ≡
      ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n)).card [MOD M] := by
  intro n
  induction n with
  | zero => intro _; simp [classSum]; rfl
  | succ n ih =>
    intro hn
    have hbits : ∀ i, (classPart s g W n).testBit i = true → g ∣ i := by
      intro i hi
      rw [testBit_classPart hg] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      exact Nat.dvd_of_mod_eq_zero hi.2.2
    have hlt : classPart s g W n < 2 ^ (g * 2 ^ W) := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rw [testBit_classPart hg]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right; omega
    have hpart := (modEq_count hgM hbits hlt)
    rw [cnt_classPart hg (by omega)] at hpart
    have hsplit : ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n + 1)).card =
        ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n)).card +
        ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g = n)).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext k; simp only [mem_filter, mem_union]
        by_cases hb : s.testBit k = true <;> simp [hb] <;> omega
      · rw [disjoint_filter]; intro k _ h1 h2; omega
    rw [hsplit]
    exact (ih (by omega)).add hpart
theorem classSum_count {s g W M : ℕ} (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    classSum s g W g ≡ cntBits s (g * 2 ^ W) [MOD M] := by
  have := classSum_modEq (s := s) (W := W) hg hgM g le_rfl
  unfold cntBits
  convert this using 2
  ext k; simp only [mem_filter]
  constructor
  · intro h; exact ⟨h.1, h.2, Nat.mod_lt _ hg⟩
  · intro h; exact ⟨h.1, h.2.1⟩
end H2Pop
end

section
open Finset
open H2Phi H2Seg H2Pop
namespace H2Count
def Surv (k n : ℕ) : Prop := ∀ m < k, 2 ≤ m → ¬ m ∣ n
instance (k n : ℕ) : Decidable (Surv k n) := by unfold Surv; infer_instance
def Complete (k : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ L, 3 ≤ e.1 ∧ e.1 < k) ∧ (∀ p, p.Prime → 3 ≤ p → p < k → ∃ e ∈ L, e.1 = p)
theorem surv_iff {k n : ℕ} {L : List (ℕ × ℕ)} (hk : 3 ≤ k) (hn : n % 2 = 1)
    (hL : Complete k L) : (∀ e ∈ L, ¬ e.1 ∣ n) ↔ Surv k n := by
  constructor
  · intro h m hm h2 hdvd
    have hm1 : m ≠ 1 := by omega
    have hq := Nat.minFac_prime hm1
    have hqm := Nat.minFac_le (show 0 < m by omega)
    have hqn : m.minFac ∣ n := (Nat.minFac_dvd m).trans hdvd
    by_cases h2q : m.minFac = 2
    · rw [h2q] at hqn; omega
    · have h3 : 3 ≤ m.minFac := by have := hq.two_le; omega
      obtain ⟨e, he, hep⟩ := hL.2 _ hq h3 (by omega)
      exact h e he (hep ▸ hqn)
  · intro h e he hdvd
    exact h e.1 (hL.1 e he).2 (by have := (hL.1 e he).1; omega) hdvd
theorem phi_odd {z k : ℕ} (hk : 3 ≤ k) :
    Φ z k = ((range ((z + 1) / 2)).filter (fun i => Surv k (2 * i + 1))).card := by
  unfold Φ
  symm
  apply card_bij (fun i _ => 2 * i + 1)
  · intro i hi
    simp only [mem_filter, mem_range, mem_Icc] at hi ⊢
    exact ⟨⟨by omega, by omega⟩, hi.2⟩
  · intro a _ b _ h; omega
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    have hodd : n % 2 = 1 := by
      by_contra hc
      exact h3 2 (by omega) le_rfl (Nat.dvd_of_mod_eq_zero (by omega))
    refine ⟨n / 2, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    have : 2 * (n / 2) + 1 = n := by omega
    rw [this]; exact h3
theorem seg_count {A S t k : ℕ} {L : List (ℕ × ℕ)} (hk : 3 ≤ k) (ht : t ≤ S)
    (hv : ∀ e ∈ L, ValidPat S e) (hL : Complete k L) (N : ℕ) (hN : S ≤ N) :
    cntBits (sieveSeg A S L (2 ^ S - 1) % 2 ^ t) N =
      ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))).card := by
  unfold cntBits
  apply card_bij (fun j _ => A + j)
  · intro j hj
    simp only [mem_filter, mem_range, mem_Ico, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq] at hj ⊢
    obtain ⟨_, hjt, hbit⟩ := hj
    have hjS : j < S := by omega
    rw [testBit_sieveSeg hjS L _ hv, Nat.testBit_two_pow_sub_one] at hbit
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have := (surv_iff hk (by omega) hL).mp hbit.2
    simpa using this
  · intro a _ b _ h; omega
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    obtain ⟨⟨h1, h2⟩, h3⟩ := hi
    refine ⟨i - A, ?_, by omega⟩
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq]
    have hjS : i - A < S := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [testBit_sieveSeg hjS L _ hv, Nat.testBit_two_pow_sub_one]
    refine ⟨by simp; omega, ?_⟩
    have : A + (i - A) = i := by omega
    rw [this]
    exact (surv_iff hk (by omega) hL).mpr h3
end H2Count
end

section
open Finset
open H2Phi H2Seg H2Pop H2Count
namespace H2Demo
def depthOf (S p : ℕ) : ℕ := Nat.add (Nat.log2 (Nat.div (Nat.add S p) p)) 1
def oddPats (S k : ℕ) : List (ℕ × ℕ) :=
  ((List.range k).filter (fun m => Nat.ble 3 m && Nat.beq (Nat.mod m 2) 1)).map
    (fun p => (p, cpat p (depthOf S p) (Nat.add S p)))
theorem mem_oddPats {S k : ℕ} {e : ℕ × ℕ} (he : e ∈ oddPats S k) :
    ∃ p, p < k ∧ 3 ≤ p ∧ p % 2 = 1 ∧ e = (p, cpat p (depthOf S p) (Nat.add S p)) := by
  unfold oddPats at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  obtain ⟨hpk, hb⟩ := List.mem_filter.mp hp
  rw [Bool.and_eq_true] at hb
  exact ⟨p, List.mem_range.mp hpk, Nat.le_of_ble_eq_true hb.1, Nat.eq_of_beq_eq_true hb.2, rfl⟩
theorem oddPats_valid (S k : ℕ) : ∀ e ∈ oddPats S k, ValidPat S e := by
  intro e he
  obtain ⟨p, _, h3, hodd, rfl⟩ := mem_oddPats he
  refine ⟨hodd, depthOf S p, ?_, rfl⟩
  have hp : 0 < p := by omega
  have h1 := @Nat.lt_log2_self ((S + p) / p)
  have h2 := Nat.lt_mul_div_succ (S + p) hp
  show S + p ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1)
  calc S + p ≤ p * ((S + p) / p + 1) := h2.le
    _ ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1) := Nat.mul_le_mul_left p h1
theorem oddPats_complete {S k : ℕ} : Complete k (oddPats S k) := by
  constructor
  · intro e he
    obtain ⟨p, hk, h3, _, rfl⟩ := mem_oddPats he
    exact ⟨h3, hk⟩
  · intro p hp h3 hk
    refine ⟨(p, cpat p (depthOf S p) (Nat.add S p)), ?_, rfl⟩
    unfold oddPats
    apply List.mem_map.mpr
    refine ⟨p, List.mem_filter.mpr ⟨List.mem_range.mpr hk, ?_⟩, rfl⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    rw [Bool.and_eq_true]
    exact ⟨Nat.ble_eq.mpr h3, Nat.beq_eq.mpr hodd⟩
end H2Demo
end

section
namespace H2Bits
noncomputable def bitsDesc (fuel : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ ih b => Bool.rec (Nat.log2 b :: ih (Nat.sub b (Nat.pow 2 (Nat.log2 b)))) []
      (Nat.beq b 0)) fuel
private theorem split_top {b : ℕ} (hb : b ≠ 0) :
    b = 2 ^ b.log2 + (b - 2 ^ b.log2) ∧ b - 2 ^ b.log2 < 2 ^ b.log2 := by
  have h1 := Nat.log2_self_le hb
  have h2 := @Nat.lt_log2_self b
  rw [pow_succ] at h2
  omega
theorem bitsDesc_spec : ∀ (fuel b : ℕ), b < 2 ^ fuel →
    (∀ i, i ∈ bitsDesc fuel b ↔ b.testBit i = true) ∧
    (bitsDesc fuel b).Pairwise (· > ·) ∧ (∀ i ∈ bitsDesc fuel b, i < fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro b hb
    have : b = 0 := by simpa using hb
    subst this
    simp [bitsDesc]
  | succ fuel ih =>
    intro b hb
    by_cases h0 : b = 0
    · subst h0
      simp [bitsDesc]
    · have hbeq : Nat.beq b 0 = false := by
        cases h : Nat.beq b 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) h0
      have hdef : bitsDesc (fuel + 1) b = b.log2 :: bitsDesc fuel (b - 2 ^ b.log2) := by
        simp only [bitsDesc, hbeq]; rfl
      obtain ⟨hsplit, hrest⟩ := split_top h0
      have hk : b.log2 < fuel + 1 := (Nat.log2_lt h0).mpr hb
      have hrest' : b - 2 ^ b.log2 < 2 ^ fuel :=
        lt_of_lt_of_le hrest (Nat.pow_le_pow_right (by norm_num) (by omega))
      obtain ⟨hm, hp, hlt⟩ := ih _ hrest'
      rw [hdef]
      set k := b.log2
      set r := b - 2 ^ k
      have hbits : ∀ i, b.testBit i = (if i = k then true else if i < k then r.testBit i else false) := by
        intro i
        rw [hsplit]
        split_ifs with h1 h2
        · subst h1
          rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hrest]; rfl
        · exact Nat.testBit_two_pow_add_gt h2 r
        · have : k < i := by omega
          apply Nat.testBit_eq_false_of_lt
          calc 2 ^ k + r < 2 ^ k + 2 ^ k := by omega
            _ = 2 ^ (k + 1) := by ring
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) this
      have hr_lt : ∀ i, r.testBit i = true → i < k := by
        intro i hi
        by_contra hc
        rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hrest
          (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hi
        exact Bool.false_ne_true hi
      refine ⟨?_, ?_, ?_⟩
      · intro i
        rw [List.mem_cons, hm, hbits]
        constructor
        · rintro (h | h)
          · simp [h]
          · have := hr_lt i h
            simp [show i ≠ k by omega, this, h]
        · intro h
          split_ifs at h with h1 h2
          · exact Or.inl h1
          · exact Or.inr h
      · rw [List.pairwise_cons]
        exact ⟨fun i hi => hr_lt i ((hm i).mp hi), hp⟩
      · intro i hi
        rcases List.mem_cons.mp hi with h | h
        · omega
        · have := hlt i h; omega
end H2Bits
end

section
open Finset
open H2Phi H2Seg H2Pop H2Count H2Demo H2Bits
namespace H2Glue
noncomputable def lsum (f : ℕ → ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.add (f a) ih) l
theorem lsum_eq (f : ℕ → ℕ) (l : List ℕ) : lsum f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lsum] at ih ⊢; rw [List.map_cons, List.sum_cons, ← ih]; rfl
def oddTab (S k : ℕ) : ℕ := sieveSeg 0 S (oddPats S k) (Nat.sub (Nat.pow 2 S) 1)
theorem surv_prime {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n < k ^ 2) :
    Surv k n ↔ n.Prime := by
  constructor
  · intro h
    have hn1 : n ≠ 1 := by omega
    have hmf := Nat.minFac_prime hn1
    have hge : k ≤ n.minFac := by
      by_contra hlt
      exact h n.minFac (by omega) hmf.two_le (Nat.minFac_dvd n)
    by_contra hnp
    have := Nat.minFac_sq_le_self (by omega) hnp
    have : k ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge 2
    omega
  · intro hp m hm h2 hd
    rcases (Nat.dvd_prime hp).mp hd with c | c <;> omega
noncomputable def primesIn (S k a b : ℕ) : List ℕ :=
  (bitsDesc (Nat.sub (Nat.div b 2) (Nat.div a 2))
      (Nat.mod (Nat.shiftRight (oddTab S k) (Nat.div a 2))
        (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2))))).map
    (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
theorem mem_primesIn {S k a b : ℕ} (hk : 3 ≤ k) (hka : k ≤ a) (hb : b ≤ k ^ 2)
    (hS : b / 2 ≤ S) (p : ℕ) :
    p ∈ primesIn S k a b ↔ p.Prime ∧ a ≤ p ∧ p < b := by
  set lo := a / 2 with hlo
  set len := b / 2 - a / 2 with hlen
  have hlt : (oddTab S k >>> lo) % 2 ^ len < 2 ^ len := Nat.mod_lt _ (by positivity)
  obtain ⟨hm, _, _⟩ := bitsDesc_spec len _ hlt
  unfold primesIn
  show p ∈ (bitsDesc len ((oddTab S k >>> lo) % 2 ^ len)).map (fun j => 2 * (lo + j) + 1) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [hm, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨hjl, hbit⟩ := hj
    have hjS : lo + j < S := by omega
    unfold oddTab at hbit
    rw [show Nat.sub (Nat.pow 2 S) 1 = 2 ^ S - 1 from rfl,
      testBit_sieveSeg hjS _ _ (oddPats_valid S k), Nat.testBit_two_pow_sub_one] at hbit
    rw [zero_add] at hbit
    have hsurv := (surv_iff hk (by omega) oddPats_complete).mp hbit.2
    have h1 : a ≤ 2 * (lo + j) + 1 := by omega
    have h2 : 2 * (lo + j) + 1 < b := by omega
    exact ⟨(surv_prime (by omega) (by omega) (by omega)).mp hsurv, h1, h2⟩
  · rintro ⟨hp, h1, h2⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    refine ⟨p / 2 - lo, ?_, by omega⟩
    rw [hm, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    have hjS : lo + (p / 2 - lo) < S := by omega
    unfold oddTab
    rw [show Nat.sub (Nat.pow 2 S) 1 = 2 ^ S - 1 from rfl,
      testBit_sieveSeg hjS _ _ (oddPats_valid S k), Nat.testBit_two_pow_sub_one]
    refine ⟨by simp; omega, ?_⟩
    have heq : 2 * (0 + (lo + (p / 2 - lo))) + 1 = p := by omega
    rw [heq]
    exact (surv_iff hk hodd oddPats_complete).mpr
      ((surv_prime (by omega) (by omega) (by omega)).mpr hp)
end H2Glue
end

section
open Finset
open H2Glue H2Enum H2Seg H2Count H2Demo H2Masks
namespace H2Primes
noncomputable def lmapN (f : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun a _ ih => f a :: ih) l
theorem lmapN_eq (f : ℕ → ℕ) (l : List ℕ) : lmapN f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lmapN] at ih ⊢; rw [List.map_cons, ← ih]
noncomputable def primesE (S k a b d : ℕ) : List ℕ :=
  lmapN (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
    (enumAcc d (Nat.mod (Nat.shiftRight (oddTab S k) (Nat.div a 2))
      (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2)))) 0 [])
theorem primesE_spec {S k a b d : ℕ} (hk : 3 ≤ k) (hka : k ≤ a) (hb : b ≤ k ^ 2)
    (hS : b / 2 ≤ S) (hd : b / 2 - a / 2 ≤ 2 ^ d) :
    (primesE S k a b d).Nodup ∧ ∀ p, p ∈ primesE S k a b d ↔ p.Prime ∧ a ≤ p ∧ p < b := by
  set lo := a / 2 with hlo
  set len := b / 2 - a / 2 with hlen
  set m := (oddTab S k >>> lo) % 2 ^ len with hm
  have hlt : m < 2 ^ 2 ^ d :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hd)
  have hspec := enumAcc_spec d m 0 [] hlt
  have hnd := (enumAcc_nodup d m 0 [] hlt List.nodup_nil (by simp)).1
  have heq : primesE S k a b d = (enumAcc d m 0 []).map (fun j => 2 * (lo + j) + 1) := by
    unfold primesE; rw [lmapN_eq]; rfl
  rw [heq]
  refine ⟨hnd.map (fun i j h => by simp at h; omega), ?_⟩
  intro p
  have hmem := mem_primesIn hk hka hb hS p
  unfold primesIn at hmem
  rw [List.mem_map] at hmem ⊢
  rw [← hmem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, ?_, rfl⟩
    rw [hspec] at hj
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false] at hj
    have hlt2 : m < 2 ^ len := Nat.mod_lt _ (by positivity)
    obtain ⟨hm', -, -⟩ := H2Bits.bitsDesc_spec len m hlt2
    exact (hm' j).mpr hj
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, ?_, rfl⟩
    rw [hspec]
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false]
    have hlt2 : m < 2 ^ len := Nat.mod_lt _ (by positivity)
    obtain ⟨hm', -, -⟩ := H2Bits.bitsDesc_spec len m hlt2
    exact (hm' j).mp hj
theorem range_append {l1 l2 : List ℕ} {a b c : ℕ}
    (h1 : l1.Nodup ∧ ∀ p, p ∈ l1 ↔ p.Prime ∧ a ≤ p ∧ p < b)
    (h2 : l2.Nodup ∧ ∀ p, p ∈ l2 ↔ p.Prime ∧ b ≤ p ∧ p < c) (hab : a ≤ b) (hbc : b ≤ c) :
    (l1 ++ l2).Nodup ∧ ∀ p, p ∈ l1 ++ l2 ↔ p.Prime ∧ a ≤ p ∧ p < c := by
  refine ⟨List.nodup_append.mpr ⟨h1.1, h2.1, ?_⟩, ?_⟩
  · intro p hp q hq hpq
    have := ((h1.2 p).mp hp).2.2; have := ((h2.2 q).mp hq).2.1; omega
  · intro p
    rw [List.mem_append, h1.2, h2.2]
    constructor
    · rintro (⟨h, h3, h4⟩ | ⟨h, h3, h4⟩) <;> exact ⟨h, by omega, by omega⟩
    · rintro ⟨h, h3, h4⟩
      by_cases hpb : p < b
      · exact Or.inl ⟨h, h3, hpb⟩
      · exact Or.inr ⟨h, by omega, h4⟩
theorem small_primes (b : ℕ) (l : List ℕ) (hb : b ≤ 64)
    (h : ∀ p < 64, (p ∈ l ↔ (Nat.Prime p ∧ 2 ≤ p ∧ p < b))) (hl : ∀ p ∈ l, p < 64)
    (hnd : l.Nodup) :
    l.Nodup ∧ ∀ p, p ∈ l ↔ p.Prime ∧ 2 ≤ p ∧ p < b := by
  refine ⟨hnd, fun p => ?_⟩
  by_cases hp : p < 64
  · exact h p hp
  · constructor
    · intro hm; exact absurd (hl p hm) hp
    · rintro ⟨_, _, h3⟩; omega
theorem toPrimeList {y : ℕ} {l : List ℕ}
    (h : l.Nodup ∧ ∀ p, p ∈ l ↔ p.Prime ∧ 2 ≤ p ∧ p < y + 1) : PrimeList y l :=
  ⟨h.1, fun p => by rw [h.2]; constructor
                    · rintro ⟨h1, _, h3⟩; exact ⟨h1, by omega⟩
                    · rintro ⟨h1, h3⟩; exact ⟨h1, h1.two_le, by omega⟩⟩
end H2Primes
end

section
open Finset
open H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes
namespace H2SegT
noncomputable def primePats (S : ℕ) (PL : List ℕ) : List (ℕ × ℕ) :=
  lmap (fun p => (p, cpat p (depthOf S p) (Nat.add S p)))
    (PL.filter (fun p => Nat.beq (Nat.mod p 2) 1))
theorem mem_primePats {S : ℕ} {PL : List ℕ} {e : ℕ × ℕ} (he : e ∈ primePats S PL) :
    ∃ p ∈ PL, p % 2 = 1 ∧ e = (p, cpat p (depthOf S p) (Nat.add S p)) := by
  unfold primePats at he
  rw [lmap_eq] at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
  exact ⟨p, h1, Nat.eq_of_beq_eq_true h2, rfl⟩
theorem primePats_valid {S : ℕ} {PL : List ℕ} : ∀ e ∈ primePats S PL, ValidPat S e := by
  intro e he
  obtain ⟨p, _, hodd, rfl⟩ := mem_primePats he
  refine ⟨hodd, depthOf S p, ?_, rfl⟩
  have hp : 0 < p := by omega
  have h1 := @Nat.lt_log2_self ((S + p) / p)
  have h2 := Nat.lt_mul_div_succ (S + p) hp
  show S + p ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1)
  calc S + p ≤ p * ((S + p) / p + 1) := h2.le
    _ ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1) := Nat.mul_le_mul_left p h1
theorem primePats_complete {S k : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL) (hk : 3 ≤ k) :
    Complete k (primePats S PL) := by
  constructor
  · intro e he
    obtain ⟨p, hp, hodd, rfl⟩ := mem_primePats he
    have := (hPL.mem p).mp hp
    have h2 := this.1.two_le
    exact ⟨by omega, by omega⟩
  · intro p hp h3 hk'
    refine ⟨(p, cpat p (depthOf S p) (Nat.add S p)), ?_, rfl⟩
    unfold primePats; rw [lmap_eq]
    apply List.mem_map.mpr
    refine ⟨p, List.mem_filter.mpr ⟨(hPL.mem p).mpr ⟨hp, by omega⟩, ?_⟩, rfl⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    exact Nat.beq_eq.mpr hodd
noncomputable def segTab (A S : ℕ) (PL : List ℕ) : ℕ :=
  sieveSeg A S (primePats S PL) (Nat.sub (Nat.pow 2 S) 1)
def Fc (k n : ℕ) : ℕ := ((range n).filter (fun i => Surv k (2 * i + 1))).card
theorem Fc_seg {A S t k W g M : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL) (hk : 3 ≤ k)
    (ht : t ≤ S) (hW : S ≤ g * 2 ^ W) (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    Fc k (A + t) ≡ Fc k A + classSum (segTab A S PL % 2 ^ t) g W g [MOD M] := by
  have hc := seg_count (A := A) (S := S) (t := t) hk ht primePats_valid
    (primePats_complete (S := S) hPL hk) (g * 2 ^ W) hW
  have hcs := classSum_count (s := sieveSeg A S (primePats S PL) (2 ^ S - 1) % 2 ^ t)
    (W := W) hg hgM
  rw [hc] at hcs
  have hsplit : Fc k (A + t) = Fc k A +
      ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))).card := by
    unfold Fc
    have hr : range (A + t) = range A ∪ Ico A (A + t) := by
      ext i; simp only [mem_range, mem_union, mem_Ico]; omega
    have hd : Disjoint (range A) (Ico A (A + t)) := by
      rw [disjoint_left]; intro i h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
    rw [hr, filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]
  rw [hsplit]
  exact Nat.ModEq.add_left _ hcs.symm
theorem phi_Fc {z k : ℕ} (hk : 3 ≤ k) : Φ z k = Fc k ((z + 1) / 2) := phi_odd hk
theorem surv_mono {k k' n : ℕ} (hkk : k ≤ k') (h : Surv k' n) : Surv k n :=
  fun m hm h2 => h m (by omega) h2
theorem surv_eq_of_prime_range {k Y m : ℕ} (hk : 2 ≤ k) (hkY : k ≤ Y) (hYm : Y ≤ m) (hm : m < k ^ 2) :
    Surv k m ↔ Surv Y m := by
  constructor
  · intro h
    have hp := (H2Glue.surv_prime hk (by omega) hm).mp h
    intro d hd h2 hdd
    rcases (Nat.dvd_prime hp).mp hdd with c | c <;> omega
  · exact surv_mono hkY
end H2SegT
end

section
open H2Glue H2Enum H2Masks H2Primes
namespace H2TargetOrd
noncomputable def primes (y : ℕ) : List ℕ :=
  [2,3,5,7,11,13] ++ primesE 128 14 14 177 7 ++ primesE 16384 177 177 (y+1) 14
theorem primes_ok {y : ℕ} (ha : 177 ≤ y + 1) (hb : y ≤ 31110) : PrimeList y (primes y) := by
  apply toPrimeList
  refine range_append (range_append (small_primes 14 _ (by norm_num) (by decide) (by decide) (by decide))
    (primesE_spec (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num))
    (primesE_spec (by norm_num) le_rfl (by norm_num; omega) (by omega) (by norm_num; omega)) (by norm_num) ha
end H2TargetOrd
end

section
open Finset H2TargetOrd H2SegT H2Pop H2Primes H2Masks H2Phi
namespace H2TargetRank
theorem primeCount_list {y : ℕ} {l : List ℕ} (h : PrimeList y l) :
    Nat.primeCounting y = l.length := by
  have hs : Nat.primesLE y = l.toFinset := by
    ext p
    rw [Nat.mem_primesLE, List.mem_toFinset, h.mem]
    exact and_comm
  rw [← Nat.primesLE_card_eq_primeCounting, hs, List.toFinset_card_of_nodup h.nodup]
set_option maxRecDepth 100000 in
theorem pi_from_fc {z k a b c n : ℕ} (hk : 3 ≤ k) (hz : z < k^2)
    (hkz : k ≤ z+1) (ha : a = (z+1)/2) (hb : b = k-1)
    (hf : Fc k a = c) (hp : Nat.primeCounting b = n) :
    Nat.primeCounting z = c+n-1 := by
  have h := phi_easy (by omega : 2 ≤ k) hz hkz
  rw [phi_Fc hk, ← ha, ← hb, hf, hp] at h
  omega
end H2TargetRank
end

section
open Finset H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes H2SegT
namespace H1P2E
theorem cntBits_congr {u a N1 N2 : ℕ} (hu : u < 2 ^ a) (h1 : a ≤ N1) (h2 : a ≤ N2) :
    cntBits u N1 = cntBits u N2 := by
  have key : ∀ N, a ≤ N → cntBits u N = cntBits u a := by
    intro N hN
    unfold cntBits
    congr 1
    ext i
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hi, hb⟩
      refine ⟨?_, hb⟩
      by_contra hia
      push Not at hia
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) hia))
      rw [this] at hb; exact absurd hb (by simp)
    · rintro ⟨hi, hb⟩; exact ⟨by omega, hb⟩
  rw [key N1 h1, key N2 h2]
theorem cntBits_le {u a : ℕ} : cntBits u a ≤ a := by
  unfold cntBits
  exact (card_filter_le _ _).trans_eq (card_range _)
def Lv (e : ℕ × ℕ × ℕ × ℕ) : Prop :=
  0 < e.2.1 ∧ 2 ^ e.2.1 ≡ 1 [MOD e.2.2.2] ∧ e.1 < e.2.2.2 ∧ e.1 ≤ e.2.1 * 2 ^ e.2.2.1
instance (e : ℕ × ℕ × ℕ × ℕ) : Decidable (Lv e) := by unfold Lv; infer_instance
theorem lvl {u l N : ℕ} {e : ℕ × ℕ × ℕ × ℕ} (he : Lv e) (hu : u < 2 ^ l) (hl : l ≤ e.1)
    (hN : l ≤ N) : classSum u e.2.1 e.2.2.1 e.2.1 % e.2.2.2 = cntBits u N := by
  obtain ⟨hg, hgM, hlt, hW⟩ := he
  have h := classSum_count (s := u) (W := e.2.2.1) hg hgM
  have hc : cntBits u (e.2.1 * 2 ^ e.2.2.1) = cntBits u N := cntBits_congr hu (by omega) hN
  have hb : cntBits u N ≤ l := by
    rw [cntBits_congr hu hN le_rfl]; exact cntBits_le
  rw [hc] at h
  unfold Nat.ModEq at h
  rw [h, Nat.mod_eq_of_lt (by omega)]
def levels : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14,4,2,15), (62,6,4,63), (254,8,5,255), (1022,10,7,1023), (4094,12,9,4095),
   (16382,14,11,16383), (65534,16,13,65535), (524286,19,15,524287)]
def ecntL (u l : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun e _ ih => Bool.rec ih (Nat.mod (classSum u e.2.1 e.2.2.1 e.2.1) e.2.2.2) (Nat.ble l e.1))
theorem ecntL_spec {u l N : ℕ} (hu : u < 2 ^ l) (hN : l ≤ N) :
    ∀ L : List (ℕ × ℕ × ℕ × ℕ), (∀ e ∈ L, Lv e) → (∃ e ∈ L, l ≤ e.1) → ecntL u l L = cntBits u N := by
  intro L
  induction L with
  | nil => intro _ h; simp at h
  | cons e t ih =>
    intro hv hex
    show Bool.rec (motive := fun _ => ℕ) (ecntL u l t) (Nat.mod (classSum u e.2.1 e.2.2.1 e.2.1) e.2.2.2)
      (Nat.ble l e.1) = _
    cases hb : Nat.ble l e.1 with
    | true => exact lvl (hv e (by simp)) hu (Nat.ble_eq.mp hb) hN
    | false =>
      have hlt : ¬ l ≤ e.1 := fun h => by rw [Nat.ble_eq_true_of_le h] at hb; exact absurd hb (by simp)
      apply ih (fun e' he' => hv e' (by simp [he']))
      obtain ⟨e', he', hle⟩ := hex
      rcases List.mem_cons.mp he' with rfl | h
      · exact absurd hle hlt
      · exact ⟨e', h, hle⟩
set_option maxRecDepth 10000 in
theorem levels_ok : ∀ e ∈ levels, Lv e := by decide
noncomputable def ecnt (u l : ℕ) : ℕ := ecntL u l levels
theorem ecnt_spec {u l N : ℕ} (hu : u < 2 ^ l) (hl : l ≤ 524286) (hN : l ≤ N) :
    ecnt u l = cntBits u N :=
  ecntL_spec hu hN levels levels_ok ⟨(524286,19,15,524287), by simp [levels], hl⟩
theorem Fc_exact {A S t k Y : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL) (hk : 3 ≤ k)
    (hcase : k = Y ∨ (k ≤ Y ∧ Y ≤ 2 * A + 1 ∧ 2 * (A + S) < k ^ 2)) (ht : t ≤ S) :
    Fc Y (A + t) = Fc Y A + cntBits (segTab A S PL % 2 ^ t) S := by
  have hc := seg_count (A := A) (S := S) (t := t) hk ht primePats_valid
    (primePats_complete (S := S) hPL hk) S le_rfl
  have hsame : ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))) =
      ((Ico A (A + t)).filter (fun i => Surv Y (2 * i + 1))) := by
    rcases hcase with rfl | ⟨hkY, hA, hend⟩
    · rfl
    · apply filter_congr
      intro i hi
      simp only [mem_Ico] at hi
      exact surv_eq_of_prime_range (by omega) hkY (by omega) (by nlinarith)
  have hsplit : Fc Y (A + t) = Fc Y A +
      ((Ico A (A + t)).filter (fun i => Surv Y (2 * i + 1))).card := by
    unfold Fc
    have hr : range (A + t) = range A ∪ Ico A (A + t) := by
      ext i; simp only [mem_range, mem_union, mem_Ico]; omega
    have hd : Disjoint (range A) (Ico A (A + t)) := by
      rw [disjoint_left]; intro i h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
    rw [hr, filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]
  rw [hsplit, ← hsame, ← hc]
  rfl
end H1P2E
end

/-!
# Simultaneous prime-rank certificates inside a segmented sieve block

The segmented sieve, bit population count and Legendre identity are due to
@tushargupta-hy. The W854 certificate computes every requested strict rank
from a common sieved bitmap and a kernel-checked previous boundary.
-/

namespace W854.RankBlocks

open H2Masks H2SegT H2Pop H1P2E H2TargetRank

/-- Check all odd-prefix cutoffs and their prescribed cumulative counts. -/
noncomputable def validRows (size mask base : ℕ) (queries : List (ℕ × ℕ)) : Bool :=
  queries.all fun q => decide (q.1 ≤ size) &&
    decide (base + ecnt (mask &&& (2 ^ q.1 - 1)) q.1 = q.2)

theorem readBlock {k start size base : ℕ} {primes : List ℕ}
    (valid : PrimeList (k - 1) primes) (hk : 3 ≤ k) (small : size ≤ 524286)
    (anchor : Fc k start = base) {queries : List (ℕ × ℕ)}
    (checked : validRows size (segTab start size primes) base queries = true)
    (q : ℕ × ℕ) (present : q ∈ queries) : Fc k (start + q.1) = q.2 := by
  have both := List.all_eq_true.mp checked q present
  change (decide (q.1 ≤ size) &&
    decide (base + ecnt (segTab start size primes &&& (2 ^ q.1 - 1)) q.1 = q.2)) = true at both
  simp only [Bool.and_eq_true, decide_eq_true_eq] at both
  obtain ⟨within, value⟩ := both
  rw [Nat.and_two_pow_sub_one_eq_mod,
      ecnt_spec (N := size) (Nat.mod_lt _ (Nat.two_pow_pos _)) (within.trans small) within] at value
  rw [Fc_exact (A := start) (S := size) (t := q.1) (Y := k) valid hk (Or.inl rfl) within, anchor]
  exact value

theorem strictRank {k arg r n : ℕ} (hk : 3 ≤ k) (pos : 0 < arg)
    (upper : arg - 1 < k ^ 2) (lower : k ≤ arg) (hf : Fc k (arg / 2) = r)
    (hp : Nat.primeCounting (k - 1) = n) : Nat.primeCounting' arg = r + n - 1 := by
  rw [← Nat.primeCounting_sub_one]
  exact pi_from_fc (z := arg - 1) (k := k) hk upper (by omega) (by congr 1 <;> omega)
    rfl hf hp

end W854.RankBlocks

/-!
# Verified odd-sieve rank table for the first two forward slopes

The rank block primitive is based on @tushargupta-hy's segmented sieve.
These are W854's independent strict-rank certificates for the four-slope
forward reduction by @Wrosoly.
-/



/-! Slope-19 prime ranks from the same segmented sieve, sieving primes below 24300. -/

namespace W854.Slope19Ranks
open H2Masks H2SegT H2TargetOrd H2TargetRank W854.RankBlocks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def primesTable : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973,10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169,10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357,10369,10391,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10501,10513,10529,10531,10559,10567,10589,10597,10601,10607,10613,10627,10631,10639,10651,10657,10663,10667,10687,10691,10709,10711,10723,10729,10733,10739,10753,10771,10781,10789,10799,10831,10837,10847,10853,10859,10861,10867,10883,10889,10891,10903,10909,10937,10939,10949,10957,10973,10979,10987,10993,11003,11027,11047,11057,11059,11069,11071,11083,11087,11093,11113,11117,11119,11131,11149,11159,11161,11171,11173,11177,11197,11213,11239,11243,11251,11257,11261,11273,11279,11287,11299,11311,11317,11321,11329,11351,11353,11369,11383,11393,11399,11411,11423,11437,11443,11447,11467,11471,11483,11489,11491,11497,11503,11519,11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681,11689,11699,11701,11717,11719,11731,11743,11777,11779,11783,11789,11801,11807,11813,11821,11827,11831,11833,11839,11863,11867,11887,11897,11903,11909,11923,11927,11933,11939,11941,11953,11959,11969,11971,11981,11987,12007,12011,12037,12041,12043,12049,12071,12073,12097,12101,12107,12109,12113,12119,12143,12149,12157,12161,12163,12197,12203,12211,12227,12239,12241,12251,12253,12263,12269,12277,12281,12289,12301,12323,12329,12343,12347,12373,12377,12379,12391,12401,12409,12413,12421,12433,12437,12451,12457,12473,12479,12487,12491,12497,12503,12511,12517,12527,12539,12541,12547,12553,12569,12577,12583,12589,12601,12611,12613,12619,12637,12641,12647,12653,12659,12671,12689,12697,12703,12713,12721,12739,12743,12757,12763,12781,12791,12799,12809,12821,12823,12829,12841,12853,12889,12893,12899,12907,12911,12917,12919,12923,12941,12953,12959,12967,12973,12979,12983,13001,13003,13007,13009,13033,13037,13043,13049,13063,13093,13099,13103,13109,13121,13127,13147,13151,13159,13163,13171,13177,13183,13187,13217,13219,13229,13241,13249,13259,13267,13291,13297,13309,13313,13327,13331,13337,13339,13367,13381,13397,13399,13411,13417,13421,13441,13451,13457,13463,13469,13477,13487,13499,13513,13523,13537,13553,13567,13577,13591,13597,13613,13619,13627,13633,13649,13669,13679,13681,13687,13691,13693,13697,13709,13711,13721,13723,13729,13751,13757,13759,13763,13781,13789,13799,13807,13829,13831,13841,13859,13873,13877,13879,13883,13901,13903,13907,13913,13921,13931,13933,13963,13967,13997,13999,14009,14011,14029,14033,14051,14057,14071,14081,14083,14087,14107,14143,14149,14153,14159,14173,14177,14197,14207,14221,14243,14249,14251,14281,14293,14303,14321,14323,14327,14341,14347,14369,14387,14389,14401,14407,14411,14419,14423,14431,14437,14447,14449,14461,14479,14489,14503,14519,14533,14537,14543,14549,14551,14557,14561,14563,14591,14593,14621,14627,14629,14633,14639,14653,14657,14669,14683,14699,14713,14717,14723,14731,14737,14741,14747,14753,14759,14767,14771,14779,14783,14797,14813,14821,14827,14831,14843,14851,14867,14869,14879,14887,14891,14897,14923,14929,14939,14947,14951,14957,14969,14983,15013,15017,15031,15053,15061,15073,15077,15083,15091,15101,15107,15121,15131,15137,15139,15149,15161,15173,15187,15193,15199,15217,15227,15233,15241,15259,15263,15269,15271,15277,15287,15289,15299,15307,15313,15319,15329,15331,15349,15359,15361,15373,15377,15383,15391,15401,15413,15427,15439,15443,15451,15461,15467,15473,15493,15497,15511,15527,15541,15551,15559,15569,15581,15583,15601,15607,15619,15629,15641,15643,15647,15649,15661,15667,15671,15679,15683,15727,15731,15733,15737,15739,15749,15761,15767,15773,15787,15791,15797,15803,15809,15817,15823,15859,15877,15881,15887,15889,15901,15907,15913,15919,15923,15937,15959,15971,15973,15991,16001,16007,16033,16057,16061,16063,16067,16069,16073,16087,16091,16097,16103,16111,16127,16139,16141,16183,16187,16189,16193,16217,16223,16229,16231,16249,16253,16267,16273,16301,16319,16333,16339,16349,16361,16363,16369,16381,16411,16417,16421,16427,16433,16447,16451,16453,16477,16481,16487,16493,16519,16529,16547,16553,16561,16567,16573,16603,16607,16619,16631,16633,16649,16651,16657,16661,16673,16691,16693,16699,16703,16729,16741,16747,16759,16763,16787,16811,16823,16829,16831,16843,16871,16879,16883,16889,16901,16903,16921,16927,16931,16937,16943,16963,16979,16981,16987,16993,17011,17021,17027,17029,17033,17041,17047,17053,17077,17093,17099,17107,17117,17123,17137,17159,17167,17183,17189,17191,17203,17207,17209,17231,17239,17257,17291,17293,17299,17317,17321,17327,17333,17341,17351,17359,17377,17383,17387,17389,17393,17401,17417,17419,17431,17443,17449,17467,17471,17477,17483,17489,17491,17497,17509,17519,17539,17551,17569,17573,17579,17581,17597,17599,17609,17623,17627,17657,17659,17669,17681,17683,17707,17713,17729,17737,17747,17749,17761,17783,17789,17791,17807,17827,17837,17839,17851,17863,17881,17891,17903,17909,17911,17921,17923,17929,17939,17957,17959,17971,17977,17981,17987,17989,18013,18041,18043,18047,18049,18059,18061,18077,18089,18097,18119,18121,18127,18131,18133,18143,18149,18169,18181,18191,18199,18211,18217,18223,18229,18233,18251,18253,18257,18269,18287,18289,18301,18307,18311,18313,18329,18341,18353,18367,18371,18379,18397,18401,18413,18427,18433,18439,18443,18451,18457,18461,18481,18493,18503,18517,18521,18523,18539,18541,18553,18583,18587,18593,18617,18637,18661,18671,18679,18691,18701,18713,18719,18731,18743,18749,18757,18773,18787,18793,18797,18803,18839,18859,18869,18899,18911,18913,18917,18919,18947,18959,18973,18979,19001,19009,19013,19031,19037,19051,19069,19073,19079,19081,19087,19121,19139,19141,19157,19163,19181,19183,19207,19211,19213,19219,19231,19237,19249,19259,19267,19273,19289,19301,19309,19319,19333,19373,19379,19381,19387,19391,19403,19417,19421,19423,19427,19429,19433,19441,19447,19457,19463,19469,19471,19477,19483,19489,19501,19507,19531,19541,19543,19553,19559,19571,19577,19583,19597,19603,19609,19661,19681,19687,19697,19699,19709,19717,19727,19739,19751,19753,19759,19763,19777,19793,19801,19813,19819,19841,19843,19853,19861,19867,19889,19891,19913,19919,19927,19937,19949,19961,19963,19973,19979,19991,19993,19997,20011,20021,20023,20029,20047,20051,20063,20071,20089,20101,20107,20113,20117,20123,20129,20143,20147,20149,20161,20173,20177,20183,20201,20219,20231,20233,20249,20261,20269,20287,20297,20323,20327,20333,20341,20347,20353,20357,20359,20369,20389,20393,20399,20407,20411,20431,20441,20443,20477,20479,20483,20507,20509,20521,20533,20543,20549,20551,20563,20593,20599,20611,20627,20639,20641,20663,20681,20693,20707,20717,20719,20731,20743,20747,20749,20753,20759,20771,20773,20789,20807,20809,20849,20857,20873,20879,20887,20897,20899,20903,20921,20929,20939,20947,20959,20963,20981,20983,21001,21011,21013,21017,21019,21023,21031,21059,21061,21067,21089,21101,21107,21121,21139,21143,21149,21157,21163,21169,21179,21187,21191,21193,21211,21221,21227,21247,21269,21277,21283,21313,21317,21319,21323,21341,21347,21377,21379,21383,21391,21397,21401,21407,21419,21433,21467,21481,21487,21491,21493,21499,21503,21517,21521,21523,21529,21557,21559,21563,21569,21577,21587,21589,21599,21601,21611,21613,21617,21647,21649,21661,21673,21683,21701,21713,21727,21737,21739,21751,21757,21767,21773,21787,21799,21803,21817,21821,21839,21841,21851,21859,21863,21871,21881,21893,21911,21929,21937,21943,21961,21977,21991,21997,22003,22013,22027,22031,22037,22039,22051,22063,22067,22073,22079,22091,22093,22109,22111,22123,22129,22133,22147,22153,22157,22159,22171,22189,22193,22229,22247,22259,22271,22273,22277,22279,22283,22291,22303,22307,22343,22349,22367,22369,22381,22391,22397,22409,22433,22441,22447,22453,22469,22481,22483,22501,22511,22531,22541,22543,22549,22567,22571,22573,22613,22619,22621,22637,22639,22643,22651,22669,22679,22691,22697,22699,22709,22717,22721,22727,22739,22741,22751,22769,22777,22783,22787,22807,22811,22817,22853,22859,22861,22871,22877,22901,22907,22921,22937,22943,22961,22963,22973,22993,23003,23011,23017,23021,23027,23029,23039,23041,23053,23057,23059,23063,23071,23081,23087,23099,23117,23131,23143,23159,23167,23173,23189,23197,23201,23203,23209,23227,23251,23269,23279,23291,23293,23297,23311,23321,23327,23333,23339,23357,23369,23371,23399,23417,23431,23447,23459,23473,23497,23509,23531,23537,23539,23549,23557,23561,23563,23567,23581,23593,23599,23603,23609,23623,23627,23629,23633,23663,23669,23671,23677,23687,23689,23719,23741,23743,23747,23753,23761,23767,23773,23789,23801,23813,23819,23827,23831,23833,23857,23869,23873,23879,23887,23893,23899,23909,23911,23917,23929,23957,23971,23977,23981,23993,24001,24007,24019,24023,24029,24043,24049,24061,24071,24077,24083,24091,24097,24103,24107,24109,24113,24121,24133,24137,24151,24169,24179,24181,24197,24203,24223,24229,24239,24247,24251,24281]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primesTable_eq : primesTable = primes 24299 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primeList : PrimeList (24300 - 1) primesTable := by
  rw [primesTable_eq]
  exact primes_ok (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basePrimes : Nat.primeCounting (24300-1) = 2700 :=
  (primeCount_list primeList).trans (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev Checked (start base : ℕ) (queries : List (ℕ × ℕ)) : Prop :=
  validRows 262144 (segTab start 262144 primesTable) base queries = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary {start base stop endCount : ℕ} {queries : List (ℕ × ℕ)}
    (anchor : Fc 24300 start = base) (ok : Checked start base queries)
    (row : (262144, endCount) ∈ queries := by decide)
    (index : start + 262144 = stop := by decide) : Fc 24300 stop = endCount := by
  rw [← index]
  exact readBlock primeList (by decide) (by decide) anchor ok (262144, endCount) row

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point {start base arg n : ℕ} {queries : List (ℕ × ℕ)} (t f : ℕ)
    (anchor : Fc 24300 start = base) (ok : Checked start base queries)
    (row : (t, f) ∈ queries := by decide)
    (index : start + t = arg / 2 := by decide) (pos : 0 < arg := by decide)
    (lower : 24300 ≤ arg := by decide) (upper : arg - 1 < 24300^2 := by decide)
    (count : f + 2700 - 1 = n := by decide) : Nat.primeCounting' arg = n := by
  have hf : Fc 24300 (arg / 2) = f := index ▸ readBlock primeList (by decide) (by decide)
    anchor ok (t, f) row
  exact (strictRank (k := 24300) (by decide) pos upper lower hf basePrimes).trans count

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
open H1P2E H2Pop in
theorem readBlockK {k start base : ℕ} {PL : List ℕ}
    (valid : PrimeList (k - 1) PL) (hk : 3 ≤ k) (hkK : k ≤ 24300)
    (hA : 24300 ≤ 2 * start + 1) (hend : 2 * (start + 262144) < k ^ 2)
    (anchor : Fc 24300 start = base) {queries : List (ℕ × ℕ)}
    (checked : validRows 262144 (segTab start 262144 PL) base queries = true)
    (q : ℕ × ℕ) (present : q ∈ queries) : Fc 24300 (start + q.1) = q.2 := by
  have both := List.all_eq_true.mp checked q present
  change (decide (q.1 ≤ 262144) &&
    decide (base + ecnt (segTab start 262144 PL &&& (2 ^ q.1 - 1)) q.1 = q.2)) = true at both
  simp only [Bool.and_eq_true, decide_eq_true_eq] at both
  obtain ⟨within, value⟩ := both
  rw [Nat.and_two_pow_sub_one_eq_mod,
      ecnt_spec (N := 262144) (Nat.mod_lt _ (Nat.two_pow_pos _)) (within.trans (by decide)) within] at value
  rw [Fc_exact (A := start) (S := 262144) (t := q.1) (Y := 24300) valid hk (Or.inr ⟨hkK, hA, hend⟩) within, anchor]
  exact value

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundaryP {k : ℕ} {PL : List ℕ} (valid : PrimeList (k - 1) PL)
    {start base stop endCount : ℕ} {queries : List (ℕ × ℕ)}
    (anchor : Fc 24300 start = base) (ok : validRows 262144 (segTab start 262144 PL) base queries = true)
    (row : (262144, endCount) ∈ queries := by decide)
    (index : start + 262144 = stop := by decide) (hk : 3 ≤ k := by decide) (hkK : k ≤ 24300 := by decide)
    (hA : 24300 ≤ 2 * start + 1 := by decide) (hend : 2 * (start + 262144) < k ^ 2 := by decide) :
    Fc 24300 stop = endCount := by
  rw [← index]
  exact readBlockK valid hk hkK hA hend anchor ok (262144, endCount) row

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pointP {k : ℕ} {PL : List ℕ} (valid : PrimeList (k - 1) PL)
    {start base arg n : ℕ} {queries : List (ℕ × ℕ)} (t f : ℕ)
    (anchor : Fc 24300 start = base) (ok : validRows 262144 (segTab start 262144 PL) base queries = true)
    (row : (t, f) ∈ queries := by decide)
    (index : start + t = arg / 2 := by decide) (pos : 0 < arg := by decide)
    (lower : 24300 ≤ arg := by decide) (upper : arg - 1 < 24300^2 := by decide)
    (count : f + 2700 - 1 = n := by decide) (hk : 3 ≤ k := by decide) (hkK : k ≤ 24300 := by decide)
    (hA : 24300 ≤ 2 * start + 1 := by decide) (hend : 2 * (start + 262144) < k ^ 2 := by decide) :
    Nat.primeCounting' arg = n := by
  have hf : Fc 24300 (arg / 2) = f := index ▸ readBlockK valid hk hkK hA hend anchor ok (t, f) row
  exact (strictRank (k := 24300) (by decide) pos upper lower hf basePrimes).trans count

def primesT0 : List ℕ := primesTable.take 430

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primesT0_eq : primesT0 = primes 2999 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primeListT0 : PrimeList (3000 - 1) primesT0 := by
  rw [primesT0_eq]
  exact primes_ok (by decide) (by decide)

abbrev CheckedT0 (start base : ℕ) (queries : List (ℕ × ℕ)) : Prop :=
  validRows 262144 (segTab start 262144 primesT0) base queries = true

def primesT1 : List ℕ := primesTable.take 783

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primesT1_eq : primesT1 = primes 5999 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primeListT1 : PrimeList (6000 - 1) primesT1 := by
  rw [primesT1_eq]
  exact primes_ok (by decide) (by decide)

abbrev CheckedT1 (start base : ℕ) (queries : List (ℕ × ℕ)) : Prop :=
  validRows 262144 (segTab start 262144 primesT1) base queries = true

def primesT2 : List ℕ := primesTable.take 1117

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primesT2_eq : primesT2 = primes 8999 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primeListT2 : PrimeList (9000 - 1) primesT2 := by
  rw [primesT2_eq]
  exact primes_ok (by decide) (by decide)

abbrev CheckedT2 (start base : ℕ) (queries : List (ℕ × ℕ)) : Prop :=
  validRows 262144 (segTab start 262144 primesT2) base queries = true

def primesT3 : List ℕ := primesTable.take 1438

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primesT3_eq : primesT3 = primes 11999 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primeListT3 : PrimeList (12000 - 1) primesT3 := by
  rw [primesT3_eq]
  exact primes_ok (by decide) (by decide)

abbrev CheckedT3 (start base : ℕ) (queries : List (ℕ × ℕ)) : Prop :=
  validRows 262144 (segTab start 262144 primesT3) base queries = true

def primesT4 : List ℕ := primesTable.take 1754

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primesT4_eq : primesT4 = primes 14999 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primeListT4 : PrimeList (15000 - 1) primesT4 := by
  rw [primesT4_eq]
  exact primes_ok (by decide) (by decide)

abbrev CheckedT4 (start base : ℕ) (queries : List (ℕ × ℕ)) : Prop :=
  validRows 262144 (segTab start 262144 primesT4) base queries = true

def primesT5 : List ℕ := primesTable.take 2064

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primesT5_eq : primesT5 = primes 17999 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primeListT5 : PrimeList (18000 - 1) primesT5 := by
  rw [primesT5_eq]
  exact primes_ok (by decide) (by decide)

abbrev CheckedT5 (start base : ℕ) (queries : List (ℕ × ℕ)) : Prop :=
  validRows 262144 (segTab start 262144 primesT5) base queries = true

def primesT6 : List ℕ := primesTable.take 2360

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primesT6_eq : primesT6 = primes 20999 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primeListT6 : PrimeList (21000 - 1) primesT6 := by
  rw [primesT6_eq]
  exact primes_ok (by decide) (by decide)

abbrev CheckedT6 (start base : ℕ) (queries : List (ℕ × ℕ)) : Prop :=
  validRows 262144 (segTab start 262144 primesT6) base queries = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary0 : Fc 24300 0 = 0 := by simp [Fc]

def q0 : List (ℕ × ℕ) := [(262144,40691)]

def q1 : List (ℕ × ℕ) := [(262144,79326)]

def q2 : List (ℕ × ℕ) := [(262144,116569)]

def q3 : List (ℕ × ℕ) := [(262144,152912)]

def q4 : List (ℕ × ℕ) := [(262144,188609)]

def q5 : List (ℕ × ℕ) := [(262144,223850)]

def q6 : List (ℕ × ℕ) := [(262144,258679)]

def q7 : List (ℕ × ℕ) := [(262144,293248)]

def q8 : List (ℕ × ℕ) := [(29179,297063),(262144,327478)]

def q9 : List (ℕ × ℕ) := [(262144,361496)]

def q10 : List (ℕ × ℕ) := [(262144,395207)]

def q11 : List (ℕ × ℕ) := [(262144,428803)]

def q12 : List (ℕ × ℕ) := [(262144,462182)]

def q13 : List (ℕ × ℕ) := [(262144,495478)]

def q14 : List (ℕ × ℕ) := [(262144,528553)]

def q15 : List (ℕ × ℕ) := [(262144,561464)]

def q16 : List (ℕ × ℕ) := [(262144,594317)]

def q17 : List (ℕ × ℕ) := [(262144,626987)]

def q18 : List (ℕ × ℕ) := [(255478,658710),(262144,659527)]

def q19 : List (ℕ × ℕ) := [(262144,692017)]

def q20 : List (ℕ × ℕ) := [(262144,724429)]

def q21 : List (ℕ × ℕ) := [(262144,756702)]

def q22 : List (ℕ × ℕ) := [(262144,788953)]

def q23 : List (ℕ × ℕ) := [(262144,821050)]

def q24 : List (ℕ × ℕ) := [(262144,853033)]

def q25 : List (ℕ × ℕ) := [(262144,884943)]

def q26 : List (ℕ × ℕ) := [(262144,916853)]

def q27 : List (ℕ × ℕ) := [(262144,948652)]

def q28 : List (ℕ × ℕ) := [(262144,980330)]

def q29 : List (ℕ × ℕ) := [(262144,1012034)]

def q30 : List (ℕ × ℕ) := [(262144,1043625)]

def q31 : List (ℕ × ℕ) := [(262144,1075172)]

def q32 : List (ℕ × ℕ) := [(21108,1077750),(262144,1106677)]

def q33 : List (ℕ × ℕ) := [(262144,1138180)]

def q34 : List (ℕ × ℕ) := [(262144,1169568)]

def q35 : List (ℕ × ℕ) := [(262144,1200870)]

def q36 : List (ℕ × ℕ) := [(262144,1232099)]

def q37 : List (ℕ × ℕ) := [(262144,1263312)]

def q38 : List (ℕ × ℕ) := [(262144,1294407)]

def q39 : List (ℕ × ℕ) := [(262144,1325531)]

def q40 : List (ℕ × ℕ) := [(262144,1356683)]

def q41 : List (ℕ × ℕ) := [(262144,1387740)]

def q42 : List (ℕ × ℕ) := [(262144,1418585)]

def q43 : List (ℕ × ℕ) := [(262144,1449614)]

def q44 : List (ℕ × ℕ) := [(262144,1480474)]

def q45 : List (ℕ × ℕ) := [(262144,1511323)]

def q46 : List (ℕ × ℕ) := [(262144,1542179)]

def q47 : List (ℕ × ℕ) := [(69828,1550468),(262144,1572962)]

def q48 : List (ℕ × ℕ) := [(262144,1603611)]

def q49 : List (ℕ × ℕ) := [(262144,1634355)]

def q50 : List (ℕ × ℕ) := [(262144,1665077)]

def q51 : List (ℕ × ℕ) := [(262144,1695717)]

def q52 : List (ℕ × ℕ) := [(262144,1726341)]

def q53 : List (ℕ × ℕ) := [(262144,1756952)]

def q54 : List (ℕ × ℕ) := [(262144,1787409)]

def q55 : List (ℕ × ℕ) := [(262144,1817946)]

def q56 : List (ℕ × ℕ) := [(262144,1848381)]

def q57 : List (ℕ × ℕ) := [(262144,1879021)]

def q58 : List (ℕ × ℕ) := [(262144,1909455)]

def q59 : List (ℕ × ℕ) := [(262144,1939685)]

def q60 : List (ℕ × ℕ) := [(262144,1970042)]

def q61 : List (ℕ × ℕ) := [(262144,2000392)]

def q62 : List (ℕ × ℕ) := [(262144,2030700)]

def q63 : List (ℕ × ℕ) := [(262144,2060990)]

def q64 : List (ℕ × ℕ) := [(104201,2073026),(262144,2091163)]

def q65 : List (ℕ × ℕ) := [(262144,2121273)]

def q66 : List (ℕ × ℕ) := [(262144,2151353)]

def q67 : List (ℕ × ℕ) := [(262144,2181556)]

def q68 : List (ℕ × ℕ) := [(262144,2211656)]

def q69 : List (ℕ × ℕ) := [(262144,2241782)]

def q70 : List (ℕ × ℕ) := [(262144,2271884)]

def q71 : List (ℕ × ℕ) := [(262144,2301956)]

def q72 : List (ℕ × ℕ) := [(262144,2332019)]

def q73 : List (ℕ × ℕ) := [(262144,2362090)]

def q74 : List (ℕ × ℕ) := [(262144,2392191)]

def q75 : List (ℕ × ℕ) := [(262144,2422208)]

def q76 : List (ℕ × ℕ) := [(262144,2452159)]

def q77 : List (ℕ × ℕ) := [(262144,2482076)]

def q78 : List (ℕ × ℕ) := [(262144,2511895)]

def q79 : List (ℕ × ℕ) := [(262144,2541702)]

def q80 : List (ℕ × ℕ) := [(262144,2571598)]

def q81 : List (ℕ × ℕ) := [(262144,2601354)]

def q82 : List (ℕ × ℕ) := [(262144,2631206)]

def q83 : List (ℕ × ℕ) := [(87766,2641125),(262144,2660956)]

def q84 : List (ℕ × ℕ) := [(262144,2690694)]

def q85 : List (ℕ × ℕ) := [(262144,2720563)]

def q86 : List (ℕ × ℕ) := [(262144,2750425)]

def q87 : List (ℕ × ℕ) := [(262144,2780106)]

def q88 : List (ℕ × ℕ) := [(262144,2809810)]

def q89 : List (ℕ × ℕ) := [(262144,2839492)]

def q90 : List (ℕ × ℕ) := [(262144,2869071)]

def q91 : List (ℕ × ℕ) := [(262144,2898608)]

def q92 : List (ℕ × ℕ) := [(262144,2928184)]

def q93 : List (ℕ × ℕ) := [(262144,2957839)]

def q94 : List (ℕ × ℕ) := [(262144,2987536)]

def q95 : List (ℕ × ℕ) := [(262144,3017116)]

def q96 : List (ℕ × ℕ) := [(262144,3046726)]

def q97 : List (ℕ × ℕ) := [(262144,3076203)]

def q98 : List (ℕ × ℕ) := [(262144,3105771)]

def q99 : List (ℕ × ℕ) := [(262144,3135213)]

def q100 : List (ℕ × ℕ) := [(262144,3164712)]

def q101 : List (ℕ × ℕ) := [(262144,3194178)]

def q102 : List (ℕ × ℕ) := [(262144,3223590)]

def q103 : List (ℕ × ℕ) := [(241827,3250630),(262144,3252903)]

def q104 : List (ℕ × ℕ) := [(262144,3282332)]

def q105 : List (ℕ × ℕ) := [(262144,3311708)]

def q106 : List (ℕ × ℕ) := [(262144,3341186)]

def q107 : List (ℕ × ℕ) := [(262144,3370544)]

def q108 : List (ℕ × ℕ) := [(262144,3400005)]

def q109 : List (ℕ × ℕ) := [(262144,3429380)]

def q110 : List (ℕ × ℕ) := [(262144,3458604)]

def q111 : List (ℕ × ℕ) := [(262144,3487955)]

def q112 : List (ℕ × ℕ) := [(262144,3517217)]

def q113 : List (ℕ × ℕ) := [(262144,3546488)]

def q114 : List (ℕ × ℕ) := [(262144,3575737)]

def q115 : List (ℕ × ℕ) := [(262144,3605092)]

def q116 : List (ℕ × ℕ) := [(262144,3634241)]

def q117 : List (ℕ × ℕ) := [(262144,3663434)]

def q118 : List (ℕ × ℕ) := [(262144,3692697)]

def q119 : List (ℕ × ℕ) := [(262144,3721879)]

def q120 : List (ℕ × ℕ) := [(262144,3751057)]

def q121 : List (ℕ × ℕ) := [(262144,3780341)]

def q122 : List (ℕ × ℕ) := [(262144,3809479)]

def q123 : List (ℕ × ℕ) := [(262144,3838496)]

def q124 : List (ℕ × ℕ) := [(262144,3867667)]

def q125 : List (ℕ × ℕ) := [(262144,3896810)]

def q126 : List (ℕ × ℕ) := [(2812,3897142),(262144,3925999)]

def q127 : List (ℕ × ℕ) := [(262144,3955110)]

def q128 : List (ℕ × ℕ) := [(262144,3984243)]

def q129 : List (ℕ × ℕ) := [(262144,4013344)]

def q130 : List (ℕ × ℕ) := [(262144,4042362)]

def q131 : List (ℕ × ℕ) := [(262144,4071344)]

def q132 : List (ℕ × ℕ) := [(262144,4100503)]

def q133 : List (ℕ × ℕ) := [(262144,4129459)]

def q134 : List (ℕ × ℕ) := [(262144,4158449)]

def q135 : List (ℕ × ℕ) := [(262144,4187452)]

def q136 : List (ℕ × ℕ) := [(262144,4216450)]

def q137 : List (ℕ × ℕ) := [(262144,4245570)]

def q138 : List (ℕ × ℕ) := [(262144,4274487)]

def q139 : List (ℕ × ℕ) := [(262144,4303440)]

def q140 : List (ℕ × ℕ) := [(262144,4332412)]

def q141 : List (ℕ × ℕ) := [(262144,4361245)]

def q142 : List (ℕ × ℕ) := [(262144,4390141)]

def q143 : List (ℕ × ℕ) := [(262144,4419119)]

def q144 : List (ℕ × ℕ) := [(262144,4448123)]

def q145 : List (ℕ × ℕ) := [(262144,4476881)]

def q146 : List (ℕ × ℕ) := [(262144,4505706)]

def q147 : List (ℕ × ℕ) := [(262144,4534577)]

def q148 : List (ℕ × ℕ) := [(262144,4563408)]

def q149 : List (ℕ × ℕ) := [(115364,4576011),(262144,4592134)]

def q150 : List (ℕ × ℕ) := [(262144,4620986)]

def q151 : List (ℕ × ℕ) := [(262144,4649789)]

def q152 : List (ℕ × ℕ) := [(262144,4678495)]

def q153 : List (ℕ × ℕ) := [(262144,4707362)]

def q154 : List (ℕ × ℕ) := [(262144,4736379)]

def q155 : List (ℕ × ℕ) := [(262144,4765105)]

def q156 : List (ℕ × ℕ) := [(262144,4793826)]

def q157 : List (ℕ × ℕ) := [(262144,4822679)]

def q158 : List (ℕ × ℕ) := [(262144,4851331)]

def q159 : List (ℕ × ℕ) := [(262144,4880107)]

def q160 : List (ℕ × ℕ) := [(262144,4908770)]

def q161 : List (ℕ × ℕ) := [(262144,4937416)]

def q162 : List (ℕ × ℕ) := [(262144,4966164)]

def q163 : List (ℕ × ℕ) := [(262144,4994865)]

def q164 : List (ℕ × ℕ) := [(262144,5023544)]

def q165 : List (ℕ × ℕ) := [(262144,5052261)]

def q166 : List (ℕ × ℕ) := [(262144,5080870)]

def q167 : List (ℕ × ℕ) := [(262144,5109579)]

def q168 : List (ℕ × ℕ) := [(262144,5138159)]

def q169 : List (ℕ × ℕ) := [(262144,5166886)]

def q170 : List (ℕ × ℕ) := [(262144,5195433)]

def q171 : List (ℕ × ℕ) := [(262144,5224037)]

def q172 : List (ℕ × ℕ) := [(262144,5252672)]

def q173 : List (ℕ × ℕ) := [(262144,5281337)]

def q174 : List (ℕ × ℕ) := [(11020,5282543),(262144,5309982)]

def q175 : List (ℕ × ℕ) := [(262144,5338497)]

def q176 : List (ℕ × ℕ) := [(262144,5367083)]

def q177 : List (ℕ × ℕ) := [(262144,5395545)]

def q178 : List (ℕ × ℕ) := [(262144,5424088)]

def q179 : List (ℕ × ℕ) := [(262144,5452680)]

def q180 : List (ℕ × ℕ) := [(262144,5481337)]

def q181 : List (ℕ × ℕ) := [(262144,5509904)]

def q182 : List (ℕ × ℕ) := [(262144,5538454)]

def q183 : List (ℕ × ℕ) := [(262144,5566929)]

def q184 : List (ℕ × ℕ) := [(262144,5595482)]

def q185 : List (ℕ × ℕ) := [(262144,5624006)]

def q186 : List (ℕ × ℕ) := [(262144,5652521)]

def q187 : List (ℕ × ℕ) := [(262144,5681053)]

def q188 : List (ℕ × ℕ) := [(262144,5709426)]

def q189 : List (ℕ × ℕ) := [(262144,5737851)]

def q190 : List (ℕ × ℕ) := [(262144,5766326)]

def q191 : List (ℕ × ℕ) := [(262144,5794707)]

def q192 : List (ℕ × ℕ) := [(262144,5823154)]

def q193 : List (ℕ × ℕ) := [(262144,5851609)]

def q194 : List (ℕ × ℕ) := [(262144,5880108)]

def q195 : List (ℕ × ℕ) := [(262144,5908651)]

def q196 : List (ℕ × ℕ) := [(262144,5936992)]

def q197 : List (ℕ × ℕ) := [(262144,5965394)]

def q198 : List (ℕ × ℕ) := [(262144,5993944)]

def q199 : List (ℕ × ℕ) := [(169474,6012268),(262144,6022310)]

def q200 : List (ℕ × ℕ) := [(262144,6050697)]

def q201 : List (ℕ × ℕ) := [(262144,6079030)]

def q202 : List (ℕ × ℕ) := [(262144,6107333)]

def q203 : List (ℕ × ℕ) := [(262144,6135660)]

def q204 : List (ℕ × ℕ) := [(262144,6164151)]

def q205 : List (ℕ × ℕ) := [(262144,6192447)]

def q206 : List (ℕ × ℕ) := [(262144,6220998)]

def q207 : List (ℕ × ℕ) := [(262144,6249284)]

def q208 : List (ℕ × ℕ) := [(262144,6277694)]

def q209 : List (ℕ × ℕ) := [(262144,6306136)]

def q210 : List (ℕ × ℕ) := [(262144,6334222)]

def q211 : List (ℕ × ℕ) := [(262144,6362538)]

def q212 : List (ℕ × ℕ) := [(262144,6390697)]

def q213 : List (ℕ × ℕ) := [(262144,6419170)]

def q214 : List (ℕ × ℕ) := [(262144,6447355)]

def q215 : List (ℕ × ℕ) := [(262144,6475693)]

def q216 : List (ℕ × ℕ) := [(262144,6503828)]

def q217 : List (ℕ × ℕ) := [(262144,6532058)]

def q218 : List (ℕ × ℕ) := [(262144,6560212)]

def q219 : List (ℕ × ℕ) := [(262144,6588448)]

def q220 : List (ℕ × ℕ) := [(262144,6616652)]

def q221 : List (ℕ × ℕ) := [(262144,6645046)]

def q222 : List (ℕ × ℕ) := [(262144,6673214)]

def q223 : List (ℕ × ℕ) := [(262144,6701396)]

def q224 : List (ℕ × ℕ) := [(262144,6729664)]

def q225 : List (ℕ × ℕ) := [(262144,6757856)]

def q226 : List (ℕ × ℕ) := [(23973,6760431),(262144,6785934)]

def q227 : List (ℕ × ℕ) := [(262144,6814050)]

def q228 : List (ℕ × ℕ) := [(262144,6842341)]

def q229 : List (ℕ × ℕ) := [(262144,6870403)]

def q230 : List (ℕ × ℕ) := [(262144,6898600)]

def q231 : List (ℕ × ℕ) := [(262144,6926728)]

def q232 : List (ℕ × ℕ) := [(262144,6954885)]

def q233 : List (ℕ × ℕ) := [(262144,6982924)]

def q234 : List (ℕ × ℕ) := [(262144,7011108)]

def q235 : List (ℕ × ℕ) := [(262144,7039324)]

def q236 : List (ℕ × ℕ) := [(262144,7067531)]

def q237 : List (ℕ × ℕ) := [(262144,7095677)]

def q238 : List (ℕ × ℕ) := [(262144,7123795)]

def q239 : List (ℕ × ℕ) := [(262144,7151933)]

def q240 : List (ℕ × ℕ) := [(262144,7180084)]

def q241 : List (ℕ × ℕ) := [(262144,7208178)]

def q242 : List (ℕ × ℕ) := [(262144,7236242)]

def q243 : List (ℕ × ℕ) := [(262144,7264309)]

def q244 : List (ℕ × ℕ) := [(262144,7292394)]

def q245 : List (ℕ × ℕ) := [(262144,7320649)]

def q246 : List (ℕ × ℕ) := [(262144,7348777)]

def q247 : List (ℕ × ℕ) := [(262144,7376715)]

def q248 : List (ℕ × ℕ) := [(262144,7404669)]

def q249 : List (ℕ × ℕ) := [(262144,7432898)]

def q250 : List (ℕ × ℕ) := [(262144,7460895)]

def q251 : List (ℕ × ℕ) := [(262144,7488883)]

def q252 : List (ℕ × ℕ) := [(262144,7516909)]

def q253 : List (ℕ × ℕ) := [(53634,7522641),(262144,7544999)]

def q254 : List (ℕ × ℕ) := [(262144,7572886)]

def q255 : List (ℕ × ℕ) := [(262144,7600854)]

def q256 : List (ℕ × ℕ) := [(262144,7628928)]

def q257 : List (ℕ × ℕ) := [(262144,7657005)]

def q258 : List (ℕ × ℕ) := [(262144,7684875)]

def q259 : List (ℕ × ℕ) := [(262144,7712786)]

def q260 : List (ℕ × ℕ) := [(262144,7740944)]

def q261 : List (ℕ × ℕ) := [(262144,7768868)]

def q262 : List (ℕ × ℕ) := [(262144,7796843)]

def q263 : List (ℕ × ℕ) := [(262144,7824717)]

def q264 : List (ℕ × ℕ) := [(262144,7852687)]

def q265 : List (ℕ × ℕ) := [(262144,7880674)]

def q266 : List (ℕ × ℕ) := [(262144,7908704)]

def q267 : List (ℕ × ℕ) := [(262144,7936564)]

def q268 : List (ℕ × ℕ) := [(262144,7964385)]

def q269 : List (ℕ × ℕ) := [(262144,7992325)]

def q270 : List (ℕ × ℕ) := [(262144,8020351)]

def q271 : List (ℕ × ℕ) := [(262144,8048334)]

def q272 : List (ℕ × ℕ) := [(262144,8076344)]

def q273 : List (ℕ × ℕ) := [(262144,8104314)]

def q274 : List (ℕ × ℕ) := [(262144,8132267)]

def q275 : List (ℕ × ℕ) := [(262144,8160235)]

def q276 : List (ℕ × ℕ) := [(262144,8187927)]

def q277 : List (ℕ × ℕ) := [(262144,8215900)]

def q278 : List (ℕ × ℕ) := [(262144,8243863)]

def q279 : List (ℕ × ℕ) := [(262144,8271729)]

def q280 : List (ℕ × ℕ) := [(216741,8294860),(262144,8299631)]

def q281 : List (ℕ × ℕ) := [(262144,8327472)]

def q282 : List (ℕ × ℕ) := [(262144,8355341)]

def q283 : List (ℕ × ℕ) := [(262144,8383237)]

def q284 : List (ℕ × ℕ) := [(262144,8411024)]

def q285 : List (ℕ × ℕ) := [(262144,8438881)]

def q286 : List (ℕ × ℕ) := [(262144,8466668)]

def q287 : List (ℕ × ℕ) := [(262144,8494422)]

def q288 : List (ℕ × ℕ) := [(262144,8522254)]

def q289 : List (ℕ × ℕ) := [(262144,8550036)]

def q290 : List (ℕ × ℕ) := [(262144,8577709)]

def q291 : List (ℕ × ℕ) := [(262144,8605678)]

def q292 : List (ℕ × ℕ) := [(262144,8633462)]

def q293 : List (ℕ × ℕ) := [(262144,8661282)]

def q294 : List (ℕ × ℕ) := [(262144,8689159)]

def q295 : List (ℕ × ℕ) := [(262144,8716925)]

def q296 : List (ℕ × ℕ) := [(262144,8744747)]

def q297 : List (ℕ × ℕ) := [(262144,8772552)]

def q298 : List (ℕ × ℕ) := [(262144,8800370)]

def q299 : List (ℕ × ℕ) := [(262144,8828150)]

def q300 : List (ℕ × ℕ) := [(262144,8855893)]

def q301 : List (ℕ × ℕ) := [(262144,8883659)]

def q302 : List (ℕ × ℕ) := [(262144,8911267)]

def q303 : List (ℕ × ℕ) := [(262144,8939101)]

def q304 : List (ℕ × ℕ) := [(262144,8966871)]

def q305 : List (ℕ × ℕ) := [(262144,8994622)]

def q306 : List (ℕ × ℕ) := [(262144,9022533)]

def q307 : List (ℕ × ℕ) := [(262144,9050101)]

def q308 : List (ℕ × ℕ) := [(212789,9072581),(262144,9077795)]

def q309 : List (ℕ × ℕ) := [(262144,9105522)]

def q310 : List (ℕ × ℕ) := [(262144,9133274)]

def q311 : List (ℕ × ℕ) := [(262144,9161132)]

def q312 : List (ℕ × ℕ) := [(262144,9188851)]

def q313 : List (ℕ × ℕ) := [(262144,9216572)]

def q314 : List (ℕ × ℕ) := [(262144,9244209)]

def q315 : List (ℕ × ℕ) := [(262144,9271757)]

def q316 : List (ℕ × ℕ) := [(262144,9299448)]

def q317 : List (ℕ × ℕ) := [(262144,9327270)]

def q318 : List (ℕ × ℕ) := [(262144,9354988)]

def q319 : List (ℕ × ℕ) := [(262144,9382701)]

def q320 : List (ℕ × ℕ) := [(262144,9410366)]

def q321 : List (ℕ × ℕ) := [(262144,9438032)]

def q322 : List (ℕ × ℕ) := [(262144,9465753)]

def q323 : List (ℕ × ℕ) := [(262144,9493522)]

def q324 : List (ℕ × ℕ) := [(262144,9521233)]

def q325 : List (ℕ × ℕ) := [(262144,9548793)]

def q326 : List (ℕ × ℕ) := [(262144,9576614)]

def q327 : List (ℕ × ℕ) := [(262144,9604244)]

def q328 : List (ℕ × ℕ) := [(262144,9631882)]

def q329 : List (ℕ × ℕ) := [(262144,9659504)]

def q330 : List (ℕ × ℕ) := [(262144,9687232)]

def q331 : List (ℕ × ℕ) := [(262144,9714874)]

def q332 : List (ℕ × ℕ) := [(262144,9742427)]

def q333 : List (ℕ × ℕ) := [(262144,9769981)]

def q334 : List (ℕ × ℕ) := [(262144,9797717)]

def q335 : List (ℕ × ℕ) := [(262144,9825330)]

def q336 : List (ℕ × ℕ) := [(261107,9852785),(262144,9852900)]

def q337 : List (ℕ × ℕ) := [(262144,9880658)]

def q338 : List (ℕ × ℕ) := [(262144,9908218)]

def q339 : List (ℕ × ℕ) := [(262144,9935984)]

def q340 : List (ℕ × ℕ) := [(262144,9963432)]

def q341 : List (ℕ × ℕ) := [(262144,9991037)]

def q342 : List (ℕ × ℕ) := [(262144,10018816)]

def q343 : List (ℕ × ℕ) := [(262144,10046338)]

def q344 : List (ℕ × ℕ) := [(262144,10073785)]

def q345 : List (ℕ × ℕ) := [(262144,10101275)]

def q346 : List (ℕ × ℕ) := [(262144,10128798)]

def q347 : List (ℕ × ℕ) := [(262144,10156243)]

def q348 : List (ℕ × ℕ) := [(262144,10183676)]

def q349 : List (ℕ × ℕ) := [(262144,10211240)]

def q350 : List (ℕ × ℕ) := [(262144,10238861)]

def q351 : List (ℕ × ℕ) := [(262144,10266512)]

def q352 : List (ℕ × ℕ) := [(262144,10294094)]

def q353 : List (ℕ × ℕ) := [(262144,10321723)]

def q354 : List (ℕ × ℕ) := [(262144,10349236)]

def q355 : List (ℕ × ℕ) := [(262144,10376790)]

def q356 : List (ℕ × ℕ) := [(262144,10404276)]

def q357 : List (ℕ × ℕ) := [(262144,10431815)]

def q358 : List (ℕ × ℕ) := [(262144,10459363)]

def q359 : List (ℕ × ℕ) := [(262144,10486781)]

def q360 : List (ℕ × ℕ) := [(262144,10514371)]

def q361 : List (ℕ × ℕ) := [(262144,10541809)]

def q362 : List (ℕ × ℕ) := [(262144,10569392)]

def q363 : List (ℕ × ℕ) := [(262144,10596820)]

def q364 : List (ℕ × ℕ) := [(262144,10624210)]

def q365 : List (ℕ × ℕ) := [(70869,10631614),(262144,10651531)]

def q366 : List (ℕ × ℕ) := [(262144,10679057)]

def q367 : List (ℕ × ℕ) := [(262144,10706576)]

def q368 : List (ℕ × ℕ) := [(262144,10733987)]

def q369 : List (ℕ × ℕ) := [(262144,10761639)]

def q370 : List (ℕ × ℕ) := [(262144,10789152)]

def q371 : List (ℕ × ℕ) := [(262144,10816727)]

def q372 : List (ℕ × ℕ) := [(262144,10844105)]

def q373 : List (ℕ × ℕ) := [(262144,10871587)]

def q374 : List (ℕ × ℕ) := [(262144,10898892)]

def q375 : List (ℕ × ℕ) := [(262144,10926302)]

def q376 : List (ℕ × ℕ) := [(262144,10953648)]

def q377 : List (ℕ × ℕ) := [(262144,10980936)]

def q378 : List (ℕ × ℕ) := [(262144,11008536)]

def q379 : List (ℕ × ℕ) := [(262144,11035856)]

def q380 : List (ℕ × ℕ) := [(262144,11063308)]

def q381 : List (ℕ × ℕ) := [(262144,11090922)]

def q382 : List (ℕ × ℕ) := [(262144,11118266)]

def q383 : List (ℕ × ℕ) := [(262144,11145681)]

def q384 : List (ℕ × ℕ) := [(262144,11173093)]

def q385 : List (ℕ × ℕ) := [(262144,11200534)]

def q386 : List (ℕ × ℕ) := [(262144,11227890)]

def q387 : List (ℕ × ℕ) := [(262144,11255356)]

def q388 : List (ℕ × ℕ) := [(262144,11282745)]

def q389 : List (ℕ × ℕ) := [(262144,11310117)]

def q390 : List (ℕ × ℕ) := [(262144,11337581)]

def q391 : List (ℕ × ℕ) := [(262144,11364953)]

def q392 : List (ℕ × ℕ) := [(262144,11392289)]

def q393 : List (ℕ × ℕ) := [(129712,11405867),(262144,11419688)]

def q394 : List (ℕ × ℕ) := [(262144,11447090)]

def q395 : List (ℕ × ℕ) := [(262144,11474539)]

def q396 : List (ℕ × ℕ) := [(262144,11501895)]

def q397 : List (ℕ × ℕ) := [(262144,11529188)]

def q398 : List (ℕ × ℕ) := [(262144,11556524)]

def q399 : List (ℕ × ℕ) := [(262144,11584059)]

def q400 : List (ℕ × ℕ) := [(262144,11611386)]

def q401 : List (ℕ × ℕ) := [(262144,11638644)]

def q402 : List (ℕ × ℕ) := [(262144,11666006)]

def q403 : List (ℕ × ℕ) := [(262144,11693403)]

def q404 : List (ℕ × ℕ) := [(262144,11720707)]

def q405 : List (ℕ × ℕ) := [(262144,11747956)]

def q406 : List (ℕ × ℕ) := [(262144,11775389)]

def q407 : List (ℕ × ℕ) := [(262144,11802573)]

def q408 : List (ℕ × ℕ) := [(262144,11829877)]

def q409 : List (ℕ × ℕ) := [(262144,11857384)]

def q410 : List (ℕ × ℕ) := [(262144,11884744)]

def q411 : List (ℕ × ℕ) := [(262144,11912035)]

def q412 : List (ℕ × ℕ) := [(262144,11939378)]

def q413 : List (ℕ × ℕ) := [(262144,11966567)]

def q414 : List (ℕ × ℕ) := [(262144,11993922)]

def q415 : List (ℕ × ℕ) := [(262144,12021191)]

def q416 : List (ℕ × ℕ) := [(262144,12048452)]

def q417 : List (ℕ × ℕ) := [(262144,12075780)]

def q418 : List (ℕ × ℕ) := [(262144,12103060)]

def q419 : List (ℕ × ℕ) := [(262144,12130300)]

def q420 : List (ℕ × ℕ) := [(262144,12157526)]

def q421 : List (ℕ × ℕ) := [(145084,12172628),(262144,12184825)]

def q422 : List (ℕ × ℕ) := [(262144,12212092)]

def q423 : List (ℕ × ℕ) := [(262144,12239492)]

def q424 : List (ℕ × ℕ) := [(262144,12266738)]

def q425 : List (ℕ × ℕ) := [(262144,12294132)]

def q426 : List (ℕ × ℕ) := [(262144,12321431)]

def q427 : List (ℕ × ℕ) := [(262144,12348795)]

def q428 : List (ℕ × ℕ) := [(262144,12375938)]

def q429 : List (ℕ × ℕ) := [(262144,12403144)]

def q430 : List (ℕ × ℕ) := [(262144,12430392)]

def q431 : List (ℕ × ℕ) := [(262144,12457678)]

def q432 : List (ℕ × ℕ) := [(262144,12484932)]

def q433 : List (ℕ × ℕ) := [(262144,12512189)]

def q434 : List (ℕ × ℕ) := [(262144,12539215)]

def q435 : List (ℕ × ℕ) := [(262144,12566532)]

def q436 : List (ℕ × ℕ) := [(262144,12593869)]

def q437 : List (ℕ × ℕ) := [(262144,12620958)]

def q438 : List (ℕ × ℕ) := [(262144,12648295)]

def q439 : List (ℕ × ℕ) := [(262144,12675607)]

def q440 : List (ℕ × ℕ) := [(262144,12702840)]

def q441 : List (ℕ × ℕ) := [(262144,12730123)]

def q442 : List (ℕ × ℕ) := [(262144,12757284)]

def q443 : List (ℕ × ℕ) := [(262144,12784465)]

def q444 : List (ℕ × ℕ) := [(262144,12811554)]

def q445 : List (ℕ × ℕ) := [(262144,12838672)]

def q446 : List (ℕ × ℕ) := [(262144,12865806)]

def q447 : List (ℕ × ℕ) := [(262144,12893156)]

def q448 : List (ℕ × ℕ) := [(262144,12920435)]

def q449 : List (ℕ × ℕ) := [(89281,12929712),(262144,12947542)]

def q450 : List (ℕ × ℕ) := [(262144,12974759)]

def q451 : List (ℕ × ℕ) := [(262144,13002082)]

def q452 : List (ℕ × ℕ) := [(262144,13029263)]

def q453 : List (ℕ × ℕ) := [(262144,13056615)]

def q454 : List (ℕ × ℕ) := [(262144,13083829)]

def q455 : List (ℕ × ℕ) := [(262144,13110952)]

def q456 : List (ℕ × ℕ) := [(262144,13138139)]

def q457 : List (ℕ × ℕ) := [(262144,13165316)]

def q458 : List (ℕ × ℕ) := [(262144,13192619)]

def q459 : List (ℕ × ℕ) := [(262144,13219802)]

def q460 : List (ℕ × ℕ) := [(262144,13246881)]

def q461 : List (ℕ × ℕ) := [(262144,13274019)]

def q462 : List (ℕ × ℕ) := [(262144,13301009)]

def q463 : List (ℕ × ℕ) := [(262144,13328218)]

def q464 : List (ℕ × ℕ) := [(262144,13355270)]

def q465 : List (ℕ × ℕ) := [(262144,13382387)]

def q466 : List (ℕ × ℕ) := [(262144,13409776)]

def q467 : List (ℕ × ℕ) := [(262144,13436984)]

def q468 : List (ℕ × ℕ) := [(262144,13464093)]

def q469 : List (ℕ × ℕ) := [(262144,13491086)]

def q470 : List (ℕ × ℕ) := [(262144,13518277)]

def q471 : List (ℕ × ℕ) := [(262144,13545382)]

def q472 : List (ℕ × ℕ) := [(262144,13572447)]

def q473 : List (ℕ × ℕ) := [(262144,13599667)]

def q474 : List (ℕ × ℕ) := [(262144,13626772)]

def q475 : List (ℕ × ℕ) := [(262144,13653946)]

def q476 : List (ℕ × ℕ) := [(203691,13675015),(262144,13680992)]

def q477 : List (ℕ × ℕ) := [(262144,13708152)]

def q478 : List (ℕ × ℕ) := [(262144,13735305)]

def q479 : List (ℕ × ℕ) := [(262144,13762474)]

def q480 : List (ℕ × ℕ) := [(262144,13789462)]

def q481 : List (ℕ × ℕ) := [(262144,13816523)]

def q482 : List (ℕ × ℕ) := [(262144,13843573)]

def q483 : List (ℕ × ℕ) := [(262144,13870672)]

def q484 : List (ℕ × ℕ) := [(262144,13897803)]

def q485 : List (ℕ × ℕ) := [(262144,13924953)]

def q486 : List (ℕ × ℕ) := [(262144,13951990)]

def q487 : List (ℕ × ℕ) := [(262144,13979208)]

def q488 : List (ℕ × ℕ) := [(262144,14006214)]

def q489 : List (ℕ × ℕ) := [(262144,14033116)]

def q490 : List (ℕ × ℕ) := [(262144,14060297)]

def q491 : List (ℕ × ℕ) := [(262144,14087403)]

def q492 : List (ℕ × ℕ) := [(262144,14114421)]

def q493 : List (ℕ × ℕ) := [(262144,14141517)]

def q494 : List (ℕ × ℕ) := [(262144,14168662)]

def q495 : List (ℕ × ℕ) := [(262144,14195622)]

def q496 : List (ℕ × ℕ) := [(262144,14222638)]

def q497 : List (ℕ × ℕ) := [(262144,14249742)]

def q498 : List (ℕ × ℕ) := [(262144,14276875)]

def q499 : List (ℕ × ℕ) := [(262144,14303984)]

def q500 : List (ℕ × ℕ) := [(262144,14331130)]

def q501 : List (ℕ × ℕ) := [(262144,14358165)]

def q502 : List (ℕ × ℕ) := [(262144,14384996)]

def q503 : List (ℕ × ℕ) := [(206182,14406131),(262144,14411969)]

def q504 : List (ℕ × ℕ) := [(262144,14438943)]

def q505 : List (ℕ × ℕ) := [(262144,14466055)]

def q506 : List (ℕ × ℕ) := [(262144,14493299)]

def q507 : List (ℕ × ℕ) := [(262144,14520299)]

def q508 : List (ℕ × ℕ) := [(262144,14547098)]

def q509 : List (ℕ × ℕ) := [(262144,14574111)]

def q510 : List (ℕ × ℕ) := [(262144,14601167)]

def q511 : List (ℕ × ℕ) := [(262144,14628144)]

def q512 : List (ℕ × ℕ) := [(262144,14655245)]

def q513 : List (ℕ × ℕ) := [(262144,14682294)]

def q514 : List (ℕ × ℕ) := [(262144,14709128)]

def q515 : List (ℕ × ℕ) := [(262144,14736119)]

def q516 : List (ℕ × ℕ) := [(262144,14763027)]

def q517 : List (ℕ × ℕ) := [(262144,14789875)]

def q518 : List (ℕ × ℕ) := [(262144,14816904)]

def q519 : List (ℕ × ℕ) := [(262144,14844065)]

def q520 : List (ℕ × ℕ) := [(262144,14870933)]

def q521 : List (ℕ × ℕ) := [(262144,14897896)]

def q522 : List (ℕ × ℕ) := [(262144,14925007)]

def q523 : List (ℕ × ℕ) := [(262144,14952116)]

def q524 : List (ℕ × ℕ) := [(262144,14979037)]

def q525 : List (ℕ × ℕ) := [(262144,15006102)]

def q526 : List (ℕ × ℕ) := [(262144,15032991)]

def q527 : List (ℕ × ℕ) := [(262144,15060051)]

def q528 : List (ℕ × ℕ) := [(262144,15086968)]

def q529 : List (ℕ × ℕ) := [(262144,15114084)]

def q530 : List (ℕ × ℕ) := [(73896,15121619),(262144,15141005)]

def q531 : List (ℕ × ℕ) := [(262144,15167796)]

def q532 : List (ℕ × ℕ) := [(262144,15194758)]

def q533 : List (ℕ × ℕ) := [(262144,15221804)]

def q534 : List (ℕ × ℕ) := [(262144,15248801)]

def q535 : List (ℕ × ℕ) := [(262144,15275711)]

def q536 : List (ℕ × ℕ) := [(262144,15302753)]

def q537 : List (ℕ × ℕ) := [(262144,15329679)]

def q538 : List (ℕ × ℕ) := [(262144,15356626)]

def q539 : List (ℕ × ℕ) := [(262144,15383519)]

def q540 : List (ℕ × ℕ) := [(262144,15410478)]

def q541 : List (ℕ × ℕ) := [(262144,15437386)]

def q542 : List (ℕ × ℕ) := [(262144,15464200)]

def q543 : List (ℕ × ℕ) := [(262144,15490968)]

def q544 : List (ℕ × ℕ) := [(262144,15517959)]

def q545 : List (ℕ × ℕ) := [(262144,15544860)]

def q546 : List (ℕ × ℕ) := [(262144,15571682)]

def q547 : List (ℕ × ℕ) := [(262144,15598749)]

def q548 : List (ℕ × ℕ) := [(262144,15625629)]

def q549 : List (ℕ × ℕ) := [(262144,15652479)]

def q550 : List (ℕ × ℕ) := [(262144,15679546)]

def q551 : List (ℕ × ℕ) := [(262144,15706379)]

def q552 : List (ℕ × ℕ) := [(262144,15733428)]

def q553 : List (ℕ × ℕ) := [(262144,15760173)]

def q554 : List (ℕ × ℕ) := [(262144,15787082)]

def q555 : List (ℕ × ℕ) := [(262144,15813981)]

def q556 : List (ℕ × ℕ) := [(55288,15819633),(262144,15840994)]

def q557 : List (ℕ × ℕ) := [(262144,15867920)]

def q558 : List (ℕ × ℕ) := [(262144,15894808)]

def q559 : List (ℕ × ℕ) := [(262144,15921639)]

def q560 : List (ℕ × ℕ) := [(262144,15948593)]

def q561 : List (ℕ × ℕ) := [(262144,15975552)]

def q562 : List (ℕ × ℕ) := [(262144,16002324)]

def q563 : List (ℕ × ℕ) := [(262144,16029171)]

def q564 : List (ℕ × ℕ) := [(262144,16056072)]

def q565 : List (ℕ × ℕ) := [(262144,16082984)]

def q566 : List (ℕ × ℕ) := [(262144,16109873)]

def q567 : List (ℕ × ℕ) := [(262144,16136686)]

def q568 : List (ℕ × ℕ) := [(262144,16163559)]

def q569 : List (ℕ × ℕ) := [(262144,16190346)]

def q570 : List (ℕ × ℕ) := [(262144,16217184)]

def q571 : List (ℕ × ℕ) := [(262144,16244147)]

def q572 : List (ℕ × ℕ) := [(262144,16271011)]

def q573 : List (ℕ × ℕ) := [(262144,16297965)]

def q574 : List (ℕ × ℕ) := [(262144,16324833)]

def q575 : List (ℕ × ℕ) := [(262144,16351676)]

def q576 : List (ℕ × ℕ) := [(262144,16378467)]

def q577 : List (ℕ × ℕ) := [(262144,16405266)]

def q578 : List (ℕ × ℕ) := [(262144,16432099)]

def q579 : List (ℕ × ℕ) := [(262144,16458763)]

def q580 : List (ℕ × ℕ) := [(262144,16485733)]

def q581 : List (ℕ × ℕ) := [(132821,16499383),(262144,16512672)]

def q582 : List (ℕ × ℕ) := [(262144,16539488)]

def q583 : List (ℕ × ℕ) := [(262144,16566346)]

def q584 : List (ℕ × ℕ) := [(262144,16593149)]

def q585 : List (ℕ × ℕ) := [(262144,16620056)]

def q586 : List (ℕ × ℕ) := [(262144,16646827)]

def q587 : List (ℕ × ℕ) := [(262144,16673813)]

def q588 : List (ℕ × ℕ) := [(262144,16700723)]

def q589 : List (ℕ × ℕ) := [(262144,16727524)]

def q590 : List (ℕ × ℕ) := [(262144,16754396)]

def q591 : List (ℕ × ℕ) := [(262144,16781171)]

def q592 : List (ℕ × ℕ) := [(262144,16807906)]

def q593 : List (ℕ × ℕ) := [(262144,16834639)]

def q594 : List (ℕ × ℕ) := [(262144,16861449)]

def q595 : List (ℕ × ℕ) := [(262144,16888347)]

def q596 : List (ℕ × ℕ) := [(262144,16915179)]

def q597 : List (ℕ × ℕ) := [(262144,16941909)]

def q598 : List (ℕ × ℕ) := [(262144,16968758)]

def q599 : List (ℕ × ℕ) := [(262144,16995587)]

def q600 : List (ℕ × ℕ) := [(262144,17022268)]

def q601 : List (ℕ × ℕ) := [(262144,17049090)]

def q602 : List (ℕ × ℕ) := [(262144,17075838)]

def q603 : List (ℕ × ℕ) := [(262144,17102627)]

def q604 : List (ℕ × ℕ) := [(262144,17129408)]

def q605 : List (ℕ × ℕ) := [(262144,17156188)]

def q606 : List (ℕ × ℕ) := [(36846,17159934),(262144,17183006)]

def q607 : List (ℕ × ℕ) := [(262144,17209665)]

def q608 : List (ℕ × ℕ) := [(262144,17236328)]

def q609 : List (ℕ × ℕ) := [(262144,17263095)]

def q610 : List (ℕ × ℕ) := [(262144,17289833)]

def q611 : List (ℕ × ℕ) := [(262144,17316732)]

def q612 : List (ℕ × ℕ) := [(262144,17343441)]

def q613 : List (ℕ × ℕ) := [(262144,17370083)]

def q614 : List (ℕ × ℕ) := [(262144,17396841)]

def q615 : List (ℕ × ℕ) := [(262144,17423613)]

def q616 : List (ℕ × ℕ) := [(262144,17450335)]

def q617 : List (ℕ × ℕ) := [(262144,17477232)]

def q618 : List (ℕ × ℕ) := [(262144,17503827)]

def q619 : List (ℕ × ℕ) := [(262144,17530664)]

def q620 : List (ℕ × ℕ) := [(262144,17557430)]

def q621 : List (ℕ × ℕ) := [(262144,17584186)]

def q622 : List (ℕ × ℕ) := [(262144,17611018)]

def q623 : List (ℕ × ℕ) := [(262144,17637668)]

def q624 : List (ℕ × ℕ) := [(262144,17664412)]

def q625 : List (ℕ × ℕ) := [(262144,17691199)]

def q626 : List (ℕ × ℕ) := [(262144,17717837)]

def q627 : List (ℕ × ℕ) := [(262144,17744541)]

def q628 : List (ℕ × ℕ) := [(262144,17771445)]

def q629 : List (ℕ × ℕ) := [(262144,17797996)]

def q630 : List (ℕ × ℕ) := [(20624,17800064),(262144,17824650)]

def q631 : List (ℕ × ℕ) := [(262144,17851423)]

def q632 : List (ℕ × ℕ) := [(262144,17878117)]

def q633 : List (ℕ × ℕ) := [(262144,17904748)]

def q634 : List (ℕ × ℕ) := [(262144,17931666)]

def q635 : List (ℕ × ℕ) := [(262144,17958262)]

def q636 : List (ℕ × ℕ) := [(262144,17984992)]

def q637 : List (ℕ × ℕ) := [(262144,18011657)]

def q638 : List (ℕ × ℕ) := [(262144,18038478)]

def q639 : List (ℕ × ℕ) := [(262144,18065229)]

def q640 : List (ℕ × ℕ) := [(262144,18091792)]

def q641 : List (ℕ × ℕ) := [(262144,18118527)]

def q642 : List (ℕ × ℕ) := [(262144,18145171)]

def q643 : List (ℕ × ℕ) := [(262144,18171935)]

def q644 : List (ℕ × ℕ) := [(262144,18198524)]

def q645 : List (ℕ × ℕ) := [(262144,18225169)]

def q646 : List (ℕ × ℕ) := [(262144,18251992)]

def q647 : List (ℕ × ℕ) := [(262144,18278633)]

def q648 : List (ℕ × ℕ) := [(262144,18305400)]

def q649 : List (ℕ × ℕ) := [(262144,18332159)]

def q650 : List (ℕ × ℕ) := [(262144,18358781)]

def q651 : List (ℕ × ℕ) := [(262144,18385578)]

def q652 : List (ℕ × ℕ) := [(262144,18412272)]

def q653 : List (ℕ × ℕ) := [(72547,18419642),(262144,18438824)]

def q654 : List (ℕ × ℕ) := [(262144,18465508)]

def q655 : List (ℕ × ℕ) := [(262144,18492283)]

def q656 : List (ℕ × ℕ) := [(262144,18519085)]

def q657 : List (ℕ × ℕ) := [(262144,18545676)]

def q658 : List (ℕ × ℕ) := [(262144,18572239)]

def q659 : List (ℕ × ℕ) := [(262144,18598986)]

def q660 : List (ℕ × ℕ) := [(262144,18625682)]

def q661 : List (ℕ × ℕ) := [(262144,18652289)]

def q662 : List (ℕ × ℕ) := [(262144,18678884)]

def q663 : List (ℕ × ℕ) := [(262144,18705448)]

def q664 : List (ℕ × ℕ) := [(262144,18732002)]

def q665 : List (ℕ × ℕ) := [(262144,18758719)]

def q666 : List (ℕ × ℕ) := [(262144,18785478)]

def q667 : List (ℕ × ℕ) := [(262144,18812233)]

def q668 : List (ℕ × ℕ) := [(262144,18838813)]

def q669 : List (ℕ × ℕ) := [(262144,18865519)]

def q670 : List (ℕ × ℕ) := [(262144,18892045)]

def q671 : List (ℕ × ℕ) := [(262144,18918608)]

def q672 : List (ℕ × ℕ) := [(262144,18945365)]

def q673 : List (ℕ × ℕ) := [(262144,18971999)]

def q674 : List (ℕ × ℕ) := [(262144,18998630)]

def q675 : List (ℕ × ℕ) := [(191370,19018123),(262144,19025325)]

def q676 : List (ℕ × ℕ) := [(262144,19051906)]

def q677 : List (ℕ × ℕ) := [(262144,19078586)]

def q678 : List (ℕ × ℕ) := [(262144,19105180)]

def q679 : List (ℕ × ℕ) := [(262144,19131813)]

def q680 : List (ℕ × ℕ) := [(262144,19158382)]

def q681 : List (ℕ × ℕ) := [(262144,19185006)]

def q682 : List (ℕ × ℕ) := [(262144,19211650)]

def q683 : List (ℕ × ℕ) := [(262144,19238188)]

def q684 : List (ℕ × ℕ) := [(262144,19264916)]

def q685 : List (ℕ × ℕ) := [(262144,19291424)]

def q686 : List (ℕ × ℕ) := [(262144,19317848)]

def q687 : List (ℕ × ℕ) := [(262144,19344376)]

def q688 : List (ℕ × ℕ) := [(262144,19371041)]

def q689 : List (ℕ × ℕ) := [(262144,19397742)]

def q690 : List (ℕ × ℕ) := [(262144,19424327)]

def q691 : List (ℕ × ℕ) := [(262144,19450835)]

def q692 : List (ℕ × ℕ) := [(262144,19477611)]

def q693 : List (ℕ × ℕ) := [(262144,19504184)]

def q694 : List (ℕ × ℕ) := [(262144,19530750)]

def q695 : List (ℕ × ℕ) := [(262144,19557222)]

def q696 : List (ℕ × ℕ) := [(262144,19583953)]

def q697 : List (ℕ × ℕ) := [(109772,19595149),(262144,19610510)]

def q698 : List (ℕ × ℕ) := [(262144,19637224)]

def q699 : List (ℕ × ℕ) := [(262144,19663820)]

def q700 : List (ℕ × ℕ) := [(262144,19690429)]

def q701 : List (ℕ × ℕ) := [(262144,19717026)]

def q702 : List (ℕ × ℕ) := [(262144,19743496)]

def q703 : List (ℕ × ℕ) := [(262144,19770047)]

def q704 : List (ℕ × ℕ) := [(262144,19796553)]

def q705 : List (ℕ × ℕ) := [(262144,19823119)]

def q706 : List (ℕ × ℕ) := [(262144,19849665)]

def q707 : List (ℕ × ℕ) := [(262144,19876138)]

def q708 : List (ℕ × ℕ) := [(262144,19902633)]

def q709 : List (ℕ × ℕ) := [(262144,19929314)]

def q710 : List (ℕ × ℕ) := [(262144,19955787)]

def q711 : List (ℕ × ℕ) := [(262144,19982301)]

def q712 : List (ℕ × ℕ) := [(262144,20008984)]

def q713 : List (ℕ × ℕ) := [(262144,20035491)]

def q714 : List (ℕ × ℕ) := [(262144,20062206)]

def q715 : List (ℕ × ℕ) := [(262144,20088877)]

def q716 : List (ℕ × ℕ) := [(262144,20115456)]

def q717 : List (ℕ × ℕ) := [(262144,20142008)]

def q718 : List (ℕ × ℕ) := [(86495,20150826),(262144,20168673)]

def q719 : List (ℕ × ℕ) := [(262144,20195204)]

def q720 : List (ℕ × ℕ) := [(262144,20221912)]

def q721 : List (ℕ × ℕ) := [(262144,20248588)]

def q722 : List (ℕ × ℕ) := [(262144,20275092)]

def q723 : List (ℕ × ℕ) := [(262144,20301616)]

def q724 : List (ℕ × ℕ) := [(262144,20328207)]

def q725 : List (ℕ × ℕ) := [(262144,20354865)]

def q726 : List (ℕ × ℕ) := [(262144,20381432)]

def q727 : List (ℕ × ℕ) := [(262144,20407978)]

def q728 : List (ℕ × ℕ) := [(262144,20434415)]

def q729 : List (ℕ × ℕ) := [(262144,20461021)]

def q730 : List (ℕ × ℕ) := [(262144,20487570)]

def q731 : List (ℕ × ℕ) := [(262144,20514070)]

def q732 : List (ℕ × ℕ) := [(262144,20540582)]

def q733 : List (ℕ × ℕ) := [(262144,20567029)]

def q734 : List (ℕ × ℕ) := [(262144,20593526)]

def q735 : List (ℕ × ℕ) := [(262144,20619987)]

def q736 : List (ℕ × ℕ) := [(262144,20646421)]

def q737 : List (ℕ × ℕ) := [(262144,20672956)]

def q738 : List (ℕ × ℕ) := [(122546,20685390),(262144,20699560)]

def q739 : List (ℕ × ℕ) := [(262144,20726104)]

def q740 : List (ℕ × ℕ) := [(262144,20752621)]

def q741 : List (ℕ × ℕ) := [(262144,20779048)]

def q742 : List (ℕ × ℕ) := [(262144,20805608)]

def q743 : List (ℕ × ℕ) := [(262144,20832014)]

def q744 : List (ℕ × ℕ) := [(262144,20858397)]

def q745 : List (ℕ × ℕ) := [(262144,20884907)]

def q746 : List (ℕ × ℕ) := [(262144,20911423)]

def q747 : List (ℕ × ℕ) := [(262144,20938029)]

def q748 : List (ℕ × ℕ) := [(262144,20964606)]

def q749 : List (ℕ × ℕ) := [(262144,20990918)]

def q750 : List (ℕ × ℕ) := [(262144,21017369)]

def q751 : List (ℕ × ℕ) := [(262144,21043955)]

def q752 : List (ℕ × ℕ) := [(262144,21070317)]

def q753 : List (ℕ × ℕ) := [(262144,21097029)]

def q754 : List (ℕ × ℕ) := [(262144,21123399)]

def q755 : List (ℕ × ℕ) := [(262144,21149704)]

def q756 : List (ℕ × ℕ) := [(262144,21176196)]

def q757 : List (ℕ × ℕ) := [(220168,21198448),(262144,21202685)]

def q758 : List (ℕ × ℕ) := [(262144,21229275)]

def q759 : List (ℕ × ℕ) := [(262144,21255759)]

def q760 : List (ℕ × ℕ) := [(262144,21282092)]

def q761 : List (ℕ × ℕ) := [(262144,21308551)]

def q762 : List (ℕ × ℕ) := [(262144,21335228)]

def q763 : List (ℕ × ℕ) := [(262144,21361600)]

def q764 : List (ℕ × ℕ) := [(262144,21388050)]

def q765 : List (ℕ × ℕ) := [(262144,21414453)]

def q766 : List (ℕ × ℕ) := [(262144,21441017)]

def q767 : List (ℕ × ℕ) := [(262144,21467426)]

def q768 : List (ℕ × ℕ) := [(262144,21493896)]

def q769 : List (ℕ × ℕ) := [(262144,21520424)]

def q770 : List (ℕ × ℕ) := [(262144,21546883)]

def q771 : List (ℕ × ℕ) := [(262144,21573273)]

def q772 : List (ℕ × ℕ) := [(262144,21599774)]

def q773 : List (ℕ × ℕ) := [(262144,21626217)]

def q774 : List (ℕ × ℕ) := [(262144,21652823)]

def q775 : List (ℕ × ℕ) := [(262144,21679098)]

def q776 : List (ℕ × ℕ) := [(113483,21690651),(262144,21705628)]

def q777 : List (ℕ × ℕ) := [(262144,21732019)]

def q778 : List (ℕ × ℕ) := [(262144,21758413)]

def q779 : List (ℕ × ℕ) := [(262144,21784865)]

def q780 : List (ℕ × ℕ) := [(262144,21811162)]

def q781 : List (ℕ × ℕ) := [(262144,21837682)]

def q782 : List (ℕ × ℕ) := [(262144,21864088)]

def q783 : List (ℕ × ℕ) := [(262144,21890594)]

def q784 : List (ℕ × ℕ) := [(262144,21917026)]

def q785 : List (ℕ × ℕ) := [(262144,21943453)]

def q786 : List (ℕ × ℕ) := [(262144,21969802)]

def q787 : List (ℕ × ℕ) := [(262144,21996316)]

def q788 : List (ℕ × ℕ) := [(262144,22022713)]

def q789 : List (ℕ × ℕ) := [(262144,22049184)]

def q790 : List (ℕ × ℕ) := [(262144,22075631)]

def q791 : List (ℕ × ℕ) := [(262144,22102082)]

def q792 : List (ℕ × ℕ) := [(262144,22128429)]

def q793 : List (ℕ × ℕ) := [(262144,22154850)]

def q794 : List (ℕ × ℕ) := [(70820,22162010),(262144,22181336)]

def q795 : List (ℕ × ℕ) := [(262144,22207802)]

def q796 : List (ℕ × ℕ) := [(262144,22234182)]

def q797 : List (ℕ × ℕ) := [(262144,22260547)]

def q798 : List (ℕ × ℕ) := [(262144,22286934)]

def q799 : List (ℕ × ℕ) := [(262144,22313219)]

def q800 : List (ℕ × ℕ) := [(262144,22339562)]

def q801 : List (ℕ × ℕ) := [(262144,22365878)]

def q802 : List (ℕ × ℕ) := [(262144,22392343)]

def q803 : List (ℕ × ℕ) := [(262144,22418755)]

def q804 : List (ℕ × ℕ) := [(262144,22445265)]

def q805 : List (ℕ × ℕ) := [(262144,22471575)]

def q806 : List (ℕ × ℕ) := [(262144,22497992)]

def q807 : List (ℕ × ℕ) := [(262144,22524466)]

def q808 : List (ℕ × ℕ) := [(262144,22550755)]

def q809 : List (ℕ × ℕ) := [(262144,22577374)]

def q810 : List (ℕ × ℕ) := [(262144,22603762)]

def q811 : List (ℕ × ℕ) := [(92282,22613050),(262144,22630259)]

def q812 : List (ℕ × ℕ) := [(262144,22656631)]

def q813 : List (ℕ × ℕ) := [(262144,22682941)]

def q814 : List (ℕ × ℕ) := [(262144,22709218)]

def q815 : List (ℕ × ℕ) := [(262144,22735639)]

def q816 : List (ℕ × ℕ) := [(262144,22762061)]

def q817 : List (ℕ × ℕ) := [(262144,22788451)]

def q818 : List (ℕ × ℕ) := [(262144,22814721)]

def q819 : List (ℕ × ℕ) := [(262144,22841114)]

def q820 : List (ℕ × ℕ) := [(262144,22867487)]

def q821 : List (ℕ × ℕ) := [(262144,22893889)]

def q822 : List (ℕ × ℕ) := [(262144,22920203)]

def q823 : List (ℕ × ℕ) := [(262144,22946554)]

def q824 : List (ℕ × ℕ) := [(262144,22972863)]

def q825 : List (ℕ × ℕ) := [(262144,22999192)]

def q826 : List (ℕ × ℕ) := [(262144,23025416)]

def q827 : List (ℕ × ℕ) := [(182858,23043839),(262144,23051836)]

def q828 : List (ℕ × ℕ) := [(262144,23078404)]

def q829 : List (ℕ × ℕ) := [(262144,23104650)]

def q830 : List (ℕ × ℕ) := [(262144,23130999)]

def q831 : List (ℕ × ℕ) := [(262144,23157260)]

def q832 : List (ℕ × ℕ) := [(262144,23183695)]

def q833 : List (ℕ × ℕ) := [(262144,23209990)]

def q834 : List (ℕ × ℕ) := [(262144,23236439)]

def q835 : List (ℕ × ℕ) := [(262144,23262688)]

def q836 : List (ℕ × ℕ) := [(262144,23289138)]

def q837 : List (ℕ × ℕ) := [(262144,23315418)]

def q838 : List (ℕ × ℕ) := [(262144,23341822)]

def q839 : List (ℕ × ℕ) := [(262144,23368047)]

def q840 : List (ℕ × ℕ) := [(262144,23394555)]

def q841 : List (ℕ × ℕ) := [(262144,23420928)]

def q842 : List (ℕ × ℕ) := [(262144,23447230)]

def q843 : List (ℕ × ℕ) := [(81050,23455428),(262144,23473616)]

def q844 : List (ℕ × ℕ) := [(262144,23500102)]

def q845 : List (ℕ × ℕ) := [(262144,23526522)]

def q846 : List (ℕ × ℕ) := [(262144,23552702)]

def q847 : List (ℕ × ℕ) := [(262144,23579070)]

def q848 : List (ℕ × ℕ) := [(262144,23605352)]

def q849 : List (ℕ × ℕ) := [(262144,23631609)]

def q850 : List (ℕ × ℕ) := [(262144,23657915)]

def q851 : List (ℕ × ℕ) := [(262144,23684307)]

def q852 : List (ℕ × ℕ) := [(262144,23710525)]

def q853 : List (ℕ × ℕ) := [(262144,23737016)]

def q854 : List (ℕ × ℕ) := [(262144,23763327)]

def q855 : List (ℕ × ℕ) := [(262144,23789557)]

def q856 : List (ℕ × ℕ) := [(262144,23815892)]

def q857 : List (ℕ × ℕ) := [(262144,23842272)]

def q858 : List (ℕ × ℕ) := [(58985,23848170),(262144,23868430)]

def q859 : List (ℕ × ℕ) := [(262144,23894761)]

def q860 : List (ℕ × ℕ) := [(262144,23921162)]

def q861 : List (ℕ × ℕ) := [(262144,23947457)]

def q862 : List (ℕ × ℕ) := [(262144,23973741)]

def q863 : List (ℕ × ℕ) := [(262144,24000007)]

def q864 : List (ℕ × ℕ) := [(262144,24026276)]

def q865 : List (ℕ × ℕ) := [(262144,24052695)]

def q866 : List (ℕ × ℕ) := [(262144,24078927)]

def q867 : List (ℕ × ℕ) := [(262144,24105191)]

def q868 : List (ℕ × ℕ) := [(262144,24131580)]

def q869 : List (ℕ × ℕ) := [(262144,24157938)]

def q870 : List (ℕ × ℕ) := [(262144,24184416)]

def q871 : List (ℕ × ℕ) := [(262144,24210584)]

def q872 : List (ℕ × ℕ) := [(120018,24222530),(262144,24236814)]

def q873 : List (ℕ × ℕ) := [(262144,24263064)]

def q874 : List (ℕ × ℕ) := [(262144,24289322)]

def q875 : List (ℕ × ℕ) := [(262144,24315613)]

def q876 : List (ℕ × ℕ) := [(262144,24341876)]

def q877 : List (ℕ × ℕ) := [(262144,24368111)]

def q878 : List (ℕ × ℕ) := [(262144,24394424)]

def q879 : List (ℕ × ℕ) := [(262144,24420672)]

def q880 : List (ℕ × ℕ) := [(262144,24446934)]

def q881 : List (ℕ × ℕ) := [(262144,24473182)]

def q882 : List (ℕ × ℕ) := [(262144,24499588)]

def q883 : List (ℕ × ℕ) := [(262144,24525888)]

def q884 : List (ℕ × ℕ) := [(262144,24552253)]

def q885 : List (ℕ × ℕ) := [(262144,24578461)]

def q886 : List (ℕ × ℕ) := [(6422,24579085),(262144,24604715)]

def q887 : List (ℕ × ℕ) := [(262144,24630940)]

def q888 : List (ℕ × ℕ) := [(262144,24657283)]

def q889 : List (ℕ × ℕ) := [(262144,24683598)]

def q890 : List (ℕ × ℕ) := [(262144,24709838)]

def q891 : List (ℕ × ℕ) := [(262144,24736182)]

def q892 : List (ℕ × ℕ) := [(262144,24762461)]

def q893 : List (ℕ × ℕ) := [(262144,24788739)]

def q894 : List (ℕ × ℕ) := [(262144,24814889)]

def q895 : List (ℕ × ℕ) := [(262144,24841112)]

def q896 : List (ℕ × ℕ) := [(262144,24867430)]

def q897 : List (ℕ × ℕ) := [(262144,24893691)]

def q898 : List (ℕ × ℕ) := [(247967,24918558),(262144,24919973)]

def q899 : List (ℕ × ℕ) := [(262144,24946207)]

def q900 : List (ℕ × ℕ) := [(262144,24972427)]

def q901 : List (ℕ × ℕ) := [(262144,24998607)]

def q902 : List (ℕ × ℕ) := [(262144,25024865)]

def q903 : List (ℕ × ℕ) := [(262144,25050975)]

def q904 : List (ℕ × ℕ) := [(262144,25077195)]

def q905 : List (ℕ × ℕ) := [(262144,25103388)]

def q906 : List (ℕ × ℕ) := [(262144,25129480)]

def q907 : List (ℕ × ℕ) := [(262144,25155852)]

def q908 : List (ℕ × ℕ) := [(262144,25182110)]

def q909 : List (ℕ × ℕ) := [(262144,25208377)]

def q910 : List (ℕ × ℕ) := [(262144,25234641)]

def q911 : List (ℕ × ℕ) := [(65088,25241231),(262144,25261034)]

def q912 : List (ℕ × ℕ) := [(262144,25287207)]

def q913 : List (ℕ × ℕ) := [(262144,25313551)]

def q914 : List (ℕ × ℕ) := [(262144,25339888)]

def q915 : List (ℕ × ℕ) := [(262144,25366188)]

def q916 : List (ℕ × ℕ) := [(262144,25392289)]

def q917 : List (ℕ × ℕ) := [(262144,25418569)]

def q918 : List (ℕ × ℕ) := [(262144,25444753)]

def q919 : List (ℕ × ℕ) := [(262144,25470942)]

def q920 : List (ℕ × ℕ) := [(262144,25497122)]

def q921 : List (ℕ × ℕ) := [(262144,25523388)]

def q922 : List (ℕ × ℕ) := [(246898,25548053),(262144,25549554)]

def q923 : List (ℕ × ℕ) := [(262144,25575869)]

def q924 : List (ℕ × ℕ) := [(262144,25602027)]

def q925 : List (ℕ × ℕ) := [(262144,25628262)]

def q926 : List (ℕ × ℕ) := [(262144,25654529)]

def q927 : List (ℕ × ℕ) := [(262144,25680729)]

def q928 : List (ℕ × ℕ) := [(262144,25706832)]

def q929 : List (ℕ × ℕ) := [(262144,25733064)]

def q930 : List (ℕ × ℕ) := [(262144,25759273)]

def q931 : List (ℕ × ℕ) := [(262144,25785419)]

def q932 : List (ℕ × ℕ) := [(262144,25811591)]

def q933 : List (ℕ × ℕ) := [(262144,25837816)]

def q934 : List (ℕ × ℕ) := [(15979,25839438),(262144,25864161)]

def q935 : List (ℕ × ℕ) := [(262144,25890298)]

def q936 : List (ℕ × ℕ) := [(262144,25916526)]

def q937 : List (ℕ × ℕ) := [(262144,25942675)]

def q938 : List (ℕ × ℕ) := [(262144,25968937)]

def q939 : List (ℕ × ℕ) := [(262144,25995054)]

def q940 : List (ℕ × ℕ) := [(262144,26021206)]

def q941 : List (ℕ × ℕ) := [(262144,26047447)]

def q942 : List (ℕ × ℕ) := [(262144,26073615)]

def q943 : List (ℕ × ℕ) := [(262144,26099798)]

def q944 : List (ℕ × ℕ) := [(162696,26116132),(262144,26126116)]

def q945 : List (ℕ × ℕ) := [(262144,26152354)]

def q946 : List (ℕ × ℕ) := [(262144,26178507)]

def q947 : List (ℕ × ℕ) := [(262144,26204695)]

def q948 : List (ℕ × ℕ) := [(262144,26230957)]

def q949 : List (ℕ × ℕ) := [(262144,26257037)]

def q950 : List (ℕ × ℕ) := [(262144,26283302)]

def q951 : List (ℕ × ℕ) := [(262144,26309352)]

def q952 : List (ℕ × ℕ) := [(262144,26335581)]

def q953 : List (ℕ × ℕ) := [(262144,26361602)]

def q954 : List (ℕ × ℕ) := [(169849,26378667),(262144,26387880)]

def q955 : List (ℕ × ℕ) := [(262144,26413971)]

def q956 : List (ℕ × ℕ) := [(262144,26439928)]

def q957 : List (ℕ × ℕ) := [(262144,26466117)]

def q958 : List (ℕ × ℕ) := [(262144,26492212)]

def q959 : List (ℕ × ℕ) := [(262144,26518322)]

def q960 : List (ℕ × ℕ) := [(262144,26544602)]

def q961 : List (ℕ × ℕ) := [(262144,26570684)]

def q962 : List (ℕ × ℕ) := [(262144,26596786)]

def q963 : List (ℕ × ℕ) := [(262144,26622803)]

def q964 : List (ℕ × ℕ) := [(42492,26627105),(262144,26648991)]

def q965 : List (ℕ × ℕ) := [(262144,26675194)]

def q966 : List (ℕ × ℕ) := [(262144,26701385)]

def q967 : List (ℕ × ℕ) := [(262144,26727414)]

def q968 : List (ℕ × ℕ) := [(262144,26753589)]

def q969 : List (ℕ × ℕ) := [(262144,26779755)]

def q970 : List (ℕ × ℕ) := [(262144,26805908)]

def q971 : List (ℕ × ℕ) := [(262144,26832168)]

def q972 : List (ℕ × ℕ) := [(262144,26858140)]

def q973 : List (ℕ × ℕ) := [(43357,26862445),(262144,26884254)]

def q974 : List (ℕ × ℕ) := [(262144,26910169)]

def q975 : List (ℕ × ℕ) := [(262144,26936285)]

def q976 : List (ℕ × ℕ) := [(262144,26962521)]

def q977 : List (ℕ × ℕ) := [(262144,26988715)]

def q978 : List (ℕ × ℕ) := [(262144,27014811)]

def q979 : List (ℕ × ℕ) := [(262144,27040931)]

def q980 : List (ℕ × ℕ) := [(262144,27066944)]

def q981 : List (ℕ × ℕ) := [(181935,27085051),(262144,27093048)]

def q982 : List (ℕ × ℕ) := [(262144,27119153)]

def q983 : List (ℕ × ℕ) := [(262144,27145251)]

def q984 : List (ℕ × ℕ) := [(262144,27171499)]

def q985 : List (ℕ × ℕ) := [(262144,27197726)]

def q986 : List (ℕ × ℕ) := [(262144,27223884)]

def q987 : List (ℕ × ℕ) := [(262144,27250104)]

def q988 : List (ℕ × ℕ) := [(262144,27276202)]

def q989 : List (ℕ × ℕ) := [(199540,27296079),(262144,27302348)]

def q990 : List (ℕ × ℕ) := [(262144,27328490)]

def q991 : List (ℕ × ℕ) := [(262144,27354660)]

def q992 : List (ℕ × ℕ) := [(262144,27380684)]

def q993 : List (ℕ × ℕ) := [(262144,27406721)]

def q994 : List (ℕ × ℕ) := [(262144,27432811)]

def q995 : List (ℕ × ℕ) := [(262144,27458939)]

def q996 : List (ℕ × ℕ) := [(262144,27485079)]

def q997 : List (ℕ × ℕ) := [(107154,27495772),(262144,27511288)]

def q998 : List (ℕ × ℕ) := [(262144,27537335)]

def q999 : List (ℕ × ℕ) := [(262144,27563447)]

def q1000 : List (ℕ × ℕ) := [(262144,27589571)]

def q1001 : List (ℕ × ℕ) := [(262144,27615716)]

def q1002 : List (ℕ × ℕ) := [(262144,27641682)]

def q1003 : List (ℕ × ℕ) := [(262144,27667820)]

def q1004 : List (ℕ × ℕ) := [(169229,27684764),(262144,27694046)]

def q1005 : List (ℕ × ℕ) := [(262144,27720146)]

def q1006 : List (ℕ × ℕ) := [(262144,27746287)]

def q1007 : List (ℕ × ℕ) := [(262144,27772459)]

def q1008 : List (ℕ × ℕ) := [(262144,27798567)]

def q1009 : List (ℕ × ℕ) := [(262144,27824598)]

def q1010 : List (ℕ × ℕ) := [(262144,27850861)]

def q1011 : List (ℕ × ℕ) := [(129645,27863723),(262144,27876901)]

def q1012 : List (ℕ × ℕ) := [(262144,27902869)]

def q1013 : List (ℕ × ℕ) := [(262144,27928973)]

def q1014 : List (ℕ × ℕ) := [(262144,27955103)]

def q1015 : List (ℕ × ℕ) := [(262144,27981150)]

def q1016 : List (ℕ × ℕ) := [(262144,28007280)]

def q1017 : List (ℕ × ℕ) := [(256892,28032802),(262144,28033300)]

def q1018 : List (ℕ × ℕ) := [(262144,28059398)]

def q1019 : List (ℕ × ℕ) := [(262144,28085502)]

def q1020 : List (ℕ × ℕ) := [(262144,28111741)]

def q1021 : List (ℕ × ℕ) := [(262144,28137771)]

def q1022 : List (ℕ × ℕ) := [(262144,28163971)]

def q1023 : List (ℕ × ℕ) := [(262144,28190051)]

def q1024 : List (ℕ × ℕ) := [(28134,28192873),(262144,28216123)]

def q1025 : List (ℕ × ℕ) := [(262144,28242262)]

def q1026 : List (ℕ × ℕ) := [(262144,28268230)]

def q1027 : List (ℕ × ℕ) := [(262144,28294287)]

def q1028 : List (ℕ × ℕ) := [(262144,28320488)]

def q1029 : List (ℕ × ℕ) := [(238089,28344140),(262144,28346480)]

def q1030 : List (ℕ × ℕ) := [(262144,28372560)]

def q1031 : List (ℕ × ℕ) := [(262144,28398697)]

def q1032 : List (ℕ × ℕ) := [(262144,28424702)]

def q1033 : List (ℕ × ℕ) := [(262144,28450697)]

def q1034 : List (ℕ × ℕ) := [(262144,28476711)]

def q1035 : List (ℕ × ℕ) := [(102261,28486880),(262144,28502773)]

def q1036 : List (ℕ × ℕ) := [(262144,28528756)]

def q1037 : List (ℕ × ℕ) := [(262144,28554812)]

def q1038 : List (ℕ × ℕ) := [(262144,28580766)]

def q1039 : List (ℕ × ℕ) := [(262144,28606880)]

def q1040 : List (ℕ × ℕ) := [(147571,28621503),(262144,28632992)]

def q1041 : List (ℕ × ℕ) := [(262144,28658998)]

def q1042 : List (ℕ × ℕ) := [(262144,28684945)]

def q1043 : List (ℕ × ℕ) := [(262144,28711194)]

def q1044 : List (ℕ × ℕ) := [(262144,28737254)]

def q1045 : List (ℕ × ℕ) := [(115770,28748793),(262144,28763340)]

def q1046 : List (ℕ × ℕ) := [(262144,28789393)]

def q1047 : List (ℕ × ℕ) := [(262144,28815456)]

def q1048 : List (ℕ × ℕ) := [(262144,28841572)]

def q1049 : List (ℕ × ℕ) := [(262144,28867720)]

def q1050 : List (ℕ × ℕ) := [(14305,28869152),(262144,28893859)]

def q1051 : List (ℕ × ℕ) := [(262144,28919875)]

def q1052 : List (ℕ × ℕ) := [(262144,28945992)]

def q1053 : List (ℕ × ℕ) := [(262144,28972080)]

def q1054 : List (ℕ × ℕ) := [(109139,28982951),(262144,28998242)]

def q1055 : List (ℕ × ℕ) := [(262144,29024290)]

def q1056 : List (ℕ × ℕ) := [(262144,29050328)]

def q1057 : List (ℕ × ℕ) := [(262144,29076196)]

def q1058 : List (ℕ × ℕ) := [(141654,29090274),(262144,29102364)]

def q1059 : List (ℕ × ℕ) := [(262144,29128314)]

def q1060 : List (ℕ × ℕ) := [(262144,29154328)]

def q1061 : List (ℕ × ℕ) := [(262144,29180367)]

def q1062 : List (ℕ × ℕ) := [(112646,29191500),(262144,29206428)]

def q1063 : List (ℕ × ℕ) := [(262144,29232368)]

def q1064 : List (ℕ × ℕ) := [(262144,29258483)]

def q1065 : List (ℕ × ℕ) := [(262144,29284526)]

def q1066 : List (ℕ × ℕ) := [(25717,29287090),(262144,29310462)]

def q1067 : List (ℕ × ℕ) := [(262144,29336480)]

def q1068 : List (ℕ × ℕ) := [(262144,29362519)]

def q1069 : List (ℕ × ℕ) := [(147390,29377179),(262144,29388517)]

def q1070 : List (ℕ × ℕ) := [(262144,29414419)]

def q1071 : List (ℕ × ℕ) := [(262144,29440594)]

def q1072 : List (ℕ × ℕ) := [(216804,29462189),(262144,29466708)]

def q1073 : List (ℕ × ℕ) := [(262144,29492684)]

def q1074 : List (ℕ × ℕ) := [(262144,29518640)]

def q1075 : List (ℕ × ℕ) := [(237967,29542326),(262144,29544723)]

def q1076 : List (ℕ × ℕ) := [(262144,29570636)]

def q1077 : List (ℕ × ℕ) := [(262144,29596712)]

def q1078 : List (ℕ × ℕ) := [(212836,29617767),(262144,29622647)]

def q1079 : List (ℕ × ℕ) := [(262144,29648694)]

def q1080 : List (ℕ × ℕ) := [(262144,29674733)]

def q1081 : List (ℕ × ℕ) := [(143094,29688920),(262144,29700675)]

def q1082 : List (ℕ × ℕ) := [(262144,29726736)]

def q1083 : List (ℕ × ℕ) := [(262144,29752806)]

def q1084 : List (ℕ × ℕ) := [(32615,29755993),(262144,29778723)]

def q1085 : List (ℕ × ℕ) := [(262144,29804764)]

def q1086 : List (ℕ × ℕ) := [(145521,29819218),(262144,29830682)]

def q1087 : List (ℕ × ℕ) := [(262144,29856702)]

def q1088 : List (ℕ × ℕ) := [(221870,29878629),(262144,29882651)]

def q1089 : List (ℕ × ℕ) := [(262144,29908605)]

def q1090 : List (ℕ × ℕ) := [(261987,29934603),(262144,29934614)]

def q1091 : List (ℕ × ℕ) := [(262144,29960709)]

def q1092 : List (ℕ × ℕ) := [(262144,29986734)]

def q1093 : List (ℕ × ℕ) := [(7308,29987462),(262144,30012798)]

def q1094 : List (ℕ × ℕ) := [(247324,30037296),(262144,30038743)]

def q1095 : List (ℕ × ℕ) := [(262144,30064613)]

def q1096 : List (ℕ × ℕ) := [(196459,30084238),(262144,30090709)]

def q1097 : List (ℕ × ℕ) := [(262144,30116681)]

def q1098 : List (ℕ × ℕ) := [(118120,30128383),(262144,30142601)]

def q1099 : List (ℕ × ℕ) := [(262144,30168701)]

def q1100 : List (ℕ × ℕ) := [(13210,30170060),(262144,30194727)]

def q1101 : List (ℕ × ℕ) := [(146997,30209289),(262144,30220718)]

def q1102 : List (ℕ × ℕ) := [(257529,30246151),(262144,30246635)]

def q1103 : List (ℕ × ℕ) := [(262144,30272568)]

def q1104 : List (ℕ × ℕ) := [(83430,30280850),(262144,30298665)]

def q1105 : List (ℕ × ℕ) := [(150926,30313651),(262144,30324645)]

def q1106 : List (ℕ × ℕ) := [(200392,30344458),(262144,30350612)]

def q1107 : List (ℕ × ℕ) := [(230914,30373577),(262144,30376631)]

def q1108 : List (ℕ × ℕ) := [(245401,30400808),(262144,30402498)]

def q1109 : List (ℕ × ℕ) := [(241951,30426533),(262144,30428508)]

def q1110 : List (ℕ × ℕ) := [(224195,30450764),(262144,30454533)]

def q1111 : List (ℕ × ℕ) := [(192245,30473651),(262144,30480639)]

def q1112 : List (ℕ × ℕ) := [(147528,30495204),(262144,30506711)]

def q1113 : List (ℕ × ℕ) := [(90137,30515645),(262144,30532631)]

def q1114 : List (ℕ × ℕ) := [(22183,30534789),(204051,30552692),(262144,30558459)]

def q1115 : List (ℕ × ℕ) := [(111985,30569641),(262144,30584422)]

def q1116 : List (ℕ × ℕ) := [(10857,30585472),(161251,30600338),(262144,30610435)]

def q1117 : List (ℕ × ℕ) := [(40334,30614459),(174484,30627635),(262144,30636199)]

def q1118 : List (ℕ × ℕ) := [(37512,30639952),(154523,30651541),(262144,30662321)]

def q1119 : List (ℕ × ℕ) := [(2475,30662563),(107184,30672916),(205537,30682621),(262144,30688210)]

def q1120 : List (ℕ × ℕ) := [(35591,30691698),(121822,30700292),(203465,30708417),(262144,30714176)]

def q1121 : List (ℕ × ℕ) := [(18509,30716000),(90547,30723159),(158558,30729790),(221552,30736042),(262144,30739969)]

def q1122 : List (ℕ × ℕ) := [(18802,30741905),(74501,30747435),(127036,30752648),(176559,30757459),(222264,30761943),(262144,30765890)]

def q1123 : List (ℕ × ℕ) := [(2718,30766158),(42760,30770146),(80646,30773949),(116775,30777576),(151231,30780985),(183617,30784213),(214283,30787306),(243666,30790232),(262144,30792023)]

def q1124 : List (ℕ × ℕ) := [(9319,30792989),(35511,30795543),(59774,30797979),(82916,30800282),(104794,30802430),(125200,30804443),(144324,30806373),(162659,30808150),(179540,30809827),(195472,30811413),(210539,30812913),(224789,30814314),(238098,30815656),(250847,30816904),(262144,30818062)]

def q1125 : List (ℕ × ℕ) := [(559,30818117),(12083,30819267),(23008,30820373),(33515,30821418),(43442,30822405),(52819,30823330),(61606,30824219),(70052,30825029),(77747,30825819),(85252,30826565),(92339,30827305),(99369,30827977),(105753,30828604),(111709,30829180),(117181,30829727),(122378,30830248),(127327,30830743),(132030,30831214),(136504,30831663),(140770,30832052),(144465,30832414),(147904,30832777),(151353,30833101),(154431,30833411),(157376,30833703),(160150,30833979),(162772,30834225),(165109,30834460),(167341,30834682),(169450,30834903),(171550,30835115),(173564,30835311),(175426,30835503),(177250,30835675),(178884,30835832),(180375,30835981),(181791,30836122),(183130,30836263),(184470,30836393),(185705,30836511),(186826,30836613),(187795,30836705),(188669,30836797),(189543,30836891),(190436,30836982),(191300,30837074),(192174,30837164),(193029,30837253),(193875,30837339),(194692,30837416),(195423,30837490),(196126,30837569),(196877,30837645),(197599,30837718),(198292,30837789),(198967,30837847),(199518,30837908),(200097,30837959),(200582,30838002),(200990,30838046),(201408,30838092),(201845,30838130),(202206,30838168),(202567,30838202),(202890,30838231),(203166,30838254),(203384,30838277),(203603,30838300),(203821,30838319),(204002,30838342),(204220,30838361),(204401,30838375),(204534,30838390),(204676,30838408),(204847,30838422),(204980,30838439),(205142,30838453),(205275,30838470),(205436,30838485),(205579,30838503),(205750,30838522),(205930,30838535),(206054,30838544),(206139,30838552),(206215,30838559),(206282,30838567),(206358,30838580),(206481,30838589),(206567,30838598),(206652,30838602),(206690,30838605),(206719,30838608),(206747,30838610),(206766,30838611),(262144,30844105)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g0 : PLift (Checked 0 0 q0) := ⟨by decide +kernel⟩

theorem ok0 : Checked 0 0 q0 := certificate_g0.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1 : PLift (CheckedT0 262144 40691 q1 ∧ CheckedT0 524288 79326 q2 ∧ CheckedT0 786432 116569 q3 ∧ CheckedT0 1048576 152912 q4) := ⟨by decide +kernel⟩

theorem ok1 : CheckedT0 262144 40691 q1 := certificate_g1.down.1

theorem ok2 : CheckedT0 524288 79326 q2 := certificate_g1.down.2.1

theorem ok3 : CheckedT0 786432 116569 q3 := certificate_g1.down.2.2.1

theorem ok4 : CheckedT0 1048576 152912 q4 := certificate_g1.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g5 : PLift (CheckedT0 1310720 188609 q5 ∧ CheckedT0 1572864 223850 q6 ∧ CheckedT0 1835008 258679 q7 ∧ CheckedT0 2097152 293248 q8) := ⟨by decide +kernel⟩

theorem ok5 : CheckedT0 1310720 188609 q5 := certificate_g5.down.1

theorem ok6 : CheckedT0 1572864 223850 q6 := certificate_g5.down.2.1

theorem ok7 : CheckedT0 1835008 258679 q7 := certificate_g5.down.2.2.1

theorem ok8 : CheckedT0 2097152 293248 q8 := certificate_g5.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g9 : PLift (CheckedT0 2359296 327478 q9 ∧ CheckedT0 2621440 361496 q10 ∧ CheckedT0 2883584 395207 q11 ∧ CheckedT0 3145728 428803 q12) := ⟨by decide +kernel⟩

theorem ok9 : CheckedT0 2359296 327478 q9 := certificate_g9.down.1

theorem ok10 : CheckedT0 2621440 361496 q10 := certificate_g9.down.2.1

theorem ok11 : CheckedT0 2883584 395207 q11 := certificate_g9.down.2.2.1

theorem ok12 : CheckedT0 3145728 428803 q12 := certificate_g9.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g13 : PLift (CheckedT0 3407872 462182 q13 ∧ CheckedT0 3670016 495478 q14 ∧ CheckedT0 3932160 528553 q15 ∧ CheckedT0 4194304 561464 q16) := ⟨by decide +kernel⟩

theorem ok13 : CheckedT0 3407872 462182 q13 := certificate_g13.down.1

theorem ok14 : CheckedT0 3670016 495478 q14 := certificate_g13.down.2.1

theorem ok15 : CheckedT0 3932160 528553 q15 := certificate_g13.down.2.2.1

theorem ok16 : CheckedT0 4194304 561464 q16 := certificate_g13.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g17 : PLift (CheckedT1 4456448 594317 q17 ∧ CheckedT1 4718592 626987 q18 ∧ CheckedT1 4980736 659527 q19 ∧ CheckedT1 5242880 692017 q20) := ⟨by decide +kernel⟩

theorem ok17 : CheckedT1 4456448 594317 q17 := certificate_g17.down.1

theorem ok18 : CheckedT1 4718592 626987 q18 := certificate_g17.down.2.1

theorem ok19 : CheckedT1 4980736 659527 q19 := certificate_g17.down.2.2.1

theorem ok20 : CheckedT1 5242880 692017 q20 := certificate_g17.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g21 : PLift (CheckedT1 5505024 724429 q21 ∧ CheckedT1 5767168 756702 q22 ∧ CheckedT1 6029312 788953 q23 ∧ CheckedT1 6291456 821050 q24) := ⟨by decide +kernel⟩

theorem ok21 : CheckedT1 5505024 724429 q21 := certificate_g21.down.1

theorem ok22 : CheckedT1 5767168 756702 q22 := certificate_g21.down.2.1

theorem ok23 : CheckedT1 6029312 788953 q23 := certificate_g21.down.2.2.1

theorem ok24 : CheckedT1 6291456 821050 q24 := certificate_g21.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g25 : PLift (CheckedT1 6553600 853033 q25 ∧ CheckedT1 6815744 884943 q26 ∧ CheckedT1 7077888 916853 q27 ∧ CheckedT1 7340032 948652 q28) := ⟨by decide +kernel⟩

theorem ok25 : CheckedT1 6553600 853033 q25 := certificate_g25.down.1

theorem ok26 : CheckedT1 6815744 884943 q26 := certificate_g25.down.2.1

theorem ok27 : CheckedT1 7077888 916853 q27 := certificate_g25.down.2.2.1

theorem ok28 : CheckedT1 7340032 948652 q28 := certificate_g25.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g29 : PLift (CheckedT1 7602176 980330 q29 ∧ CheckedT1 7864320 1012034 q30 ∧ CheckedT1 8126464 1043625 q31 ∧ CheckedT1 8388608 1075172 q32) := ⟨by decide +kernel⟩

theorem ok29 : CheckedT1 7602176 980330 q29 := certificate_g29.down.1

theorem ok30 : CheckedT1 7864320 1012034 q30 := certificate_g29.down.2.1

theorem ok31 : CheckedT1 8126464 1043625 q31 := certificate_g29.down.2.2.1

theorem ok32 : CheckedT1 8388608 1075172 q32 := certificate_g29.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g33 : PLift (CheckedT1 8650752 1106677 q33 ∧ CheckedT1 8912896 1138180 q34 ∧ CheckedT1 9175040 1169568 q35 ∧ CheckedT1 9437184 1200870 q36) := ⟨by decide +kernel⟩

theorem ok33 : CheckedT1 8650752 1106677 q33 := certificate_g33.down.1

theorem ok34 : CheckedT1 8912896 1138180 q34 := certificate_g33.down.2.1

theorem ok35 : CheckedT1 9175040 1169568 q35 := certificate_g33.down.2.2.1

theorem ok36 : CheckedT1 9437184 1200870 q36 := certificate_g33.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g37 : PLift (CheckedT1 9699328 1232099 q37 ∧ CheckedT1 9961472 1263312 q38 ∧ CheckedT1 10223616 1294407 q39 ∧ CheckedT1 10485760 1325531 q40) := ⟨by decide +kernel⟩

theorem ok37 : CheckedT1 9699328 1232099 q37 := certificate_g37.down.1

theorem ok38 : CheckedT1 9961472 1263312 q38 := certificate_g37.down.2.1

theorem ok39 : CheckedT1 10223616 1294407 q39 := certificate_g37.down.2.2.1

theorem ok40 : CheckedT1 10485760 1325531 q40 := certificate_g37.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g41 : PLift (CheckedT1 10747904 1356683 q41 ∧ CheckedT1 11010048 1387740 q42 ∧ CheckedT1 11272192 1418585 q43 ∧ CheckedT1 11534336 1449614 q44) := ⟨by decide +kernel⟩

theorem ok41 : CheckedT1 10747904 1356683 q41 := certificate_g41.down.1

theorem ok42 : CheckedT1 11010048 1387740 q42 := certificate_g41.down.2.1

theorem ok43 : CheckedT1 11272192 1418585 q43 := certificate_g41.down.2.2.1

theorem ok44 : CheckedT1 11534336 1449614 q44 := certificate_g41.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g45 : PLift (CheckedT1 11796480 1480474 q45 ∧ CheckedT1 12058624 1511323 q46 ∧ CheckedT1 12320768 1542179 q47 ∧ CheckedT1 12582912 1572962 q48) := ⟨by decide +kernel⟩

theorem ok45 : CheckedT1 11796480 1480474 q45 := certificate_g45.down.1

theorem ok46 : CheckedT1 12058624 1511323 q46 := certificate_g45.down.2.1

theorem ok47 : CheckedT1 12320768 1542179 q47 := certificate_g45.down.2.2.1

theorem ok48 : CheckedT1 12582912 1572962 q48 := certificate_g45.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g49 : PLift (CheckedT1 12845056 1603611 q49 ∧ CheckedT1 13107200 1634355 q50 ∧ CheckedT1 13369344 1665077 q51 ∧ CheckedT1 13631488 1695717 q52) := ⟨by decide +kernel⟩

theorem ok49 : CheckedT1 12845056 1603611 q49 := certificate_g49.down.1

theorem ok50 : CheckedT1 13107200 1634355 q50 := certificate_g49.down.2.1

theorem ok51 : CheckedT1 13369344 1665077 q51 := certificate_g49.down.2.2.1

theorem ok52 : CheckedT1 13631488 1695717 q52 := certificate_g49.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g53 : PLift (CheckedT1 13893632 1726341 q53 ∧ CheckedT1 14155776 1756952 q54 ∧ CheckedT1 14417920 1787409 q55 ∧ CheckedT1 14680064 1817946 q56) := ⟨by decide +kernel⟩

theorem ok53 : CheckedT1 13893632 1726341 q53 := certificate_g53.down.1

theorem ok54 : CheckedT1 14155776 1756952 q54 := certificate_g53.down.2.1

theorem ok55 : CheckedT1 14417920 1787409 q55 := certificate_g53.down.2.2.1

theorem ok56 : CheckedT1 14680064 1817946 q56 := certificate_g53.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g57 : PLift (CheckedT1 14942208 1848381 q57 ∧ CheckedT1 15204352 1879021 q58 ∧ CheckedT1 15466496 1909455 q59 ∧ CheckedT1 15728640 1939685 q60) := ⟨by decide +kernel⟩

theorem ok57 : CheckedT1 14942208 1848381 q57 := certificate_g57.down.1

theorem ok58 : CheckedT1 15204352 1879021 q58 := certificate_g57.down.2.1

theorem ok59 : CheckedT1 15466496 1909455 q59 := certificate_g57.down.2.2.1

theorem ok60 : CheckedT1 15728640 1939685 q60 := certificate_g57.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g61 : PLift (CheckedT1 15990784 1970042 q61 ∧ CheckedT1 16252928 2000392 q62 ∧ CheckedT1 16515072 2030700 q63 ∧ CheckedT1 16777216 2060990 q64) := ⟨by decide +kernel⟩

theorem ok61 : CheckedT1 15990784 1970042 q61 := certificate_g61.down.1

theorem ok62 : CheckedT1 16252928 2000392 q62 := certificate_g61.down.2.1

theorem ok63 : CheckedT1 16515072 2030700 q63 := certificate_g61.down.2.2.1

theorem ok64 : CheckedT1 16777216 2060990 q64 := certificate_g61.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g65 : PLift (CheckedT1 17039360 2091163 q65 ∧ CheckedT1 17301504 2121273 q66 ∧ CheckedT1 17563648 2151353 q67) := ⟨by decide +kernel⟩

theorem ok65 : CheckedT1 17039360 2091163 q65 := certificate_g65.down.1

theorem ok66 : CheckedT1 17301504 2121273 q66 := certificate_g65.down.2.1

theorem ok67 : CheckedT1 17563648 2151353 q67 := certificate_g65.down.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g68 : PLift (CheckedT2 17825792 2181556 q68 ∧ CheckedT2 18087936 2211656 q69 ∧ CheckedT2 18350080 2241782 q70 ∧ CheckedT2 18612224 2271884 q71) := ⟨by decide +kernel⟩

theorem ok68 : CheckedT2 17825792 2181556 q68 := certificate_g68.down.1

theorem ok69 : CheckedT2 18087936 2211656 q69 := certificate_g68.down.2.1

theorem ok70 : CheckedT2 18350080 2241782 q70 := certificate_g68.down.2.2.1

theorem ok71 : CheckedT2 18612224 2271884 q71 := certificate_g68.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g72 : PLift (CheckedT2 18874368 2301956 q72 ∧ CheckedT2 19136512 2332019 q73 ∧ CheckedT2 19398656 2362090 q74 ∧ CheckedT2 19660800 2392191 q75) := ⟨by decide +kernel⟩

theorem ok72 : CheckedT2 18874368 2301956 q72 := certificate_g72.down.1

theorem ok73 : CheckedT2 19136512 2332019 q73 := certificate_g72.down.2.1

theorem ok74 : CheckedT2 19398656 2362090 q74 := certificate_g72.down.2.2.1

theorem ok75 : CheckedT2 19660800 2392191 q75 := certificate_g72.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g76 : PLift (CheckedT2 19922944 2422208 q76 ∧ CheckedT2 20185088 2452159 q77 ∧ CheckedT2 20447232 2482076 q78 ∧ CheckedT2 20709376 2511895 q79) := ⟨by decide +kernel⟩

theorem ok76 : CheckedT2 19922944 2422208 q76 := certificate_g76.down.1

theorem ok77 : CheckedT2 20185088 2452159 q77 := certificate_g76.down.2.1

theorem ok78 : CheckedT2 20447232 2482076 q78 := certificate_g76.down.2.2.1

theorem ok79 : CheckedT2 20709376 2511895 q79 := certificate_g76.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g80 : PLift (CheckedT2 20971520 2541702 q80 ∧ CheckedT2 21233664 2571598 q81 ∧ CheckedT2 21495808 2601354 q82 ∧ CheckedT2 21757952 2631206 q83) := ⟨by decide +kernel⟩

theorem ok80 : CheckedT2 20971520 2541702 q80 := certificate_g80.down.1

theorem ok81 : CheckedT2 21233664 2571598 q81 := certificate_g80.down.2.1

theorem ok82 : CheckedT2 21495808 2601354 q82 := certificate_g80.down.2.2.1

theorem ok83 : CheckedT2 21757952 2631206 q83 := certificate_g80.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g84 : PLift (CheckedT2 22020096 2660956 q84 ∧ CheckedT2 22282240 2690694 q85 ∧ CheckedT2 22544384 2720563 q86 ∧ CheckedT2 22806528 2750425 q87) := ⟨by decide +kernel⟩

theorem ok84 : CheckedT2 22020096 2660956 q84 := certificate_g84.down.1

theorem ok85 : CheckedT2 22282240 2690694 q85 := certificate_g84.down.2.1

theorem ok86 : CheckedT2 22544384 2720563 q86 := certificate_g84.down.2.2.1

theorem ok87 : CheckedT2 22806528 2750425 q87 := certificate_g84.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g88 : PLift (CheckedT2 23068672 2780106 q88 ∧ CheckedT2 23330816 2809810 q89 ∧ CheckedT2 23592960 2839492 q90 ∧ CheckedT2 23855104 2869071 q91) := ⟨by decide +kernel⟩

theorem ok88 : CheckedT2 23068672 2780106 q88 := certificate_g88.down.1

theorem ok89 : CheckedT2 23330816 2809810 q89 := certificate_g88.down.2.1

theorem ok90 : CheckedT2 23592960 2839492 q90 := certificate_g88.down.2.2.1

theorem ok91 : CheckedT2 23855104 2869071 q91 := certificate_g88.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g92 : PLift (CheckedT2 24117248 2898608 q92 ∧ CheckedT2 24379392 2928184 q93 ∧ CheckedT2 24641536 2957839 q94 ∧ CheckedT2 24903680 2987536 q95) := ⟨by decide +kernel⟩

theorem ok92 : CheckedT2 24117248 2898608 q92 := certificate_g92.down.1

theorem ok93 : CheckedT2 24379392 2928184 q93 := certificate_g92.down.2.1

theorem ok94 : CheckedT2 24641536 2957839 q94 := certificate_g92.down.2.2.1

theorem ok95 : CheckedT2 24903680 2987536 q95 := certificate_g92.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g96 : PLift (CheckedT2 25165824 3017116 q96 ∧ CheckedT2 25427968 3046726 q97 ∧ CheckedT2 25690112 3076203 q98 ∧ CheckedT2 25952256 3105771 q99) := ⟨by decide +kernel⟩

theorem ok96 : CheckedT2 25165824 3017116 q96 := certificate_g96.down.1

theorem ok97 : CheckedT2 25427968 3046726 q97 := certificate_g96.down.2.1

theorem ok98 : CheckedT2 25690112 3076203 q98 := certificate_g96.down.2.2.1

theorem ok99 : CheckedT2 25952256 3105771 q99 := certificate_g96.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g100 : PLift (CheckedT2 26214400 3135213 q100 ∧ CheckedT2 26476544 3164712 q101 ∧ CheckedT2 26738688 3194178 q102 ∧ CheckedT2 27000832 3223590 q103) := ⟨by decide +kernel⟩

theorem ok100 : CheckedT2 26214400 3135213 q100 := certificate_g100.down.1

theorem ok101 : CheckedT2 26476544 3164712 q101 := certificate_g100.down.2.1

theorem ok102 : CheckedT2 26738688 3194178 q102 := certificate_g100.down.2.2.1

theorem ok103 : CheckedT2 27000832 3223590 q103 := certificate_g100.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g104 : PLift (CheckedT2 27262976 3252903 q104 ∧ CheckedT2 27525120 3282332 q105 ∧ CheckedT2 27787264 3311708 q106 ∧ CheckedT2 28049408 3341186 q107) := ⟨by decide +kernel⟩

theorem ok104 : CheckedT2 27262976 3252903 q104 := certificate_g104.down.1

theorem ok105 : CheckedT2 27525120 3282332 q105 := certificate_g104.down.2.1

theorem ok106 : CheckedT2 27787264 3311708 q106 := certificate_g104.down.2.2.1

theorem ok107 : CheckedT2 28049408 3341186 q107 := certificate_g104.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g108 : PLift (CheckedT2 28311552 3370544 q108 ∧ CheckedT2 28573696 3400005 q109 ∧ CheckedT2 28835840 3429380 q110 ∧ CheckedT2 29097984 3458604 q111) := ⟨by decide +kernel⟩

theorem ok108 : CheckedT2 28311552 3370544 q108 := certificate_g108.down.1

theorem ok109 : CheckedT2 28573696 3400005 q109 := certificate_g108.down.2.1

theorem ok110 : CheckedT2 28835840 3429380 q110 := certificate_g108.down.2.2.1

theorem ok111 : CheckedT2 29097984 3458604 q111 := certificate_g108.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g112 : PLift (CheckedT2 29360128 3487955 q112 ∧ CheckedT2 29622272 3517217 q113 ∧ CheckedT2 29884416 3546488 q114 ∧ CheckedT2 30146560 3575737 q115) := ⟨by decide +kernel⟩

theorem ok112 : CheckedT2 29360128 3487955 q112 := certificate_g112.down.1

theorem ok113 : CheckedT2 29622272 3517217 q113 := certificate_g112.down.2.1

theorem ok114 : CheckedT2 29884416 3546488 q114 := certificate_g112.down.2.2.1

theorem ok115 : CheckedT2 30146560 3575737 q115 := certificate_g112.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g116 : PLift (CheckedT2 30408704 3605092 q116 ∧ CheckedT2 30670848 3634241 q117 ∧ CheckedT2 30932992 3663434 q118 ∧ CheckedT2 31195136 3692697 q119) := ⟨by decide +kernel⟩

theorem ok116 : CheckedT2 30408704 3605092 q116 := certificate_g116.down.1

theorem ok117 : CheckedT2 30670848 3634241 q117 := certificate_g116.down.2.1

theorem ok118 : CheckedT2 30932992 3663434 q118 := certificate_g116.down.2.2.1

theorem ok119 : CheckedT2 31195136 3692697 q119 := certificate_g116.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g120 : PLift (CheckedT2 31457280 3721879 q120 ∧ CheckedT2 31719424 3751057 q121 ∧ CheckedT2 31981568 3780341 q122 ∧ CheckedT2 32243712 3809479 q123) := ⟨by decide +kernel⟩

theorem ok120 : CheckedT2 31457280 3721879 q120 := certificate_g120.down.1

theorem ok121 : CheckedT2 31719424 3751057 q121 := certificate_g120.down.2.1

theorem ok122 : CheckedT2 31981568 3780341 q122 := certificate_g120.down.2.2.1

theorem ok123 : CheckedT2 32243712 3809479 q123 := certificate_g120.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g124 : PLift (CheckedT2 32505856 3838496 q124 ∧ CheckedT2 32768000 3867667 q125 ∧ CheckedT2 33030144 3896810 q126 ∧ CheckedT2 33292288 3925999 q127) := ⟨by decide +kernel⟩

theorem ok124 : CheckedT2 32505856 3838496 q124 := certificate_g124.down.1

theorem ok125 : CheckedT2 32768000 3867667 q125 := certificate_g124.down.2.1

theorem ok126 : CheckedT2 33030144 3896810 q126 := certificate_g124.down.2.2.1

theorem ok127 : CheckedT2 33292288 3925999 q127 := certificate_g124.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g128 : PLift (CheckedT2 33554432 3955110 q128 ∧ CheckedT2 33816576 3984243 q129 ∧ CheckedT2 34078720 4013344 q130 ∧ CheckedT2 34340864 4042362 q131) := ⟨by decide +kernel⟩

theorem ok128 : CheckedT2 33554432 3955110 q128 := certificate_g128.down.1

theorem ok129 : CheckedT2 33816576 3984243 q129 := certificate_g128.down.2.1

theorem ok130 : CheckedT2 34078720 4013344 q130 := certificate_g128.down.2.2.1

theorem ok131 : CheckedT2 34340864 4042362 q131 := certificate_g128.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g132 : PLift (CheckedT2 34603008 4071344 q132 ∧ CheckedT2 34865152 4100503 q133 ∧ CheckedT2 35127296 4129459 q134 ∧ CheckedT2 35389440 4158449 q135) := ⟨by decide +kernel⟩

theorem ok132 : CheckedT2 34603008 4071344 q132 := certificate_g132.down.1

theorem ok133 : CheckedT2 34865152 4100503 q133 := certificate_g132.down.2.1

theorem ok134 : CheckedT2 35127296 4129459 q134 := certificate_g132.down.2.2.1

theorem ok135 : CheckedT2 35389440 4158449 q135 := certificate_g132.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g136 : PLift (CheckedT2 35651584 4187452 q136 ∧ CheckedT2 35913728 4216450 q137 ∧ CheckedT2 36175872 4245570 q138 ∧ CheckedT2 36438016 4274487 q139) := ⟨by decide +kernel⟩

theorem ok136 : CheckedT2 35651584 4187452 q136 := certificate_g136.down.1

theorem ok137 : CheckedT2 35913728 4216450 q137 := certificate_g136.down.2.1

theorem ok138 : CheckedT2 36175872 4245570 q138 := certificate_g136.down.2.2.1

theorem ok139 : CheckedT2 36438016 4274487 q139 := certificate_g136.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g140 : PLift (CheckedT2 36700160 4303440 q140 ∧ CheckedT2 36962304 4332412 q141 ∧ CheckedT2 37224448 4361245 q142 ∧ CheckedT2 37486592 4390141 q143) := ⟨by decide +kernel⟩

theorem ok140 : CheckedT2 36700160 4303440 q140 := certificate_g140.down.1

theorem ok141 : CheckedT2 36962304 4332412 q141 := certificate_g140.down.2.1

theorem ok142 : CheckedT2 37224448 4361245 q142 := certificate_g140.down.2.2.1

theorem ok143 : CheckedT2 37486592 4390141 q143 := certificate_g140.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g144 : PLift (CheckedT2 37748736 4419119 q144 ∧ CheckedT2 38010880 4448123 q145 ∧ CheckedT2 38273024 4476881 q146 ∧ CheckedT2 38535168 4505706 q147) := ⟨by decide +kernel⟩

theorem ok144 : CheckedT2 37748736 4419119 q144 := certificate_g144.down.1

theorem ok145 : CheckedT2 38010880 4448123 q145 := certificate_g144.down.2.1

theorem ok146 : CheckedT2 38273024 4476881 q146 := certificate_g144.down.2.2.1

theorem ok147 : CheckedT2 38535168 4505706 q147 := certificate_g144.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g148 : PLift (CheckedT2 38797312 4534577 q148 ∧ CheckedT2 39059456 4563408 q149 ∧ CheckedT2 39321600 4592134 q150 ∧ CheckedT2 39583744 4620986 q151) := ⟨by decide +kernel⟩

theorem ok148 : CheckedT2 38797312 4534577 q148 := certificate_g148.down.1

theorem ok149 : CheckedT2 39059456 4563408 q149 := certificate_g148.down.2.1

theorem ok150 : CheckedT2 39321600 4592134 q150 := certificate_g148.down.2.2.1

theorem ok151 : CheckedT2 39583744 4620986 q151 := certificate_g148.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g152 : PLift (CheckedT2 39845888 4649789 q152 ∧ CheckedT2 40108032 4678495 q153) := ⟨by decide +kernel⟩

theorem ok152 : CheckedT2 39845888 4649789 q152 := certificate_g152.down.1

theorem ok153 : CheckedT2 40108032 4678495 q153 := certificate_g152.down.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g154 : PLift (CheckedT3 40370176 4707362 q154 ∧ CheckedT3 40632320 4736379 q155 ∧ CheckedT3 40894464 4765105 q156 ∧ CheckedT3 41156608 4793826 q157) := ⟨by decide +kernel⟩

theorem ok154 : CheckedT3 40370176 4707362 q154 := certificate_g154.down.1

theorem ok155 : CheckedT3 40632320 4736379 q155 := certificate_g154.down.2.1

theorem ok156 : CheckedT3 40894464 4765105 q156 := certificate_g154.down.2.2.1

theorem ok157 : CheckedT3 41156608 4793826 q157 := certificate_g154.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g158 : PLift (CheckedT3 41418752 4822679 q158 ∧ CheckedT3 41680896 4851331 q159 ∧ CheckedT3 41943040 4880107 q160 ∧ CheckedT3 42205184 4908770 q161) := ⟨by decide +kernel⟩

theorem ok158 : CheckedT3 41418752 4822679 q158 := certificate_g158.down.1

theorem ok159 : CheckedT3 41680896 4851331 q159 := certificate_g158.down.2.1

theorem ok160 : CheckedT3 41943040 4880107 q160 := certificate_g158.down.2.2.1

theorem ok161 : CheckedT3 42205184 4908770 q161 := certificate_g158.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g162 : PLift (CheckedT3 42467328 4937416 q162 ∧ CheckedT3 42729472 4966164 q163 ∧ CheckedT3 42991616 4994865 q164 ∧ CheckedT3 43253760 5023544 q165) := ⟨by decide +kernel⟩

theorem ok162 : CheckedT3 42467328 4937416 q162 := certificate_g162.down.1

theorem ok163 : CheckedT3 42729472 4966164 q163 := certificate_g162.down.2.1

theorem ok164 : CheckedT3 42991616 4994865 q164 := certificate_g162.down.2.2.1

theorem ok165 : CheckedT3 43253760 5023544 q165 := certificate_g162.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g166 : PLift (CheckedT3 43515904 5052261 q166 ∧ CheckedT3 43778048 5080870 q167 ∧ CheckedT3 44040192 5109579 q168 ∧ CheckedT3 44302336 5138159 q169) := ⟨by decide +kernel⟩

theorem ok166 : CheckedT3 43515904 5052261 q166 := certificate_g166.down.1

theorem ok167 : CheckedT3 43778048 5080870 q167 := certificate_g166.down.2.1

theorem ok168 : CheckedT3 44040192 5109579 q168 := certificate_g166.down.2.2.1

theorem ok169 : CheckedT3 44302336 5138159 q169 := certificate_g166.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g170 : PLift (CheckedT3 44564480 5166886 q170 ∧ CheckedT3 44826624 5195433 q171 ∧ CheckedT3 45088768 5224037 q172 ∧ CheckedT3 45350912 5252672 q173) := ⟨by decide +kernel⟩

theorem ok170 : CheckedT3 44564480 5166886 q170 := certificate_g170.down.1

theorem ok171 : CheckedT3 44826624 5195433 q171 := certificate_g170.down.2.1

theorem ok172 : CheckedT3 45088768 5224037 q172 := certificate_g170.down.2.2.1

theorem ok173 : CheckedT3 45350912 5252672 q173 := certificate_g170.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g174 : PLift (CheckedT3 45613056 5281337 q174 ∧ CheckedT3 45875200 5309982 q175 ∧ CheckedT3 46137344 5338497 q176 ∧ CheckedT3 46399488 5367083 q177) := ⟨by decide +kernel⟩

theorem ok174 : CheckedT3 45613056 5281337 q174 := certificate_g174.down.1

theorem ok175 : CheckedT3 45875200 5309982 q175 := certificate_g174.down.2.1

theorem ok176 : CheckedT3 46137344 5338497 q176 := certificate_g174.down.2.2.1

theorem ok177 : CheckedT3 46399488 5367083 q177 := certificate_g174.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g178 : PLift (CheckedT3 46661632 5395545 q178 ∧ CheckedT3 46923776 5424088 q179 ∧ CheckedT3 47185920 5452680 q180 ∧ CheckedT3 47448064 5481337 q181) := ⟨by decide +kernel⟩

theorem ok178 : CheckedT3 46661632 5395545 q178 := certificate_g178.down.1

theorem ok179 : CheckedT3 46923776 5424088 q179 := certificate_g178.down.2.1

theorem ok180 : CheckedT3 47185920 5452680 q180 := certificate_g178.down.2.2.1

theorem ok181 : CheckedT3 47448064 5481337 q181 := certificate_g178.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g182 : PLift (CheckedT3 47710208 5509904 q182 ∧ CheckedT3 47972352 5538454 q183 ∧ CheckedT3 48234496 5566929 q184 ∧ CheckedT3 48496640 5595482 q185) := ⟨by decide +kernel⟩

theorem ok182 : CheckedT3 47710208 5509904 q182 := certificate_g182.down.1

theorem ok183 : CheckedT3 47972352 5538454 q183 := certificate_g182.down.2.1

theorem ok184 : CheckedT3 48234496 5566929 q184 := certificate_g182.down.2.2.1

theorem ok185 : CheckedT3 48496640 5595482 q185 := certificate_g182.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g186 : PLift (CheckedT3 48758784 5624006 q186 ∧ CheckedT3 49020928 5652521 q187 ∧ CheckedT3 49283072 5681053 q188 ∧ CheckedT3 49545216 5709426 q189) := ⟨by decide +kernel⟩

theorem ok186 : CheckedT3 48758784 5624006 q186 := certificate_g186.down.1

theorem ok187 : CheckedT3 49020928 5652521 q187 := certificate_g186.down.2.1

theorem ok188 : CheckedT3 49283072 5681053 q188 := certificate_g186.down.2.2.1

theorem ok189 : CheckedT3 49545216 5709426 q189 := certificate_g186.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g190 : PLift (CheckedT3 49807360 5737851 q190 ∧ CheckedT3 50069504 5766326 q191 ∧ CheckedT3 50331648 5794707 q192 ∧ CheckedT3 50593792 5823154 q193) := ⟨by decide +kernel⟩

theorem ok190 : CheckedT3 49807360 5737851 q190 := certificate_g190.down.1

theorem ok191 : CheckedT3 50069504 5766326 q191 := certificate_g190.down.2.1

theorem ok192 : CheckedT3 50331648 5794707 q192 := certificate_g190.down.2.2.1

theorem ok193 : CheckedT3 50593792 5823154 q193 := certificate_g190.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g194 : PLift (CheckedT3 50855936 5851609 q194 ∧ CheckedT3 51118080 5880108 q195 ∧ CheckedT3 51380224 5908651 q196 ∧ CheckedT3 51642368 5936992 q197) := ⟨by decide +kernel⟩

theorem ok194 : CheckedT3 50855936 5851609 q194 := certificate_g194.down.1

theorem ok195 : CheckedT3 51118080 5880108 q195 := certificate_g194.down.2.1

theorem ok196 : CheckedT3 51380224 5908651 q196 := certificate_g194.down.2.2.1

theorem ok197 : CheckedT3 51642368 5936992 q197 := certificate_g194.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g198 : PLift (CheckedT3 51904512 5965394 q198 ∧ CheckedT3 52166656 5993944 q199 ∧ CheckedT3 52428800 6022310 q200 ∧ CheckedT3 52690944 6050697 q201) := ⟨by decide +kernel⟩

theorem ok198 : CheckedT3 51904512 5965394 q198 := certificate_g198.down.1

theorem ok199 : CheckedT3 52166656 5993944 q199 := certificate_g198.down.2.1

theorem ok200 : CheckedT3 52428800 6022310 q200 := certificate_g198.down.2.2.1

theorem ok201 : CheckedT3 52690944 6050697 q201 := certificate_g198.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g202 : PLift (CheckedT3 52953088 6079030 q202 ∧ CheckedT3 53215232 6107333 q203 ∧ CheckedT3 53477376 6135660 q204 ∧ CheckedT3 53739520 6164151 q205) := ⟨by decide +kernel⟩

theorem ok202 : CheckedT3 52953088 6079030 q202 := certificate_g202.down.1

theorem ok203 : CheckedT3 53215232 6107333 q203 := certificate_g202.down.2.1

theorem ok204 : CheckedT3 53477376 6135660 q204 := certificate_g202.down.2.2.1

theorem ok205 : CheckedT3 53739520 6164151 q205 := certificate_g202.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g206 : PLift (CheckedT3 54001664 6192447 q206 ∧ CheckedT3 54263808 6220998 q207 ∧ CheckedT3 54525952 6249284 q208 ∧ CheckedT3 54788096 6277694 q209) := ⟨by decide +kernel⟩

theorem ok206 : CheckedT3 54001664 6192447 q206 := certificate_g206.down.1

theorem ok207 : CheckedT3 54263808 6220998 q207 := certificate_g206.down.2.1

theorem ok208 : CheckedT3 54525952 6249284 q208 := certificate_g206.down.2.2.1

theorem ok209 : CheckedT3 54788096 6277694 q209 := certificate_g206.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g210 : PLift (CheckedT3 55050240 6306136 q210 ∧ CheckedT3 55312384 6334222 q211 ∧ CheckedT3 55574528 6362538 q212 ∧ CheckedT3 55836672 6390697 q213) := ⟨by decide +kernel⟩

theorem ok210 : CheckedT3 55050240 6306136 q210 := certificate_g210.down.1

theorem ok211 : CheckedT3 55312384 6334222 q211 := certificate_g210.down.2.1

theorem ok212 : CheckedT3 55574528 6362538 q212 := certificate_g210.down.2.2.1

theorem ok213 : CheckedT3 55836672 6390697 q213 := certificate_g210.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g214 : PLift (CheckedT3 56098816 6419170 q214 ∧ CheckedT3 56360960 6447355 q215 ∧ CheckedT3 56623104 6475693 q216 ∧ CheckedT3 56885248 6503828 q217) := ⟨by decide +kernel⟩

theorem ok214 : CheckedT3 56098816 6419170 q214 := certificate_g214.down.1

theorem ok215 : CheckedT3 56360960 6447355 q215 := certificate_g214.down.2.1

theorem ok216 : CheckedT3 56623104 6475693 q216 := certificate_g214.down.2.2.1

theorem ok217 : CheckedT3 56885248 6503828 q217 := certificate_g214.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g218 : PLift (CheckedT3 57147392 6532058 q218 ∧ CheckedT3 57409536 6560212 q219 ∧ CheckedT3 57671680 6588448 q220 ∧ CheckedT3 57933824 6616652 q221) := ⟨by decide +kernel⟩

theorem ok218 : CheckedT3 57147392 6532058 q218 := certificate_g218.down.1

theorem ok219 : CheckedT3 57409536 6560212 q219 := certificate_g218.down.2.1

theorem ok220 : CheckedT3 57671680 6588448 q220 := certificate_g218.down.2.2.1

theorem ok221 : CheckedT3 57933824 6616652 q221 := certificate_g218.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g222 : PLift (CheckedT3 58195968 6645046 q222 ∧ CheckedT3 58458112 6673214 q223 ∧ CheckedT3 58720256 6701396 q224 ∧ CheckedT3 58982400 6729664 q225) := ⟨by decide +kernel⟩

theorem ok222 : CheckedT3 58195968 6645046 q222 := certificate_g222.down.1

theorem ok223 : CheckedT3 58458112 6673214 q223 := certificate_g222.down.2.1

theorem ok224 : CheckedT3 58720256 6701396 q224 := certificate_g222.down.2.2.1

theorem ok225 : CheckedT3 58982400 6729664 q225 := certificate_g222.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g226 : PLift (CheckedT3 59244544 6757856 q226 ∧ CheckedT3 59506688 6785934 q227 ∧ CheckedT3 59768832 6814050 q228 ∧ CheckedT3 60030976 6842341 q229) := ⟨by decide +kernel⟩

theorem ok226 : CheckedT3 59244544 6757856 q226 := certificate_g226.down.1

theorem ok227 : CheckedT3 59506688 6785934 q227 := certificate_g226.down.2.1

theorem ok228 : CheckedT3 59768832 6814050 q228 := certificate_g226.down.2.2.1

theorem ok229 : CheckedT3 60030976 6842341 q229 := certificate_g226.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g230 : PLift (CheckedT3 60293120 6870403 q230 ∧ CheckedT3 60555264 6898600 q231 ∧ CheckedT3 60817408 6926728 q232 ∧ CheckedT3 61079552 6954885 q233) := ⟨by decide +kernel⟩

theorem ok230 : CheckedT3 60293120 6870403 q230 := certificate_g230.down.1

theorem ok231 : CheckedT3 60555264 6898600 q231 := certificate_g230.down.2.1

theorem ok232 : CheckedT3 60817408 6926728 q232 := certificate_g230.down.2.2.1

theorem ok233 : CheckedT3 61079552 6954885 q233 := certificate_g230.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g234 : PLift (CheckedT3 61341696 6982924 q234 ∧ CheckedT3 61603840 7011108 q235 ∧ CheckedT3 61865984 7039324 q236 ∧ CheckedT3 62128128 7067531 q237) := ⟨by decide +kernel⟩

theorem ok234 : CheckedT3 61341696 6982924 q234 := certificate_g234.down.1

theorem ok235 : CheckedT3 61603840 7011108 q235 := certificate_g234.down.2.1

theorem ok236 : CheckedT3 61865984 7039324 q236 := certificate_g234.down.2.2.1

theorem ok237 : CheckedT3 62128128 7067531 q237 := certificate_g234.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g238 : PLift (CheckedT3 62390272 7095677 q238 ∧ CheckedT3 62652416 7123795 q239 ∧ CheckedT3 62914560 7151933 q240 ∧ CheckedT3 63176704 7180084 q241) := ⟨by decide +kernel⟩

theorem ok238 : CheckedT3 62390272 7095677 q238 := certificate_g238.down.1

theorem ok239 : CheckedT3 62652416 7123795 q239 := certificate_g238.down.2.1

theorem ok240 : CheckedT3 62914560 7151933 q240 := certificate_g238.down.2.2.1

theorem ok241 : CheckedT3 63176704 7180084 q241 := certificate_g238.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g242 : PLift (CheckedT3 63438848 7208178 q242 ∧ CheckedT3 63700992 7236242 q243 ∧ CheckedT3 63963136 7264309 q244 ∧ CheckedT3 64225280 7292394 q245) := ⟨by decide +kernel⟩

theorem ok242 : CheckedT3 63438848 7208178 q242 := certificate_g242.down.1

theorem ok243 : CheckedT3 63700992 7236242 q243 := certificate_g242.down.2.1

theorem ok244 : CheckedT3 63963136 7264309 q244 := certificate_g242.down.2.2.1

theorem ok245 : CheckedT3 64225280 7292394 q245 := certificate_g242.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g246 : PLift (CheckedT3 64487424 7320649 q246 ∧ CheckedT3 64749568 7348777 q247 ∧ CheckedT3 65011712 7376715 q248 ∧ CheckedT3 65273856 7404669 q249) := ⟨by decide +kernel⟩

theorem ok246 : CheckedT3 64487424 7320649 q246 := certificate_g246.down.1

theorem ok247 : CheckedT3 64749568 7348777 q247 := certificate_g246.down.2.1

theorem ok248 : CheckedT3 65011712 7376715 q248 := certificate_g246.down.2.2.1

theorem ok249 : CheckedT3 65273856 7404669 q249 := certificate_g246.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g250 : PLift (CheckedT3 65536000 7432898 q250 ∧ CheckedT3 65798144 7460895 q251 ∧ CheckedT3 66060288 7488883 q252 ∧ CheckedT3 66322432 7516909 q253) := ⟨by decide +kernel⟩

theorem ok250 : CheckedT3 65536000 7432898 q250 := certificate_g250.down.1

theorem ok251 : CheckedT3 65798144 7460895 q251 := certificate_g250.down.2.1

theorem ok252 : CheckedT3 66060288 7488883 q252 := certificate_g250.down.2.2.1

theorem ok253 : CheckedT3 66322432 7516909 q253 := certificate_g250.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g254 : PLift (CheckedT3 66584576 7544999 q254 ∧ CheckedT3 66846720 7572886 q255 ∧ CheckedT3 67108864 7600854 q256 ∧ CheckedT3 67371008 7628928 q257) := ⟨by decide +kernel⟩

theorem ok254 : CheckedT3 66584576 7544999 q254 := certificate_g254.down.1

theorem ok255 : CheckedT3 66846720 7572886 q255 := certificate_g254.down.2.1

theorem ok256 : CheckedT3 67108864 7600854 q256 := certificate_g254.down.2.2.1

theorem ok257 : CheckedT3 67371008 7628928 q257 := certificate_g254.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g258 : PLift (CheckedT3 67633152 7657005 q258 ∧ CheckedT3 67895296 7684875 q259 ∧ CheckedT3 68157440 7712786 q260 ∧ CheckedT3 68419584 7740944 q261) := ⟨by decide +kernel⟩

theorem ok258 : CheckedT3 67633152 7657005 q258 := certificate_g258.down.1

theorem ok259 : CheckedT3 67895296 7684875 q259 := certificate_g258.down.2.1

theorem ok260 : CheckedT3 68157440 7712786 q260 := certificate_g258.down.2.2.1

theorem ok261 : CheckedT3 68419584 7740944 q261 := certificate_g258.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g262 : PLift (CheckedT3 68681728 7768868 q262 ∧ CheckedT3 68943872 7796843 q263 ∧ CheckedT3 69206016 7824717 q264 ∧ CheckedT3 69468160 7852687 q265) := ⟨by decide +kernel⟩

theorem ok262 : CheckedT3 68681728 7768868 q262 := certificate_g262.down.1

theorem ok263 : CheckedT3 68943872 7796843 q263 := certificate_g262.down.2.1

theorem ok264 : CheckedT3 69206016 7824717 q264 := certificate_g262.down.2.2.1

theorem ok265 : CheckedT3 69468160 7852687 q265 := certificate_g262.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g266 : PLift (CheckedT3 69730304 7880674 q266 ∧ CheckedT3 69992448 7908704 q267 ∧ CheckedT3 70254592 7936564 q268 ∧ CheckedT3 70516736 7964385 q269) := ⟨by decide +kernel⟩

theorem ok266 : CheckedT3 69730304 7880674 q266 := certificate_g266.down.1

theorem ok267 : CheckedT3 69992448 7908704 q267 := certificate_g266.down.2.1

theorem ok268 : CheckedT3 70254592 7936564 q268 := certificate_g266.down.2.2.1

theorem ok269 : CheckedT3 70516736 7964385 q269 := certificate_g266.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g270 : PLift (CheckedT3 70778880 7992325 q270 ∧ CheckedT3 71041024 8020351 q271 ∧ CheckedT3 71303168 8048334 q272 ∧ CheckedT3 71565312 8076344 q273) := ⟨by decide +kernel⟩

theorem ok270 : CheckedT3 70778880 7992325 q270 := certificate_g270.down.1

theorem ok271 : CheckedT3 71041024 8020351 q271 := certificate_g270.down.2.1

theorem ok272 : CheckedT3 71303168 8048334 q272 := certificate_g270.down.2.2.1

theorem ok273 : CheckedT3 71565312 8076344 q273 := certificate_g270.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g274 : PLift (CheckedT4 71827456 8104314 q274 ∧ CheckedT4 72089600 8132267 q275 ∧ CheckedT4 72351744 8160235 q276 ∧ CheckedT4 72613888 8187927 q277) := ⟨by decide +kernel⟩

theorem ok274 : CheckedT4 71827456 8104314 q274 := certificate_g274.down.1

theorem ok275 : CheckedT4 72089600 8132267 q275 := certificate_g274.down.2.1

theorem ok276 : CheckedT4 72351744 8160235 q276 := certificate_g274.down.2.2.1

theorem ok277 : CheckedT4 72613888 8187927 q277 := certificate_g274.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g278 : PLift (CheckedT4 72876032 8215900 q278 ∧ CheckedT4 73138176 8243863 q279 ∧ CheckedT4 73400320 8271729 q280 ∧ CheckedT4 73662464 8299631 q281) := ⟨by decide +kernel⟩

theorem ok278 : CheckedT4 72876032 8215900 q278 := certificate_g278.down.1

theorem ok279 : CheckedT4 73138176 8243863 q279 := certificate_g278.down.2.1

theorem ok280 : CheckedT4 73400320 8271729 q280 := certificate_g278.down.2.2.1

theorem ok281 : CheckedT4 73662464 8299631 q281 := certificate_g278.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g282 : PLift (CheckedT4 73924608 8327472 q282 ∧ CheckedT4 74186752 8355341 q283 ∧ CheckedT4 74448896 8383237 q284 ∧ CheckedT4 74711040 8411024 q285) := ⟨by decide +kernel⟩

theorem ok282 : CheckedT4 73924608 8327472 q282 := certificate_g282.down.1

theorem ok283 : CheckedT4 74186752 8355341 q283 := certificate_g282.down.2.1

theorem ok284 : CheckedT4 74448896 8383237 q284 := certificate_g282.down.2.2.1

theorem ok285 : CheckedT4 74711040 8411024 q285 := certificate_g282.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g286 : PLift (CheckedT4 74973184 8438881 q286 ∧ CheckedT4 75235328 8466668 q287 ∧ CheckedT4 75497472 8494422 q288 ∧ CheckedT4 75759616 8522254 q289) := ⟨by decide +kernel⟩

theorem ok286 : CheckedT4 74973184 8438881 q286 := certificate_g286.down.1

theorem ok287 : CheckedT4 75235328 8466668 q287 := certificate_g286.down.2.1

theorem ok288 : CheckedT4 75497472 8494422 q288 := certificate_g286.down.2.2.1

theorem ok289 : CheckedT4 75759616 8522254 q289 := certificate_g286.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g290 : PLift (CheckedT4 76021760 8550036 q290 ∧ CheckedT4 76283904 8577709 q291 ∧ CheckedT4 76546048 8605678 q292 ∧ CheckedT4 76808192 8633462 q293) := ⟨by decide +kernel⟩

theorem ok290 : CheckedT4 76021760 8550036 q290 := certificate_g290.down.1

theorem ok291 : CheckedT4 76283904 8577709 q291 := certificate_g290.down.2.1

theorem ok292 : CheckedT4 76546048 8605678 q292 := certificate_g290.down.2.2.1

theorem ok293 : CheckedT4 76808192 8633462 q293 := certificate_g290.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g294 : PLift (CheckedT4 77070336 8661282 q294 ∧ CheckedT4 77332480 8689159 q295 ∧ CheckedT4 77594624 8716925 q296 ∧ CheckedT4 77856768 8744747 q297) := ⟨by decide +kernel⟩

theorem ok294 : CheckedT4 77070336 8661282 q294 := certificate_g294.down.1

theorem ok295 : CheckedT4 77332480 8689159 q295 := certificate_g294.down.2.1

theorem ok296 : CheckedT4 77594624 8716925 q296 := certificate_g294.down.2.2.1

theorem ok297 : CheckedT4 77856768 8744747 q297 := certificate_g294.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g298 : PLift (CheckedT4 78118912 8772552 q298 ∧ CheckedT4 78381056 8800370 q299 ∧ CheckedT4 78643200 8828150 q300 ∧ CheckedT4 78905344 8855893 q301) := ⟨by decide +kernel⟩

theorem ok298 : CheckedT4 78118912 8772552 q298 := certificate_g298.down.1

theorem ok299 : CheckedT4 78381056 8800370 q299 := certificate_g298.down.2.1

theorem ok300 : CheckedT4 78643200 8828150 q300 := certificate_g298.down.2.2.1

theorem ok301 : CheckedT4 78905344 8855893 q301 := certificate_g298.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g302 : PLift (CheckedT4 79167488 8883659 q302 ∧ CheckedT4 79429632 8911267 q303 ∧ CheckedT4 79691776 8939101 q304 ∧ CheckedT4 79953920 8966871 q305) := ⟨by decide +kernel⟩

theorem ok302 : CheckedT4 79167488 8883659 q302 := certificate_g302.down.1

theorem ok303 : CheckedT4 79429632 8911267 q303 := certificate_g302.down.2.1

theorem ok304 : CheckedT4 79691776 8939101 q304 := certificate_g302.down.2.2.1

theorem ok305 : CheckedT4 79953920 8966871 q305 := certificate_g302.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g306 : PLift (CheckedT4 80216064 8994622 q306 ∧ CheckedT4 80478208 9022533 q307 ∧ CheckedT4 80740352 9050101 q308 ∧ CheckedT4 81002496 9077795 q309) := ⟨by decide +kernel⟩

theorem ok306 : CheckedT4 80216064 8994622 q306 := certificate_g306.down.1

theorem ok307 : CheckedT4 80478208 9022533 q307 := certificate_g306.down.2.1

theorem ok308 : CheckedT4 80740352 9050101 q308 := certificate_g306.down.2.2.1

theorem ok309 : CheckedT4 81002496 9077795 q309 := certificate_g306.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g310 : PLift (CheckedT4 81264640 9105522 q310 ∧ CheckedT4 81526784 9133274 q311 ∧ CheckedT4 81788928 9161132 q312 ∧ CheckedT4 82051072 9188851 q313) := ⟨by decide +kernel⟩

theorem ok310 : CheckedT4 81264640 9105522 q310 := certificate_g310.down.1

theorem ok311 : CheckedT4 81526784 9133274 q311 := certificate_g310.down.2.1

theorem ok312 : CheckedT4 81788928 9161132 q312 := certificate_g310.down.2.2.1

theorem ok313 : CheckedT4 82051072 9188851 q313 := certificate_g310.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g314 : PLift (CheckedT4 82313216 9216572 q314 ∧ CheckedT4 82575360 9244209 q315 ∧ CheckedT4 82837504 9271757 q316 ∧ CheckedT4 83099648 9299448 q317) := ⟨by decide +kernel⟩

theorem ok314 : CheckedT4 82313216 9216572 q314 := certificate_g314.down.1

theorem ok315 : CheckedT4 82575360 9244209 q315 := certificate_g314.down.2.1

theorem ok316 : CheckedT4 82837504 9271757 q316 := certificate_g314.down.2.2.1

theorem ok317 : CheckedT4 83099648 9299448 q317 := certificate_g314.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g318 : PLift (CheckedT4 83361792 9327270 q318 ∧ CheckedT4 83623936 9354988 q319 ∧ CheckedT4 83886080 9382701 q320 ∧ CheckedT4 84148224 9410366 q321) := ⟨by decide +kernel⟩

theorem ok318 : CheckedT4 83361792 9327270 q318 := certificate_g318.down.1

theorem ok319 : CheckedT4 83623936 9354988 q319 := certificate_g318.down.2.1

theorem ok320 : CheckedT4 83886080 9382701 q320 := certificate_g318.down.2.2.1

theorem ok321 : CheckedT4 84148224 9410366 q321 := certificate_g318.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g322 : PLift (CheckedT4 84410368 9438032 q322 ∧ CheckedT4 84672512 9465753 q323 ∧ CheckedT4 84934656 9493522 q324 ∧ CheckedT4 85196800 9521233 q325) := ⟨by decide +kernel⟩

theorem ok322 : CheckedT4 84410368 9438032 q322 := certificate_g322.down.1

theorem ok323 : CheckedT4 84672512 9465753 q323 := certificate_g322.down.2.1

theorem ok324 : CheckedT4 84934656 9493522 q324 := certificate_g322.down.2.2.1

theorem ok325 : CheckedT4 85196800 9521233 q325 := certificate_g322.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g326 : PLift (CheckedT4 85458944 9548793 q326 ∧ CheckedT4 85721088 9576614 q327 ∧ CheckedT4 85983232 9604244 q328 ∧ CheckedT4 86245376 9631882 q329) := ⟨by decide +kernel⟩

theorem ok326 : CheckedT4 85458944 9548793 q326 := certificate_g326.down.1

theorem ok327 : CheckedT4 85721088 9576614 q327 := certificate_g326.down.2.1

theorem ok328 : CheckedT4 85983232 9604244 q328 := certificate_g326.down.2.2.1

theorem ok329 : CheckedT4 86245376 9631882 q329 := certificate_g326.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g330 : PLift (CheckedT4 86507520 9659504 q330 ∧ CheckedT4 86769664 9687232 q331 ∧ CheckedT4 87031808 9714874 q332 ∧ CheckedT4 87293952 9742427 q333) := ⟨by decide +kernel⟩

theorem ok330 : CheckedT4 86507520 9659504 q330 := certificate_g330.down.1

theorem ok331 : CheckedT4 86769664 9687232 q331 := certificate_g330.down.2.1

theorem ok332 : CheckedT4 87031808 9714874 q332 := certificate_g330.down.2.2.1

theorem ok333 : CheckedT4 87293952 9742427 q333 := certificate_g330.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g334 : PLift (CheckedT4 87556096 9769981 q334 ∧ CheckedT4 87818240 9797717 q335 ∧ CheckedT4 88080384 9825330 q336 ∧ CheckedT4 88342528 9852900 q337) := ⟨by decide +kernel⟩

theorem ok334 : CheckedT4 87556096 9769981 q334 := certificate_g334.down.1

theorem ok335 : CheckedT4 87818240 9797717 q335 := certificate_g334.down.2.1

theorem ok336 : CheckedT4 88080384 9825330 q336 := certificate_g334.down.2.2.1

theorem ok337 : CheckedT4 88342528 9852900 q337 := certificate_g334.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g338 : PLift (CheckedT4 88604672 9880658 q338 ∧ CheckedT4 88866816 9908218 q339 ∧ CheckedT4 89128960 9935984 q340 ∧ CheckedT4 89391104 9963432 q341) := ⟨by decide +kernel⟩

theorem ok338 : CheckedT4 88604672 9880658 q338 := certificate_g338.down.1

theorem ok339 : CheckedT4 88866816 9908218 q339 := certificate_g338.down.2.1

theorem ok340 : CheckedT4 89128960 9935984 q340 := certificate_g338.down.2.2.1

theorem ok341 : CheckedT4 89391104 9963432 q341 := certificate_g338.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g342 : PLift (CheckedT4 89653248 9991037 q342 ∧ CheckedT4 89915392 10018816 q343 ∧ CheckedT4 90177536 10046338 q344 ∧ CheckedT4 90439680 10073785 q345) := ⟨by decide +kernel⟩

theorem ok342 : CheckedT4 89653248 9991037 q342 := certificate_g342.down.1

theorem ok343 : CheckedT4 89915392 10018816 q343 := certificate_g342.down.2.1

theorem ok344 : CheckedT4 90177536 10046338 q344 := certificate_g342.down.2.2.1

theorem ok345 : CheckedT4 90439680 10073785 q345 := certificate_g342.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g346 : PLift (CheckedT4 90701824 10101275 q346 ∧ CheckedT4 90963968 10128798 q347 ∧ CheckedT4 91226112 10156243 q348 ∧ CheckedT4 91488256 10183676 q349) := ⟨by decide +kernel⟩

theorem ok346 : CheckedT4 90701824 10101275 q346 := certificate_g346.down.1

theorem ok347 : CheckedT4 90963968 10128798 q347 := certificate_g346.down.2.1

theorem ok348 : CheckedT4 91226112 10156243 q348 := certificate_g346.down.2.2.1

theorem ok349 : CheckedT4 91488256 10183676 q349 := certificate_g346.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g350 : PLift (CheckedT4 91750400 10211240 q350 ∧ CheckedT4 92012544 10238861 q351 ∧ CheckedT4 92274688 10266512 q352 ∧ CheckedT4 92536832 10294094 q353) := ⟨by decide +kernel⟩

theorem ok350 : CheckedT4 91750400 10211240 q350 := certificate_g350.down.1

theorem ok351 : CheckedT4 92012544 10238861 q351 := certificate_g350.down.2.1

theorem ok352 : CheckedT4 92274688 10266512 q352 := certificate_g350.down.2.2.1

theorem ok353 : CheckedT4 92536832 10294094 q353 := certificate_g350.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g354 : PLift (CheckedT4 92798976 10321723 q354 ∧ CheckedT4 93061120 10349236 q355 ∧ CheckedT4 93323264 10376790 q356 ∧ CheckedT4 93585408 10404276 q357) := ⟨by decide +kernel⟩

theorem ok354 : CheckedT4 92798976 10321723 q354 := certificate_g354.down.1

theorem ok355 : CheckedT4 93061120 10349236 q355 := certificate_g354.down.2.1

theorem ok356 : CheckedT4 93323264 10376790 q356 := certificate_g354.down.2.2.1

theorem ok357 : CheckedT4 93585408 10404276 q357 := certificate_g354.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g358 : PLift (CheckedT4 93847552 10431815 q358 ∧ CheckedT4 94109696 10459363 q359 ∧ CheckedT4 94371840 10486781 q360 ∧ CheckedT4 94633984 10514371 q361) := ⟨by decide +kernel⟩

theorem ok358 : CheckedT4 93847552 10431815 q358 := certificate_g358.down.1

theorem ok359 : CheckedT4 94109696 10459363 q359 := certificate_g358.down.2.1

theorem ok360 : CheckedT4 94371840 10486781 q360 := certificate_g358.down.2.2.1

theorem ok361 : CheckedT4 94633984 10514371 q361 := certificate_g358.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g362 : PLift (CheckedT4 94896128 10541809 q362 ∧ CheckedT4 95158272 10569392 q363 ∧ CheckedT4 95420416 10596820 q364 ∧ CheckedT4 95682560 10624210 q365) := ⟨by decide +kernel⟩

theorem ok362 : CheckedT4 94896128 10541809 q362 := certificate_g362.down.1

theorem ok363 : CheckedT4 95158272 10569392 q363 := certificate_g362.down.2.1

theorem ok364 : CheckedT4 95420416 10596820 q364 := certificate_g362.down.2.2.1

theorem ok365 : CheckedT4 95682560 10624210 q365 := certificate_g362.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g366 : PLift (CheckedT4 95944704 10651531 q366 ∧ CheckedT4 96206848 10679057 q367 ∧ CheckedT4 96468992 10706576 q368 ∧ CheckedT4 96731136 10733987 q369) := ⟨by decide +kernel⟩

theorem ok366 : CheckedT4 95944704 10651531 q366 := certificate_g366.down.1

theorem ok367 : CheckedT4 96206848 10679057 q367 := certificate_g366.down.2.1

theorem ok368 : CheckedT4 96468992 10706576 q368 := certificate_g366.down.2.2.1

theorem ok369 : CheckedT4 96731136 10733987 q369 := certificate_g366.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g370 : PLift (CheckedT4 96993280 10761639 q370 ∧ CheckedT4 97255424 10789152 q371 ∧ CheckedT4 97517568 10816727 q372 ∧ CheckedT4 97779712 10844105 q373) := ⟨by decide +kernel⟩

theorem ok370 : CheckedT4 96993280 10761639 q370 := certificate_g370.down.1

theorem ok371 : CheckedT4 97255424 10789152 q371 := certificate_g370.down.2.1

theorem ok372 : CheckedT4 97517568 10816727 q372 := certificate_g370.down.2.2.1

theorem ok373 : CheckedT4 97779712 10844105 q373 := certificate_g370.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g374 : PLift (CheckedT4 98041856 10871587 q374 ∧ CheckedT4 98304000 10898892 q375 ∧ CheckedT4 98566144 10926302 q376 ∧ CheckedT4 98828288 10953648 q377) := ⟨by decide +kernel⟩

theorem ok374 : CheckedT4 98041856 10871587 q374 := certificate_g374.down.1

theorem ok375 : CheckedT4 98304000 10898892 q375 := certificate_g374.down.2.1

theorem ok376 : CheckedT4 98566144 10926302 q376 := certificate_g374.down.2.2.1

theorem ok377 : CheckedT4 98828288 10953648 q377 := certificate_g374.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g378 : PLift (CheckedT4 99090432 10980936 q378 ∧ CheckedT4 99352576 11008536 q379 ∧ CheckedT4 99614720 11035856 q380 ∧ CheckedT4 99876864 11063308 q381) := ⟨by decide +kernel⟩

theorem ok378 : CheckedT4 99090432 10980936 q378 := certificate_g378.down.1

theorem ok379 : CheckedT4 99352576 11008536 q379 := certificate_g378.down.2.1

theorem ok380 : CheckedT4 99614720 11035856 q380 := certificate_g378.down.2.2.1

theorem ok381 : CheckedT4 99876864 11063308 q381 := certificate_g378.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g382 : PLift (CheckedT4 100139008 11090922 q382 ∧ CheckedT4 100401152 11118266 q383 ∧ CheckedT4 100663296 11145681 q384 ∧ CheckedT4 100925440 11173093 q385) := ⟨by decide +kernel⟩

theorem ok382 : CheckedT4 100139008 11090922 q382 := certificate_g382.down.1

theorem ok383 : CheckedT4 100401152 11118266 q383 := certificate_g382.down.2.1

theorem ok384 : CheckedT4 100663296 11145681 q384 := certificate_g382.down.2.2.1

theorem ok385 : CheckedT4 100925440 11173093 q385 := certificate_g382.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g386 : PLift (CheckedT4 101187584 11200534 q386 ∧ CheckedT4 101449728 11227890 q387 ∧ CheckedT4 101711872 11255356 q388 ∧ CheckedT4 101974016 11282745 q389) := ⟨by decide +kernel⟩

theorem ok386 : CheckedT4 101187584 11200534 q386 := certificate_g386.down.1

theorem ok387 : CheckedT4 101449728 11227890 q387 := certificate_g386.down.2.1

theorem ok388 : CheckedT4 101711872 11255356 q388 := certificate_g386.down.2.2.1

theorem ok389 : CheckedT4 101974016 11282745 q389 := certificate_g386.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g390 : PLift (CheckedT4 102236160 11310117 q390 ∧ CheckedT4 102498304 11337581 q391 ∧ CheckedT4 102760448 11364953 q392 ∧ CheckedT4 103022592 11392289 q393) := ⟨by decide +kernel⟩

theorem ok390 : CheckedT4 102236160 11310117 q390 := certificate_g390.down.1

theorem ok391 : CheckedT4 102498304 11337581 q391 := certificate_g390.down.2.1

theorem ok392 : CheckedT4 102760448 11364953 q392 := certificate_g390.down.2.2.1

theorem ok393 : CheckedT4 103022592 11392289 q393 := certificate_g390.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g394 : PLift (CheckedT4 103284736 11419688 q394 ∧ CheckedT4 103546880 11447090 q395 ∧ CheckedT4 103809024 11474539 q396 ∧ CheckedT4 104071168 11501895 q397) := ⟨by decide +kernel⟩

theorem ok394 : CheckedT4 103284736 11419688 q394 := certificate_g394.down.1

theorem ok395 : CheckedT4 103546880 11447090 q395 := certificate_g394.down.2.1

theorem ok396 : CheckedT4 103809024 11474539 q396 := certificate_g394.down.2.2.1

theorem ok397 : CheckedT4 104071168 11501895 q397 := certificate_g394.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g398 : PLift (CheckedT4 104333312 11529188 q398 ∧ CheckedT4 104595456 11556524 q399 ∧ CheckedT4 104857600 11584059 q400 ∧ CheckedT4 105119744 11611386 q401) := ⟨by decide +kernel⟩

theorem ok398 : CheckedT4 104333312 11529188 q398 := certificate_g398.down.1

theorem ok399 : CheckedT4 104595456 11556524 q399 := certificate_g398.down.2.1

theorem ok400 : CheckedT4 104857600 11584059 q400 := certificate_g398.down.2.2.1

theorem ok401 : CheckedT4 105119744 11611386 q401 := certificate_g398.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g402 : PLift (CheckedT4 105381888 11638644 q402 ∧ CheckedT4 105644032 11666006 q403 ∧ CheckedT4 105906176 11693403 q404 ∧ CheckedT4 106168320 11720707 q405) := ⟨by decide +kernel⟩

theorem ok402 : CheckedT4 105381888 11638644 q402 := certificate_g402.down.1

theorem ok403 : CheckedT4 105644032 11666006 q403 := certificate_g402.down.2.1

theorem ok404 : CheckedT4 105906176 11693403 q404 := certificate_g402.down.2.2.1

theorem ok405 : CheckedT4 106168320 11720707 q405 := certificate_g402.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g406 : PLift (CheckedT4 106430464 11747956 q406 ∧ CheckedT4 106692608 11775389 q407 ∧ CheckedT4 106954752 11802573 q408 ∧ CheckedT4 107216896 11829877 q409) := ⟨by decide +kernel⟩

theorem ok406 : CheckedT4 106430464 11747956 q406 := certificate_g406.down.1

theorem ok407 : CheckedT4 106692608 11775389 q407 := certificate_g406.down.2.1

theorem ok408 : CheckedT4 106954752 11802573 q408 := certificate_g406.down.2.2.1

theorem ok409 : CheckedT4 107216896 11829877 q409 := certificate_g406.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g410 : PLift (CheckedT4 107479040 11857384 q410 ∧ CheckedT4 107741184 11884744 q411 ∧ CheckedT4 108003328 11912035 q412 ∧ CheckedT4 108265472 11939378 q413) := ⟨by decide +kernel⟩

theorem ok410 : CheckedT4 107479040 11857384 q410 := certificate_g410.down.1

theorem ok411 : CheckedT4 107741184 11884744 q411 := certificate_g410.down.2.1

theorem ok412 : CheckedT4 108003328 11912035 q412 := certificate_g410.down.2.2.1

theorem ok413 : CheckedT4 108265472 11939378 q413 := certificate_g410.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g414 : PLift (CheckedT4 108527616 11966567 q414 ∧ CheckedT4 108789760 11993922 q415 ∧ CheckedT4 109051904 12021191 q416 ∧ CheckedT4 109314048 12048452 q417) := ⟨by decide +kernel⟩

theorem ok414 : CheckedT4 108527616 11966567 q414 := certificate_g414.down.1

theorem ok415 : CheckedT4 108789760 11993922 q415 := certificate_g414.down.2.1

theorem ok416 : CheckedT4 109051904 12021191 q416 := certificate_g414.down.2.2.1

theorem ok417 : CheckedT4 109314048 12048452 q417 := certificate_g414.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g418 : PLift (CheckedT4 109576192 12075780 q418 ∧ CheckedT4 109838336 12103060 q419 ∧ CheckedT4 110100480 12130300 q420 ∧ CheckedT4 110362624 12157526 q421) := ⟨by decide +kernel⟩

theorem ok418 : CheckedT4 109576192 12075780 q418 := certificate_g418.down.1

theorem ok419 : CheckedT4 109838336 12103060 q419 := certificate_g418.down.2.1

theorem ok420 : CheckedT4 110100480 12130300 q420 := certificate_g418.down.2.2.1

theorem ok421 : CheckedT4 110362624 12157526 q421 := certificate_g418.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g422 : PLift (CheckedT4 110624768 12184825 q422 ∧ CheckedT4 110886912 12212092 q423 ∧ CheckedT4 111149056 12239492 q424 ∧ CheckedT4 111411200 12266738 q425) := ⟨by decide +kernel⟩

theorem ok422 : CheckedT4 110624768 12184825 q422 := certificate_g422.down.1

theorem ok423 : CheckedT4 110886912 12212092 q423 := certificate_g422.down.2.1

theorem ok424 : CheckedT4 111149056 12239492 q424 := certificate_g422.down.2.2.1

theorem ok425 : CheckedT4 111411200 12266738 q425 := certificate_g422.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g426 : PLift (CheckedT4 111673344 12294132 q426 ∧ CheckedT4 111935488 12321431 q427 ∧ CheckedT4 112197632 12348795 q428) := ⟨by decide +kernel⟩

theorem ok426 : CheckedT4 111673344 12294132 q426 := certificate_g426.down.1

theorem ok427 : CheckedT4 111935488 12321431 q427 := certificate_g426.down.2.1

theorem ok428 : CheckedT4 112197632 12348795 q428 := certificate_g426.down.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g429 : PLift (CheckedT5 112459776 12375938 q429 ∧ CheckedT5 112721920 12403144 q430 ∧ CheckedT5 112984064 12430392 q431 ∧ CheckedT5 113246208 12457678 q432) := ⟨by decide +kernel⟩

theorem ok429 : CheckedT5 112459776 12375938 q429 := certificate_g429.down.1

theorem ok430 : CheckedT5 112721920 12403144 q430 := certificate_g429.down.2.1

theorem ok431 : CheckedT5 112984064 12430392 q431 := certificate_g429.down.2.2.1

theorem ok432 : CheckedT5 113246208 12457678 q432 := certificate_g429.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g433 : PLift (CheckedT5 113508352 12484932 q433 ∧ CheckedT5 113770496 12512189 q434 ∧ CheckedT5 114032640 12539215 q435 ∧ CheckedT5 114294784 12566532 q436) := ⟨by decide +kernel⟩

theorem ok433 : CheckedT5 113508352 12484932 q433 := certificate_g433.down.1

theorem ok434 : CheckedT5 113770496 12512189 q434 := certificate_g433.down.2.1

theorem ok435 : CheckedT5 114032640 12539215 q435 := certificate_g433.down.2.2.1

theorem ok436 : CheckedT5 114294784 12566532 q436 := certificate_g433.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g437 : PLift (CheckedT5 114556928 12593869 q437 ∧ CheckedT5 114819072 12620958 q438 ∧ CheckedT5 115081216 12648295 q439 ∧ CheckedT5 115343360 12675607 q440) := ⟨by decide +kernel⟩

theorem ok437 : CheckedT5 114556928 12593869 q437 := certificate_g437.down.1

theorem ok438 : CheckedT5 114819072 12620958 q438 := certificate_g437.down.2.1

theorem ok439 : CheckedT5 115081216 12648295 q439 := certificate_g437.down.2.2.1

theorem ok440 : CheckedT5 115343360 12675607 q440 := certificate_g437.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g441 : PLift (CheckedT5 115605504 12702840 q441 ∧ CheckedT5 115867648 12730123 q442 ∧ CheckedT5 116129792 12757284 q443 ∧ CheckedT5 116391936 12784465 q444) := ⟨by decide +kernel⟩

theorem ok441 : CheckedT5 115605504 12702840 q441 := certificate_g441.down.1

theorem ok442 : CheckedT5 115867648 12730123 q442 := certificate_g441.down.2.1

theorem ok443 : CheckedT5 116129792 12757284 q443 := certificate_g441.down.2.2.1

theorem ok444 : CheckedT5 116391936 12784465 q444 := certificate_g441.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g445 : PLift (CheckedT5 116654080 12811554 q445 ∧ CheckedT5 116916224 12838672 q446 ∧ CheckedT5 117178368 12865806 q447 ∧ CheckedT5 117440512 12893156 q448) := ⟨by decide +kernel⟩

theorem ok445 : CheckedT5 116654080 12811554 q445 := certificate_g445.down.1

theorem ok446 : CheckedT5 116916224 12838672 q446 := certificate_g445.down.2.1

theorem ok447 : CheckedT5 117178368 12865806 q447 := certificate_g445.down.2.2.1

theorem ok448 : CheckedT5 117440512 12893156 q448 := certificate_g445.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g449 : PLift (CheckedT5 117702656 12920435 q449 ∧ CheckedT5 117964800 12947542 q450 ∧ CheckedT5 118226944 12974759 q451 ∧ CheckedT5 118489088 13002082 q452) := ⟨by decide +kernel⟩

theorem ok449 : CheckedT5 117702656 12920435 q449 := certificate_g449.down.1

theorem ok450 : CheckedT5 117964800 12947542 q450 := certificate_g449.down.2.1

theorem ok451 : CheckedT5 118226944 12974759 q451 := certificate_g449.down.2.2.1

theorem ok452 : CheckedT5 118489088 13002082 q452 := certificate_g449.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g453 : PLift (CheckedT5 118751232 13029263 q453 ∧ CheckedT5 119013376 13056615 q454 ∧ CheckedT5 119275520 13083829 q455 ∧ CheckedT5 119537664 13110952 q456) := ⟨by decide +kernel⟩

theorem ok453 : CheckedT5 118751232 13029263 q453 := certificate_g453.down.1

theorem ok454 : CheckedT5 119013376 13056615 q454 := certificate_g453.down.2.1

theorem ok455 : CheckedT5 119275520 13083829 q455 := certificate_g453.down.2.2.1

theorem ok456 : CheckedT5 119537664 13110952 q456 := certificate_g453.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g457 : PLift (CheckedT5 119799808 13138139 q457 ∧ CheckedT5 120061952 13165316 q458 ∧ CheckedT5 120324096 13192619 q459 ∧ CheckedT5 120586240 13219802 q460) := ⟨by decide +kernel⟩

theorem ok457 : CheckedT5 119799808 13138139 q457 := certificate_g457.down.1

theorem ok458 : CheckedT5 120061952 13165316 q458 := certificate_g457.down.2.1

theorem ok459 : CheckedT5 120324096 13192619 q459 := certificate_g457.down.2.2.1

theorem ok460 : CheckedT5 120586240 13219802 q460 := certificate_g457.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g461 : PLift (CheckedT5 120848384 13246881 q461 ∧ CheckedT5 121110528 13274019 q462 ∧ CheckedT5 121372672 13301009 q463 ∧ CheckedT5 121634816 13328218 q464) := ⟨by decide +kernel⟩

theorem ok461 : CheckedT5 120848384 13246881 q461 := certificate_g461.down.1

theorem ok462 : CheckedT5 121110528 13274019 q462 := certificate_g461.down.2.1

theorem ok463 : CheckedT5 121372672 13301009 q463 := certificate_g461.down.2.2.1

theorem ok464 : CheckedT5 121634816 13328218 q464 := certificate_g461.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g465 : PLift (CheckedT5 121896960 13355270 q465 ∧ CheckedT5 122159104 13382387 q466 ∧ CheckedT5 122421248 13409776 q467 ∧ CheckedT5 122683392 13436984 q468) := ⟨by decide +kernel⟩

theorem ok465 : CheckedT5 121896960 13355270 q465 := certificate_g465.down.1

theorem ok466 : CheckedT5 122159104 13382387 q466 := certificate_g465.down.2.1

theorem ok467 : CheckedT5 122421248 13409776 q467 := certificate_g465.down.2.2.1

theorem ok468 : CheckedT5 122683392 13436984 q468 := certificate_g465.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g469 : PLift (CheckedT5 122945536 13464093 q469 ∧ CheckedT5 123207680 13491086 q470 ∧ CheckedT5 123469824 13518277 q471 ∧ CheckedT5 123731968 13545382 q472) := ⟨by decide +kernel⟩

theorem ok469 : CheckedT5 122945536 13464093 q469 := certificate_g469.down.1

theorem ok470 : CheckedT5 123207680 13491086 q470 := certificate_g469.down.2.1

theorem ok471 : CheckedT5 123469824 13518277 q471 := certificate_g469.down.2.2.1

theorem ok472 : CheckedT5 123731968 13545382 q472 := certificate_g469.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g473 : PLift (CheckedT5 123994112 13572447 q473 ∧ CheckedT5 124256256 13599667 q474 ∧ CheckedT5 124518400 13626772 q475 ∧ CheckedT5 124780544 13653946 q476) := ⟨by decide +kernel⟩

theorem ok473 : CheckedT5 123994112 13572447 q473 := certificate_g473.down.1

theorem ok474 : CheckedT5 124256256 13599667 q474 := certificate_g473.down.2.1

theorem ok475 : CheckedT5 124518400 13626772 q475 := certificate_g473.down.2.2.1

theorem ok476 : CheckedT5 124780544 13653946 q476 := certificate_g473.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g477 : PLift (CheckedT5 125042688 13680992 q477 ∧ CheckedT5 125304832 13708152 q478 ∧ CheckedT5 125566976 13735305 q479 ∧ CheckedT5 125829120 13762474 q480) := ⟨by decide +kernel⟩

theorem ok477 : CheckedT5 125042688 13680992 q477 := certificate_g477.down.1

theorem ok478 : CheckedT5 125304832 13708152 q478 := certificate_g477.down.2.1

theorem ok479 : CheckedT5 125566976 13735305 q479 := certificate_g477.down.2.2.1

theorem ok480 : CheckedT5 125829120 13762474 q480 := certificate_g477.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g481 : PLift (CheckedT5 126091264 13789462 q481 ∧ CheckedT5 126353408 13816523 q482 ∧ CheckedT5 126615552 13843573 q483 ∧ CheckedT5 126877696 13870672 q484) := ⟨by decide +kernel⟩

theorem ok481 : CheckedT5 126091264 13789462 q481 := certificate_g481.down.1

theorem ok482 : CheckedT5 126353408 13816523 q482 := certificate_g481.down.2.1

theorem ok483 : CheckedT5 126615552 13843573 q483 := certificate_g481.down.2.2.1

theorem ok484 : CheckedT5 126877696 13870672 q484 := certificate_g481.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g485 : PLift (CheckedT5 127139840 13897803 q485 ∧ CheckedT5 127401984 13924953 q486 ∧ CheckedT5 127664128 13951990 q487 ∧ CheckedT5 127926272 13979208 q488) := ⟨by decide +kernel⟩

theorem ok485 : CheckedT5 127139840 13897803 q485 := certificate_g485.down.1

theorem ok486 : CheckedT5 127401984 13924953 q486 := certificate_g485.down.2.1

theorem ok487 : CheckedT5 127664128 13951990 q487 := certificate_g485.down.2.2.1

theorem ok488 : CheckedT5 127926272 13979208 q488 := certificate_g485.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g489 : PLift (CheckedT5 128188416 14006214 q489 ∧ CheckedT5 128450560 14033116 q490 ∧ CheckedT5 128712704 14060297 q491 ∧ CheckedT5 128974848 14087403 q492) := ⟨by decide +kernel⟩

theorem ok489 : CheckedT5 128188416 14006214 q489 := certificate_g489.down.1

theorem ok490 : CheckedT5 128450560 14033116 q490 := certificate_g489.down.2.1

theorem ok491 : CheckedT5 128712704 14060297 q491 := certificate_g489.down.2.2.1

theorem ok492 : CheckedT5 128974848 14087403 q492 := certificate_g489.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g493 : PLift (CheckedT5 129236992 14114421 q493 ∧ CheckedT5 129499136 14141517 q494 ∧ CheckedT5 129761280 14168662 q495 ∧ CheckedT5 130023424 14195622 q496) := ⟨by decide +kernel⟩

theorem ok493 : CheckedT5 129236992 14114421 q493 := certificate_g493.down.1

theorem ok494 : CheckedT5 129499136 14141517 q494 := certificate_g493.down.2.1

theorem ok495 : CheckedT5 129761280 14168662 q495 := certificate_g493.down.2.2.1

theorem ok496 : CheckedT5 130023424 14195622 q496 := certificate_g493.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g497 : PLift (CheckedT5 130285568 14222638 q497 ∧ CheckedT5 130547712 14249742 q498 ∧ CheckedT5 130809856 14276875 q499 ∧ CheckedT5 131072000 14303984 q500) := ⟨by decide +kernel⟩

theorem ok497 : CheckedT5 130285568 14222638 q497 := certificate_g497.down.1

theorem ok498 : CheckedT5 130547712 14249742 q498 := certificate_g497.down.2.1

theorem ok499 : CheckedT5 130809856 14276875 q499 := certificate_g497.down.2.2.1

theorem ok500 : CheckedT5 131072000 14303984 q500 := certificate_g497.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g501 : PLift (CheckedT5 131334144 14331130 q501 ∧ CheckedT5 131596288 14358165 q502 ∧ CheckedT5 131858432 14384996 q503 ∧ CheckedT5 132120576 14411969 q504) := ⟨by decide +kernel⟩

theorem ok501 : CheckedT5 131334144 14331130 q501 := certificate_g501.down.1

theorem ok502 : CheckedT5 131596288 14358165 q502 := certificate_g501.down.2.1

theorem ok503 : CheckedT5 131858432 14384996 q503 := certificate_g501.down.2.2.1

theorem ok504 : CheckedT5 132120576 14411969 q504 := certificate_g501.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g505 : PLift (CheckedT5 132382720 14438943 q505 ∧ CheckedT5 132644864 14466055 q506 ∧ CheckedT5 132907008 14493299 q507 ∧ CheckedT5 133169152 14520299 q508) := ⟨by decide +kernel⟩

theorem ok505 : CheckedT5 132382720 14438943 q505 := certificate_g505.down.1

theorem ok506 : CheckedT5 132644864 14466055 q506 := certificate_g505.down.2.1

theorem ok507 : CheckedT5 132907008 14493299 q507 := certificate_g505.down.2.2.1

theorem ok508 : CheckedT5 133169152 14520299 q508 := certificate_g505.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g509 : PLift (CheckedT5 133431296 14547098 q509 ∧ CheckedT5 133693440 14574111 q510 ∧ CheckedT5 133955584 14601167 q511 ∧ CheckedT5 134217728 14628144 q512) := ⟨by decide +kernel⟩

theorem ok509 : CheckedT5 133431296 14547098 q509 := certificate_g509.down.1

theorem ok510 : CheckedT5 133693440 14574111 q510 := certificate_g509.down.2.1

theorem ok511 : CheckedT5 133955584 14601167 q511 := certificate_g509.down.2.2.1

theorem ok512 : CheckedT5 134217728 14628144 q512 := certificate_g509.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g513 : PLift (CheckedT5 134479872 14655245 q513 ∧ CheckedT5 134742016 14682294 q514 ∧ CheckedT5 135004160 14709128 q515 ∧ CheckedT5 135266304 14736119 q516) := ⟨by decide +kernel⟩

theorem ok513 : CheckedT5 134479872 14655245 q513 := certificate_g513.down.1

theorem ok514 : CheckedT5 134742016 14682294 q514 := certificate_g513.down.2.1

theorem ok515 : CheckedT5 135004160 14709128 q515 := certificate_g513.down.2.2.1

theorem ok516 : CheckedT5 135266304 14736119 q516 := certificate_g513.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g517 : PLift (CheckedT5 135528448 14763027 q517 ∧ CheckedT5 135790592 14789875 q518 ∧ CheckedT5 136052736 14816904 q519 ∧ CheckedT5 136314880 14844065 q520) := ⟨by decide +kernel⟩

theorem ok517 : CheckedT5 135528448 14763027 q517 := certificate_g517.down.1

theorem ok518 : CheckedT5 135790592 14789875 q518 := certificate_g517.down.2.1

theorem ok519 : CheckedT5 136052736 14816904 q519 := certificate_g517.down.2.2.1

theorem ok520 : CheckedT5 136314880 14844065 q520 := certificate_g517.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g521 : PLift (CheckedT5 136577024 14870933 q521 ∧ CheckedT5 136839168 14897896 q522 ∧ CheckedT5 137101312 14925007 q523 ∧ CheckedT5 137363456 14952116 q524) := ⟨by decide +kernel⟩

theorem ok521 : CheckedT5 136577024 14870933 q521 := certificate_g521.down.1

theorem ok522 : CheckedT5 136839168 14897896 q522 := certificate_g521.down.2.1

theorem ok523 : CheckedT5 137101312 14925007 q523 := certificate_g521.down.2.2.1

theorem ok524 : CheckedT5 137363456 14952116 q524 := certificate_g521.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g525 : PLift (CheckedT5 137625600 14979037 q525 ∧ CheckedT5 137887744 15006102 q526 ∧ CheckedT5 138149888 15032991 q527 ∧ CheckedT5 138412032 15060051 q528) := ⟨by decide +kernel⟩

theorem ok525 : CheckedT5 137625600 14979037 q525 := certificate_g525.down.1

theorem ok526 : CheckedT5 137887744 15006102 q526 := certificate_g525.down.2.1

theorem ok527 : CheckedT5 138149888 15032991 q527 := certificate_g525.down.2.2.1

theorem ok528 : CheckedT5 138412032 15060051 q528 := certificate_g525.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g529 : PLift (CheckedT5 138674176 15086968 q529 ∧ CheckedT5 138936320 15114084 q530 ∧ CheckedT5 139198464 15141005 q531 ∧ CheckedT5 139460608 15167796 q532) := ⟨by decide +kernel⟩

theorem ok529 : CheckedT5 138674176 15086968 q529 := certificate_g529.down.1

theorem ok530 : CheckedT5 138936320 15114084 q530 := certificate_g529.down.2.1

theorem ok531 : CheckedT5 139198464 15141005 q531 := certificate_g529.down.2.2.1

theorem ok532 : CheckedT5 139460608 15167796 q532 := certificate_g529.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g533 : PLift (CheckedT5 139722752 15194758 q533 ∧ CheckedT5 139984896 15221804 q534 ∧ CheckedT5 140247040 15248801 q535 ∧ CheckedT5 140509184 15275711 q536) := ⟨by decide +kernel⟩

theorem ok533 : CheckedT5 139722752 15194758 q533 := certificate_g533.down.1

theorem ok534 : CheckedT5 139984896 15221804 q534 := certificate_g533.down.2.1

theorem ok535 : CheckedT5 140247040 15248801 q535 := certificate_g533.down.2.2.1

theorem ok536 : CheckedT5 140509184 15275711 q536 := certificate_g533.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g537 : PLift (CheckedT5 140771328 15302753 q537 ∧ CheckedT5 141033472 15329679 q538 ∧ CheckedT5 141295616 15356626 q539 ∧ CheckedT5 141557760 15383519 q540) := ⟨by decide +kernel⟩

theorem ok537 : CheckedT5 140771328 15302753 q537 := certificate_g537.down.1

theorem ok538 : CheckedT5 141033472 15329679 q538 := certificate_g537.down.2.1

theorem ok539 : CheckedT5 141295616 15356626 q539 := certificate_g537.down.2.2.1

theorem ok540 : CheckedT5 141557760 15383519 q540 := certificate_g537.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g541 : PLift (CheckedT5 141819904 15410478 q541 ∧ CheckedT5 142082048 15437386 q542 ∧ CheckedT5 142344192 15464200 q543 ∧ CheckedT5 142606336 15490968 q544) := ⟨by decide +kernel⟩

theorem ok541 : CheckedT5 141819904 15410478 q541 := certificate_g541.down.1

theorem ok542 : CheckedT5 142082048 15437386 q542 := certificate_g541.down.2.1

theorem ok543 : CheckedT5 142344192 15464200 q543 := certificate_g541.down.2.2.1

theorem ok544 : CheckedT5 142606336 15490968 q544 := certificate_g541.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g545 : PLift (CheckedT5 142868480 15517959 q545 ∧ CheckedT5 143130624 15544860 q546 ∧ CheckedT5 143392768 15571682 q547 ∧ CheckedT5 143654912 15598749 q548) := ⟨by decide +kernel⟩

theorem ok545 : CheckedT5 142868480 15517959 q545 := certificate_g545.down.1

theorem ok546 : CheckedT5 143130624 15544860 q546 := certificate_g545.down.2.1

theorem ok547 : CheckedT5 143392768 15571682 q547 := certificate_g545.down.2.2.1

theorem ok548 : CheckedT5 143654912 15598749 q548 := certificate_g545.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g549 : PLift (CheckedT5 143917056 15625629 q549 ∧ CheckedT5 144179200 15652479 q550 ∧ CheckedT5 144441344 15679546 q551 ∧ CheckedT5 144703488 15706379 q552) := ⟨by decide +kernel⟩

theorem ok549 : CheckedT5 143917056 15625629 q549 := certificate_g549.down.1

theorem ok550 : CheckedT5 144179200 15652479 q550 := certificate_g549.down.2.1

theorem ok551 : CheckedT5 144441344 15679546 q551 := certificate_g549.down.2.2.1

theorem ok552 : CheckedT5 144703488 15706379 q552 := certificate_g549.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g553 : PLift (CheckedT5 144965632 15733428 q553 ∧ CheckedT5 145227776 15760173 q554 ∧ CheckedT5 145489920 15787082 q555 ∧ CheckedT5 145752064 15813981 q556) := ⟨by decide +kernel⟩

theorem ok553 : CheckedT5 144965632 15733428 q553 := certificate_g553.down.1

theorem ok554 : CheckedT5 145227776 15760173 q554 := certificate_g553.down.2.1

theorem ok555 : CheckedT5 145489920 15787082 q555 := certificate_g553.down.2.2.1

theorem ok556 : CheckedT5 145752064 15813981 q556 := certificate_g553.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g557 : PLift (CheckedT5 146014208 15840994 q557 ∧ CheckedT5 146276352 15867920 q558 ∧ CheckedT5 146538496 15894808 q559 ∧ CheckedT5 146800640 15921639 q560) := ⟨by decide +kernel⟩

theorem ok557 : CheckedT5 146014208 15840994 q557 := certificate_g557.down.1

theorem ok558 : CheckedT5 146276352 15867920 q558 := certificate_g557.down.2.1

theorem ok559 : CheckedT5 146538496 15894808 q559 := certificate_g557.down.2.2.1

theorem ok560 : CheckedT5 146800640 15921639 q560 := certificate_g557.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g561 : PLift (CheckedT5 147062784 15948593 q561 ∧ CheckedT5 147324928 15975552 q562 ∧ CheckedT5 147587072 16002324 q563 ∧ CheckedT5 147849216 16029171 q564) := ⟨by decide +kernel⟩

theorem ok561 : CheckedT5 147062784 15948593 q561 := certificate_g561.down.1

theorem ok562 : CheckedT5 147324928 15975552 q562 := certificate_g561.down.2.1

theorem ok563 : CheckedT5 147587072 16002324 q563 := certificate_g561.down.2.2.1

theorem ok564 : CheckedT5 147849216 16029171 q564 := certificate_g561.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g565 : PLift (CheckedT5 148111360 16056072 q565 ∧ CheckedT5 148373504 16082984 q566 ∧ CheckedT5 148635648 16109873 q567 ∧ CheckedT5 148897792 16136686 q568) := ⟨by decide +kernel⟩

theorem ok565 : CheckedT5 148111360 16056072 q565 := certificate_g565.down.1

theorem ok566 : CheckedT5 148373504 16082984 q566 := certificate_g565.down.2.1

theorem ok567 : CheckedT5 148635648 16109873 q567 := certificate_g565.down.2.2.1

theorem ok568 : CheckedT5 148897792 16136686 q568 := certificate_g565.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g569 : PLift (CheckedT5 149159936 16163559 q569 ∧ CheckedT5 149422080 16190346 q570 ∧ CheckedT5 149684224 16217184 q571 ∧ CheckedT5 149946368 16244147 q572) := ⟨by decide +kernel⟩

theorem ok569 : CheckedT5 149159936 16163559 q569 := certificate_g569.down.1

theorem ok570 : CheckedT5 149422080 16190346 q570 := certificate_g569.down.2.1

theorem ok571 : CheckedT5 149684224 16217184 q571 := certificate_g569.down.2.2.1

theorem ok572 : CheckedT5 149946368 16244147 q572 := certificate_g569.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g573 : PLift (CheckedT5 150208512 16271011 q573 ∧ CheckedT5 150470656 16297965 q574 ∧ CheckedT5 150732800 16324833 q575 ∧ CheckedT5 150994944 16351676 q576) := ⟨by decide +kernel⟩

theorem ok573 : CheckedT5 150208512 16271011 q573 := certificate_g573.down.1

theorem ok574 : CheckedT5 150470656 16297965 q574 := certificate_g573.down.2.1

theorem ok575 : CheckedT5 150732800 16324833 q575 := certificate_g573.down.2.2.1

theorem ok576 : CheckedT5 150994944 16351676 q576 := certificate_g573.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g577 : PLift (CheckedT5 151257088 16378467 q577 ∧ CheckedT5 151519232 16405266 q578 ∧ CheckedT5 151781376 16432099 q579 ∧ CheckedT5 152043520 16458763 q580) := ⟨by decide +kernel⟩

theorem ok577 : CheckedT5 151257088 16378467 q577 := certificate_g577.down.1

theorem ok578 : CheckedT5 151519232 16405266 q578 := certificate_g577.down.2.1

theorem ok579 : CheckedT5 151781376 16432099 q579 := certificate_g577.down.2.2.1

theorem ok580 : CheckedT5 152043520 16458763 q580 := certificate_g577.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g581 : PLift (CheckedT5 152305664 16485733 q581 ∧ CheckedT5 152567808 16512672 q582 ∧ CheckedT5 152829952 16539488 q583 ∧ CheckedT5 153092096 16566346 q584) := ⟨by decide +kernel⟩

theorem ok581 : CheckedT5 152305664 16485733 q581 := certificate_g581.down.1

theorem ok582 : CheckedT5 152567808 16512672 q582 := certificate_g581.down.2.1

theorem ok583 : CheckedT5 152829952 16539488 q583 := certificate_g581.down.2.2.1

theorem ok584 : CheckedT5 153092096 16566346 q584 := certificate_g581.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g585 : PLift (CheckedT5 153354240 16593149 q585 ∧ CheckedT5 153616384 16620056 q586 ∧ CheckedT5 153878528 16646827 q587 ∧ CheckedT5 154140672 16673813 q588) := ⟨by decide +kernel⟩

theorem ok585 : CheckedT5 153354240 16593149 q585 := certificate_g585.down.1

theorem ok586 : CheckedT5 153616384 16620056 q586 := certificate_g585.down.2.1

theorem ok587 : CheckedT5 153878528 16646827 q587 := certificate_g585.down.2.2.1

theorem ok588 : CheckedT5 154140672 16673813 q588 := certificate_g585.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g589 : PLift (CheckedT5 154402816 16700723 q589 ∧ CheckedT5 154664960 16727524 q590 ∧ CheckedT5 154927104 16754396 q591 ∧ CheckedT5 155189248 16781171 q592) := ⟨by decide +kernel⟩

theorem ok589 : CheckedT5 154402816 16700723 q589 := certificate_g589.down.1

theorem ok590 : CheckedT5 154664960 16727524 q590 := certificate_g589.down.2.1

theorem ok591 : CheckedT5 154927104 16754396 q591 := certificate_g589.down.2.2.1

theorem ok592 : CheckedT5 155189248 16781171 q592 := certificate_g589.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g593 : PLift (CheckedT5 155451392 16807906 q593 ∧ CheckedT5 155713536 16834639 q594 ∧ CheckedT5 155975680 16861449 q595 ∧ CheckedT5 156237824 16888347 q596) := ⟨by decide +kernel⟩

theorem ok593 : CheckedT5 155451392 16807906 q593 := certificate_g593.down.1

theorem ok594 : CheckedT5 155713536 16834639 q594 := certificate_g593.down.2.1

theorem ok595 : CheckedT5 155975680 16861449 q595 := certificate_g593.down.2.2.1

theorem ok596 : CheckedT5 156237824 16888347 q596 := certificate_g593.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g597 : PLift (CheckedT5 156499968 16915179 q597 ∧ CheckedT5 156762112 16941909 q598 ∧ CheckedT5 157024256 16968758 q599 ∧ CheckedT5 157286400 16995587 q600) := ⟨by decide +kernel⟩

theorem ok597 : CheckedT5 156499968 16915179 q597 := certificate_g597.down.1

theorem ok598 : CheckedT5 156762112 16941909 q598 := certificate_g597.down.2.1

theorem ok599 : CheckedT5 157024256 16968758 q599 := certificate_g597.down.2.2.1

theorem ok600 : CheckedT5 157286400 16995587 q600 := certificate_g597.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g601 : PLift (CheckedT5 157548544 17022268 q601 ∧ CheckedT5 157810688 17049090 q602 ∧ CheckedT5 158072832 17075838 q603 ∧ CheckedT5 158334976 17102627 q604) := ⟨by decide +kernel⟩

theorem ok601 : CheckedT5 157548544 17022268 q601 := certificate_g601.down.1

theorem ok602 : CheckedT5 157810688 17049090 q602 := certificate_g601.down.2.1

theorem ok603 : CheckedT5 158072832 17075838 q603 := certificate_g601.down.2.2.1

theorem ok604 : CheckedT5 158334976 17102627 q604 := certificate_g601.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g605 : PLift (CheckedT5 158597120 17129408 q605 ∧ CheckedT5 158859264 17156188 q606 ∧ CheckedT5 159121408 17183006 q607 ∧ CheckedT5 159383552 17209665 q608) := ⟨by decide +kernel⟩

theorem ok605 : CheckedT5 158597120 17129408 q605 := certificate_g605.down.1

theorem ok606 : CheckedT5 158859264 17156188 q606 := certificate_g605.down.2.1

theorem ok607 : CheckedT5 159121408 17183006 q607 := certificate_g605.down.2.2.1

theorem ok608 : CheckedT5 159383552 17209665 q608 := certificate_g605.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g609 : PLift (CheckedT5 159645696 17236328 q609 ∧ CheckedT5 159907840 17263095 q610 ∧ CheckedT5 160169984 17289833 q611 ∧ CheckedT5 160432128 17316732 q612) := ⟨by decide +kernel⟩

theorem ok609 : CheckedT5 159645696 17236328 q609 := certificate_g609.down.1

theorem ok610 : CheckedT5 159907840 17263095 q610 := certificate_g609.down.2.1

theorem ok611 : CheckedT5 160169984 17289833 q611 := certificate_g609.down.2.2.1

theorem ok612 : CheckedT5 160432128 17316732 q612 := certificate_g609.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g613 : PLift (CheckedT5 160694272 17343441 q613 ∧ CheckedT5 160956416 17370083 q614 ∧ CheckedT5 161218560 17396841 q615 ∧ CheckedT5 161480704 17423613 q616) := ⟨by decide +kernel⟩

theorem ok613 : CheckedT5 160694272 17343441 q613 := certificate_g613.down.1

theorem ok614 : CheckedT5 160956416 17370083 q614 := certificate_g613.down.2.1

theorem ok615 : CheckedT5 161218560 17396841 q615 := certificate_g613.down.2.2.1

theorem ok616 : CheckedT5 161480704 17423613 q616 := certificate_g613.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g617 : PLift (CheckedT6 161742848 17450335 q617 ∧ CheckedT6 162004992 17477232 q618 ∧ CheckedT6 162267136 17503827 q619 ∧ CheckedT6 162529280 17530664 q620) := ⟨by decide +kernel⟩

theorem ok617 : CheckedT6 161742848 17450335 q617 := certificate_g617.down.1

theorem ok618 : CheckedT6 162004992 17477232 q618 := certificate_g617.down.2.1

theorem ok619 : CheckedT6 162267136 17503827 q619 := certificate_g617.down.2.2.1

theorem ok620 : CheckedT6 162529280 17530664 q620 := certificate_g617.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g621 : PLift (CheckedT6 162791424 17557430 q621 ∧ CheckedT6 163053568 17584186 q622 ∧ CheckedT6 163315712 17611018 q623 ∧ CheckedT6 163577856 17637668 q624) := ⟨by decide +kernel⟩

theorem ok621 : CheckedT6 162791424 17557430 q621 := certificate_g621.down.1

theorem ok622 : CheckedT6 163053568 17584186 q622 := certificate_g621.down.2.1

theorem ok623 : CheckedT6 163315712 17611018 q623 := certificate_g621.down.2.2.1

theorem ok624 : CheckedT6 163577856 17637668 q624 := certificate_g621.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g625 : PLift (CheckedT6 163840000 17664412 q625 ∧ CheckedT6 164102144 17691199 q626 ∧ CheckedT6 164364288 17717837 q627 ∧ CheckedT6 164626432 17744541 q628) := ⟨by decide +kernel⟩

theorem ok625 : CheckedT6 163840000 17664412 q625 := certificate_g625.down.1

theorem ok626 : CheckedT6 164102144 17691199 q626 := certificate_g625.down.2.1

theorem ok627 : CheckedT6 164364288 17717837 q627 := certificate_g625.down.2.2.1

theorem ok628 : CheckedT6 164626432 17744541 q628 := certificate_g625.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g629 : PLift (CheckedT6 164888576 17771445 q629 ∧ CheckedT6 165150720 17797996 q630 ∧ CheckedT6 165412864 17824650 q631 ∧ CheckedT6 165675008 17851423 q632) := ⟨by decide +kernel⟩

theorem ok629 : CheckedT6 164888576 17771445 q629 := certificate_g629.down.1

theorem ok630 : CheckedT6 165150720 17797996 q630 := certificate_g629.down.2.1

theorem ok631 : CheckedT6 165412864 17824650 q631 := certificate_g629.down.2.2.1

theorem ok632 : CheckedT6 165675008 17851423 q632 := certificate_g629.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g633 : PLift (CheckedT6 165937152 17878117 q633 ∧ CheckedT6 166199296 17904748 q634 ∧ CheckedT6 166461440 17931666 q635 ∧ CheckedT6 166723584 17958262 q636) := ⟨by decide +kernel⟩

theorem ok633 : CheckedT6 165937152 17878117 q633 := certificate_g633.down.1

theorem ok634 : CheckedT6 166199296 17904748 q634 := certificate_g633.down.2.1

theorem ok635 : CheckedT6 166461440 17931666 q635 := certificate_g633.down.2.2.1

theorem ok636 : CheckedT6 166723584 17958262 q636 := certificate_g633.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g637 : PLift (CheckedT6 166985728 17984992 q637 ∧ CheckedT6 167247872 18011657 q638 ∧ CheckedT6 167510016 18038478 q639 ∧ CheckedT6 167772160 18065229 q640) := ⟨by decide +kernel⟩

theorem ok637 : CheckedT6 166985728 17984992 q637 := certificate_g637.down.1

theorem ok638 : CheckedT6 167247872 18011657 q638 := certificate_g637.down.2.1

theorem ok639 : CheckedT6 167510016 18038478 q639 := certificate_g637.down.2.2.1

theorem ok640 : CheckedT6 167772160 18065229 q640 := certificate_g637.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g641 : PLift (CheckedT6 168034304 18091792 q641 ∧ CheckedT6 168296448 18118527 q642 ∧ CheckedT6 168558592 18145171 q643 ∧ CheckedT6 168820736 18171935 q644) := ⟨by decide +kernel⟩

theorem ok641 : CheckedT6 168034304 18091792 q641 := certificate_g641.down.1

theorem ok642 : CheckedT6 168296448 18118527 q642 := certificate_g641.down.2.1

theorem ok643 : CheckedT6 168558592 18145171 q643 := certificate_g641.down.2.2.1

theorem ok644 : CheckedT6 168820736 18171935 q644 := certificate_g641.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g645 : PLift (CheckedT6 169082880 18198524 q645 ∧ CheckedT6 169345024 18225169 q646 ∧ CheckedT6 169607168 18251992 q647 ∧ CheckedT6 169869312 18278633 q648) := ⟨by decide +kernel⟩

theorem ok645 : CheckedT6 169082880 18198524 q645 := certificate_g645.down.1

theorem ok646 : CheckedT6 169345024 18225169 q646 := certificate_g645.down.2.1

theorem ok647 : CheckedT6 169607168 18251992 q647 := certificate_g645.down.2.2.1

theorem ok648 : CheckedT6 169869312 18278633 q648 := certificate_g645.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g649 : PLift (CheckedT6 170131456 18305400 q649 ∧ CheckedT6 170393600 18332159 q650 ∧ CheckedT6 170655744 18358781 q651 ∧ CheckedT6 170917888 18385578 q652) := ⟨by decide +kernel⟩

theorem ok649 : CheckedT6 170131456 18305400 q649 := certificate_g649.down.1

theorem ok650 : CheckedT6 170393600 18332159 q650 := certificate_g649.down.2.1

theorem ok651 : CheckedT6 170655744 18358781 q651 := certificate_g649.down.2.2.1

theorem ok652 : CheckedT6 170917888 18385578 q652 := certificate_g649.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g653 : PLift (CheckedT6 171180032 18412272 q653 ∧ CheckedT6 171442176 18438824 q654 ∧ CheckedT6 171704320 18465508 q655 ∧ CheckedT6 171966464 18492283 q656) := ⟨by decide +kernel⟩

theorem ok653 : CheckedT6 171180032 18412272 q653 := certificate_g653.down.1

theorem ok654 : CheckedT6 171442176 18438824 q654 := certificate_g653.down.2.1

theorem ok655 : CheckedT6 171704320 18465508 q655 := certificate_g653.down.2.2.1

theorem ok656 : CheckedT6 171966464 18492283 q656 := certificate_g653.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g657 : PLift (CheckedT6 172228608 18519085 q657 ∧ CheckedT6 172490752 18545676 q658 ∧ CheckedT6 172752896 18572239 q659 ∧ CheckedT6 173015040 18598986 q660) := ⟨by decide +kernel⟩

theorem ok657 : CheckedT6 172228608 18519085 q657 := certificate_g657.down.1

theorem ok658 : CheckedT6 172490752 18545676 q658 := certificate_g657.down.2.1

theorem ok659 : CheckedT6 172752896 18572239 q659 := certificate_g657.down.2.2.1

theorem ok660 : CheckedT6 173015040 18598986 q660 := certificate_g657.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g661 : PLift (CheckedT6 173277184 18625682 q661 ∧ CheckedT6 173539328 18652289 q662 ∧ CheckedT6 173801472 18678884 q663 ∧ CheckedT6 174063616 18705448 q664) := ⟨by decide +kernel⟩

theorem ok661 : CheckedT6 173277184 18625682 q661 := certificate_g661.down.1

theorem ok662 : CheckedT6 173539328 18652289 q662 := certificate_g661.down.2.1

theorem ok663 : CheckedT6 173801472 18678884 q663 := certificate_g661.down.2.2.1

theorem ok664 : CheckedT6 174063616 18705448 q664 := certificate_g661.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g665 : PLift (CheckedT6 174325760 18732002 q665 ∧ CheckedT6 174587904 18758719 q666 ∧ CheckedT6 174850048 18785478 q667 ∧ CheckedT6 175112192 18812233 q668) := ⟨by decide +kernel⟩

theorem ok665 : CheckedT6 174325760 18732002 q665 := certificate_g665.down.1

theorem ok666 : CheckedT6 174587904 18758719 q666 := certificate_g665.down.2.1

theorem ok667 : CheckedT6 174850048 18785478 q667 := certificate_g665.down.2.2.1

theorem ok668 : CheckedT6 175112192 18812233 q668 := certificate_g665.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g669 : PLift (CheckedT6 175374336 18838813 q669 ∧ CheckedT6 175636480 18865519 q670 ∧ CheckedT6 175898624 18892045 q671 ∧ CheckedT6 176160768 18918608 q672) := ⟨by decide +kernel⟩

theorem ok669 : CheckedT6 175374336 18838813 q669 := certificate_g669.down.1

theorem ok670 : CheckedT6 175636480 18865519 q670 := certificate_g669.down.2.1

theorem ok671 : CheckedT6 175898624 18892045 q671 := certificate_g669.down.2.2.1

theorem ok672 : CheckedT6 176160768 18918608 q672 := certificate_g669.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g673 : PLift (CheckedT6 176422912 18945365 q673 ∧ CheckedT6 176685056 18971999 q674 ∧ CheckedT6 176947200 18998630 q675 ∧ CheckedT6 177209344 19025325 q676) := ⟨by decide +kernel⟩

theorem ok673 : CheckedT6 176422912 18945365 q673 := certificate_g673.down.1

theorem ok674 : CheckedT6 176685056 18971999 q674 := certificate_g673.down.2.1

theorem ok675 : CheckedT6 176947200 18998630 q675 := certificate_g673.down.2.2.1

theorem ok676 : CheckedT6 177209344 19025325 q676 := certificate_g673.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g677 : PLift (CheckedT6 177471488 19051906 q677 ∧ CheckedT6 177733632 19078586 q678 ∧ CheckedT6 177995776 19105180 q679 ∧ CheckedT6 178257920 19131813 q680) := ⟨by decide +kernel⟩

theorem ok677 : CheckedT6 177471488 19051906 q677 := certificate_g677.down.1

theorem ok678 : CheckedT6 177733632 19078586 q678 := certificate_g677.down.2.1

theorem ok679 : CheckedT6 177995776 19105180 q679 := certificate_g677.down.2.2.1

theorem ok680 : CheckedT6 178257920 19131813 q680 := certificate_g677.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g681 : PLift (CheckedT6 178520064 19158382 q681 ∧ CheckedT6 178782208 19185006 q682 ∧ CheckedT6 179044352 19211650 q683 ∧ CheckedT6 179306496 19238188 q684) := ⟨by decide +kernel⟩

theorem ok681 : CheckedT6 178520064 19158382 q681 := certificate_g681.down.1

theorem ok682 : CheckedT6 178782208 19185006 q682 := certificate_g681.down.2.1

theorem ok683 : CheckedT6 179044352 19211650 q683 := certificate_g681.down.2.2.1

theorem ok684 : CheckedT6 179306496 19238188 q684 := certificate_g681.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g685 : PLift (CheckedT6 179568640 19264916 q685 ∧ CheckedT6 179830784 19291424 q686 ∧ CheckedT6 180092928 19317848 q687 ∧ CheckedT6 180355072 19344376 q688) := ⟨by decide +kernel⟩

theorem ok685 : CheckedT6 179568640 19264916 q685 := certificate_g685.down.1

theorem ok686 : CheckedT6 179830784 19291424 q686 := certificate_g685.down.2.1

theorem ok687 : CheckedT6 180092928 19317848 q687 := certificate_g685.down.2.2.1

theorem ok688 : CheckedT6 180355072 19344376 q688 := certificate_g685.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g689 : PLift (CheckedT6 180617216 19371041 q689 ∧ CheckedT6 180879360 19397742 q690 ∧ CheckedT6 181141504 19424327 q691 ∧ CheckedT6 181403648 19450835 q692) := ⟨by decide +kernel⟩

theorem ok689 : CheckedT6 180617216 19371041 q689 := certificate_g689.down.1

theorem ok690 : CheckedT6 180879360 19397742 q690 := certificate_g689.down.2.1

theorem ok691 : CheckedT6 181141504 19424327 q691 := certificate_g689.down.2.2.1

theorem ok692 : CheckedT6 181403648 19450835 q692 := certificate_g689.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g693 : PLift (CheckedT6 181665792 19477611 q693 ∧ CheckedT6 181927936 19504184 q694 ∧ CheckedT6 182190080 19530750 q695 ∧ CheckedT6 182452224 19557222 q696) := ⟨by decide +kernel⟩

theorem ok693 : CheckedT6 181665792 19477611 q693 := certificate_g693.down.1

theorem ok694 : CheckedT6 181927936 19504184 q694 := certificate_g693.down.2.1

theorem ok695 : CheckedT6 182190080 19530750 q695 := certificate_g693.down.2.2.1

theorem ok696 : CheckedT6 182452224 19557222 q696 := certificate_g693.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g697 : PLift (CheckedT6 182714368 19583953 q697 ∧ CheckedT6 182976512 19610510 q698 ∧ CheckedT6 183238656 19637224 q699 ∧ CheckedT6 183500800 19663820 q700) := ⟨by decide +kernel⟩

theorem ok697 : CheckedT6 182714368 19583953 q697 := certificate_g697.down.1

theorem ok698 : CheckedT6 182976512 19610510 q698 := certificate_g697.down.2.1

theorem ok699 : CheckedT6 183238656 19637224 q699 := certificate_g697.down.2.2.1

theorem ok700 : CheckedT6 183500800 19663820 q700 := certificate_g697.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g701 : PLift (CheckedT6 183762944 19690429 q701 ∧ CheckedT6 184025088 19717026 q702 ∧ CheckedT6 184287232 19743496 q703 ∧ CheckedT6 184549376 19770047 q704) := ⟨by decide +kernel⟩

theorem ok701 : CheckedT6 183762944 19690429 q701 := certificate_g701.down.1

theorem ok702 : CheckedT6 184025088 19717026 q702 := certificate_g701.down.2.1

theorem ok703 : CheckedT6 184287232 19743496 q703 := certificate_g701.down.2.2.1

theorem ok704 : CheckedT6 184549376 19770047 q704 := certificate_g701.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g705 : PLift (CheckedT6 184811520 19796553 q705 ∧ CheckedT6 185073664 19823119 q706 ∧ CheckedT6 185335808 19849665 q707 ∧ CheckedT6 185597952 19876138 q708) := ⟨by decide +kernel⟩

theorem ok705 : CheckedT6 184811520 19796553 q705 := certificate_g705.down.1

theorem ok706 : CheckedT6 185073664 19823119 q706 := certificate_g705.down.2.1

theorem ok707 : CheckedT6 185335808 19849665 q707 := certificate_g705.down.2.2.1

theorem ok708 : CheckedT6 185597952 19876138 q708 := certificate_g705.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g709 : PLift (CheckedT6 185860096 19902633 q709 ∧ CheckedT6 186122240 19929314 q710 ∧ CheckedT6 186384384 19955787 q711 ∧ CheckedT6 186646528 19982301 q712) := ⟨by decide +kernel⟩

theorem ok709 : CheckedT6 185860096 19902633 q709 := certificate_g709.down.1

theorem ok710 : CheckedT6 186122240 19929314 q710 := certificate_g709.down.2.1

theorem ok711 : CheckedT6 186384384 19955787 q711 := certificate_g709.down.2.2.1

theorem ok712 : CheckedT6 186646528 19982301 q712 := certificate_g709.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g713 : PLift (CheckedT6 186908672 20008984 q713 ∧ CheckedT6 187170816 20035491 q714 ∧ CheckedT6 187432960 20062206 q715 ∧ CheckedT6 187695104 20088877 q716) := ⟨by decide +kernel⟩

theorem ok713 : CheckedT6 186908672 20008984 q713 := certificate_g713.down.1

theorem ok714 : CheckedT6 187170816 20035491 q714 := certificate_g713.down.2.1

theorem ok715 : CheckedT6 187432960 20062206 q715 := certificate_g713.down.2.2.1

theorem ok716 : CheckedT6 187695104 20088877 q716 := certificate_g713.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g717 : PLift (CheckedT6 187957248 20115456 q717 ∧ CheckedT6 188219392 20142008 q718 ∧ CheckedT6 188481536 20168673 q719 ∧ CheckedT6 188743680 20195204 q720) := ⟨by decide +kernel⟩

theorem ok717 : CheckedT6 187957248 20115456 q717 := certificate_g717.down.1

theorem ok718 : CheckedT6 188219392 20142008 q718 := certificate_g717.down.2.1

theorem ok719 : CheckedT6 188481536 20168673 q719 := certificate_g717.down.2.2.1

theorem ok720 : CheckedT6 188743680 20195204 q720 := certificate_g717.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g721 : PLift (CheckedT6 189005824 20221912 q721 ∧ CheckedT6 189267968 20248588 q722 ∧ CheckedT6 189530112 20275092 q723 ∧ CheckedT6 189792256 20301616 q724) := ⟨by decide +kernel⟩

theorem ok721 : CheckedT6 189005824 20221912 q721 := certificate_g721.down.1

theorem ok722 : CheckedT6 189267968 20248588 q722 := certificate_g721.down.2.1

theorem ok723 : CheckedT6 189530112 20275092 q723 := certificate_g721.down.2.2.1

theorem ok724 : CheckedT6 189792256 20301616 q724 := certificate_g721.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g725 : PLift (CheckedT6 190054400 20328207 q725 ∧ CheckedT6 190316544 20354865 q726 ∧ CheckedT6 190578688 20381432 q727 ∧ CheckedT6 190840832 20407978 q728) := ⟨by decide +kernel⟩

theorem ok725 : CheckedT6 190054400 20328207 q725 := certificate_g725.down.1

theorem ok726 : CheckedT6 190316544 20354865 q726 := certificate_g725.down.2.1

theorem ok727 : CheckedT6 190578688 20381432 q727 := certificate_g725.down.2.2.1

theorem ok728 : CheckedT6 190840832 20407978 q728 := certificate_g725.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g729 : PLift (CheckedT6 191102976 20434415 q729 ∧ CheckedT6 191365120 20461021 q730 ∧ CheckedT6 191627264 20487570 q731 ∧ CheckedT6 191889408 20514070 q732) := ⟨by decide +kernel⟩

theorem ok729 : CheckedT6 191102976 20434415 q729 := certificate_g729.down.1

theorem ok730 : CheckedT6 191365120 20461021 q730 := certificate_g729.down.2.1

theorem ok731 : CheckedT6 191627264 20487570 q731 := certificate_g729.down.2.2.1

theorem ok732 : CheckedT6 191889408 20514070 q732 := certificate_g729.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g733 : PLift (CheckedT6 192151552 20540582 q733 ∧ CheckedT6 192413696 20567029 q734 ∧ CheckedT6 192675840 20593526 q735 ∧ CheckedT6 192937984 20619987 q736) := ⟨by decide +kernel⟩

theorem ok733 : CheckedT6 192151552 20540582 q733 := certificate_g733.down.1

theorem ok734 : CheckedT6 192413696 20567029 q734 := certificate_g733.down.2.1

theorem ok735 : CheckedT6 192675840 20593526 q735 := certificate_g733.down.2.2.1

theorem ok736 : CheckedT6 192937984 20619987 q736 := certificate_g733.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g737 : PLift (CheckedT6 193200128 20646421 q737 ∧ CheckedT6 193462272 20672956 q738 ∧ CheckedT6 193724416 20699560 q739 ∧ CheckedT6 193986560 20726104 q740) := ⟨by decide +kernel⟩

theorem ok737 : CheckedT6 193200128 20646421 q737 := certificate_g737.down.1

theorem ok738 : CheckedT6 193462272 20672956 q738 := certificate_g737.down.2.1

theorem ok739 : CheckedT6 193724416 20699560 q739 := certificate_g737.down.2.2.1

theorem ok740 : CheckedT6 193986560 20726104 q740 := certificate_g737.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g741 : PLift (CheckedT6 194248704 20752621 q741 ∧ CheckedT6 194510848 20779048 q742 ∧ CheckedT6 194772992 20805608 q743 ∧ CheckedT6 195035136 20832014 q744) := ⟨by decide +kernel⟩

theorem ok741 : CheckedT6 194248704 20752621 q741 := certificate_g741.down.1

theorem ok742 : CheckedT6 194510848 20779048 q742 := certificate_g741.down.2.1

theorem ok743 : CheckedT6 194772992 20805608 q743 := certificate_g741.down.2.2.1

theorem ok744 : CheckedT6 195035136 20832014 q744 := certificate_g741.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g745 : PLift (CheckedT6 195297280 20858397 q745 ∧ CheckedT6 195559424 20884907 q746 ∧ CheckedT6 195821568 20911423 q747 ∧ CheckedT6 196083712 20938029 q748) := ⟨by decide +kernel⟩

theorem ok745 : CheckedT6 195297280 20858397 q745 := certificate_g745.down.1

theorem ok746 : CheckedT6 195559424 20884907 q746 := certificate_g745.down.2.1

theorem ok747 : CheckedT6 195821568 20911423 q747 := certificate_g745.down.2.2.1

theorem ok748 : CheckedT6 196083712 20938029 q748 := certificate_g745.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g749 : PLift (CheckedT6 196345856 20964606 q749 ∧ CheckedT6 196608000 20990918 q750 ∧ CheckedT6 196870144 21017369 q751 ∧ CheckedT6 197132288 21043955 q752) := ⟨by decide +kernel⟩

theorem ok749 : CheckedT6 196345856 20964606 q749 := certificate_g749.down.1

theorem ok750 : CheckedT6 196608000 20990918 q750 := certificate_g749.down.2.1

theorem ok751 : CheckedT6 196870144 21017369 q751 := certificate_g749.down.2.2.1

theorem ok752 : CheckedT6 197132288 21043955 q752 := certificate_g749.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g753 : PLift (CheckedT6 197394432 21070317 q753 ∧ CheckedT6 197656576 21097029 q754 ∧ CheckedT6 197918720 21123399 q755 ∧ CheckedT6 198180864 21149704 q756) := ⟨by decide +kernel⟩

theorem ok753 : CheckedT6 197394432 21070317 q753 := certificate_g753.down.1

theorem ok754 : CheckedT6 197656576 21097029 q754 := certificate_g753.down.2.1

theorem ok755 : CheckedT6 197918720 21123399 q755 := certificate_g753.down.2.2.1

theorem ok756 : CheckedT6 198180864 21149704 q756 := certificate_g753.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g757 : PLift (CheckedT6 198443008 21176196 q757 ∧ CheckedT6 198705152 21202685 q758 ∧ CheckedT6 198967296 21229275 q759 ∧ CheckedT6 199229440 21255759 q760) := ⟨by decide +kernel⟩

theorem ok757 : CheckedT6 198443008 21176196 q757 := certificate_g757.down.1

theorem ok758 : CheckedT6 198705152 21202685 q758 := certificate_g757.down.2.1

theorem ok759 : CheckedT6 198967296 21229275 q759 := certificate_g757.down.2.2.1

theorem ok760 : CheckedT6 199229440 21255759 q760 := certificate_g757.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g761 : PLift (CheckedT6 199491584 21282092 q761 ∧ CheckedT6 199753728 21308551 q762 ∧ CheckedT6 200015872 21335228 q763 ∧ CheckedT6 200278016 21361600 q764) := ⟨by decide +kernel⟩

theorem ok761 : CheckedT6 199491584 21282092 q761 := certificate_g761.down.1

theorem ok762 : CheckedT6 199753728 21308551 q762 := certificate_g761.down.2.1

theorem ok763 : CheckedT6 200015872 21335228 q763 := certificate_g761.down.2.2.1

theorem ok764 : CheckedT6 200278016 21361600 q764 := certificate_g761.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g765 : PLift (CheckedT6 200540160 21388050 q765 ∧ CheckedT6 200802304 21414453 q766 ∧ CheckedT6 201064448 21441017 q767 ∧ CheckedT6 201326592 21467426 q768) := ⟨by decide +kernel⟩

theorem ok765 : CheckedT6 200540160 21388050 q765 := certificate_g765.down.1

theorem ok766 : CheckedT6 200802304 21414453 q766 := certificate_g765.down.2.1

theorem ok767 : CheckedT6 201064448 21441017 q767 := certificate_g765.down.2.2.1

theorem ok768 : CheckedT6 201326592 21467426 q768 := certificate_g765.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g769 : PLift (CheckedT6 201588736 21493896 q769 ∧ CheckedT6 201850880 21520424 q770 ∧ CheckedT6 202113024 21546883 q771 ∧ CheckedT6 202375168 21573273 q772) := ⟨by decide +kernel⟩

theorem ok769 : CheckedT6 201588736 21493896 q769 := certificate_g769.down.1

theorem ok770 : CheckedT6 201850880 21520424 q770 := certificate_g769.down.2.1

theorem ok771 : CheckedT6 202113024 21546883 q771 := certificate_g769.down.2.2.1

theorem ok772 : CheckedT6 202375168 21573273 q772 := certificate_g769.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g773 : PLift (CheckedT6 202637312 21599774 q773 ∧ CheckedT6 202899456 21626217 q774 ∧ CheckedT6 203161600 21652823 q775 ∧ CheckedT6 203423744 21679098 q776) := ⟨by decide +kernel⟩

theorem ok773 : CheckedT6 202637312 21599774 q773 := certificate_g773.down.1

theorem ok774 : CheckedT6 202899456 21626217 q774 := certificate_g773.down.2.1

theorem ok775 : CheckedT6 203161600 21652823 q775 := certificate_g773.down.2.2.1

theorem ok776 : CheckedT6 203423744 21679098 q776 := certificate_g773.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g777 : PLift (CheckedT6 203685888 21705628 q777 ∧ CheckedT6 203948032 21732019 q778 ∧ CheckedT6 204210176 21758413 q779 ∧ CheckedT6 204472320 21784865 q780) := ⟨by decide +kernel⟩

theorem ok777 : CheckedT6 203685888 21705628 q777 := certificate_g777.down.1

theorem ok778 : CheckedT6 203948032 21732019 q778 := certificate_g777.down.2.1

theorem ok779 : CheckedT6 204210176 21758413 q779 := certificate_g777.down.2.2.1

theorem ok780 : CheckedT6 204472320 21784865 q780 := certificate_g777.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g781 : PLift (CheckedT6 204734464 21811162 q781 ∧ CheckedT6 204996608 21837682 q782 ∧ CheckedT6 205258752 21864088 q783 ∧ CheckedT6 205520896 21890594 q784) := ⟨by decide +kernel⟩

theorem ok781 : CheckedT6 204734464 21811162 q781 := certificate_g781.down.1

theorem ok782 : CheckedT6 204996608 21837682 q782 := certificate_g781.down.2.1

theorem ok783 : CheckedT6 205258752 21864088 q783 := certificate_g781.down.2.2.1

theorem ok784 : CheckedT6 205520896 21890594 q784 := certificate_g781.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g785 : PLift (CheckedT6 205783040 21917026 q785 ∧ CheckedT6 206045184 21943453 q786 ∧ CheckedT6 206307328 21969802 q787 ∧ CheckedT6 206569472 21996316 q788) := ⟨by decide +kernel⟩

theorem ok785 : CheckedT6 205783040 21917026 q785 := certificate_g785.down.1

theorem ok786 : CheckedT6 206045184 21943453 q786 := certificate_g785.down.2.1

theorem ok787 : CheckedT6 206307328 21969802 q787 := certificate_g785.down.2.2.1

theorem ok788 : CheckedT6 206569472 21996316 q788 := certificate_g785.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g789 : PLift (CheckedT6 206831616 22022713 q789 ∧ CheckedT6 207093760 22049184 q790 ∧ CheckedT6 207355904 22075631 q791 ∧ CheckedT6 207618048 22102082 q792) := ⟨by decide +kernel⟩

theorem ok789 : CheckedT6 206831616 22022713 q789 := certificate_g789.down.1

theorem ok790 : CheckedT6 207093760 22049184 q790 := certificate_g789.down.2.1

theorem ok791 : CheckedT6 207355904 22075631 q791 := certificate_g789.down.2.2.1

theorem ok792 : CheckedT6 207618048 22102082 q792 := certificate_g789.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g793 : PLift (CheckedT6 207880192 22128429 q793 ∧ CheckedT6 208142336 22154850 q794 ∧ CheckedT6 208404480 22181336 q795 ∧ CheckedT6 208666624 22207802 q796) := ⟨by decide +kernel⟩

theorem ok793 : CheckedT6 207880192 22128429 q793 := certificate_g793.down.1

theorem ok794 : CheckedT6 208142336 22154850 q794 := certificate_g793.down.2.1

theorem ok795 : CheckedT6 208404480 22181336 q795 := certificate_g793.down.2.2.1

theorem ok796 : CheckedT6 208666624 22207802 q796 := certificate_g793.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g797 : PLift (CheckedT6 208928768 22234182 q797 ∧ CheckedT6 209190912 22260547 q798 ∧ CheckedT6 209453056 22286934 q799 ∧ CheckedT6 209715200 22313219 q800) := ⟨by decide +kernel⟩

theorem ok797 : CheckedT6 208928768 22234182 q797 := certificate_g797.down.1

theorem ok798 : CheckedT6 209190912 22260547 q798 := certificate_g797.down.2.1

theorem ok799 : CheckedT6 209453056 22286934 q799 := certificate_g797.down.2.2.1

theorem ok800 : CheckedT6 209715200 22313219 q800 := certificate_g797.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g801 : PLift (CheckedT6 209977344 22339562 q801 ∧ CheckedT6 210239488 22365878 q802 ∧ CheckedT6 210501632 22392343 q803 ∧ CheckedT6 210763776 22418755 q804) := ⟨by decide +kernel⟩

theorem ok801 : CheckedT6 209977344 22339562 q801 := certificate_g801.down.1

theorem ok802 : CheckedT6 210239488 22365878 q802 := certificate_g801.down.2.1

theorem ok803 : CheckedT6 210501632 22392343 q803 := certificate_g801.down.2.2.1

theorem ok804 : CheckedT6 210763776 22418755 q804 := certificate_g801.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g805 : PLift (CheckedT6 211025920 22445265 q805 ∧ CheckedT6 211288064 22471575 q806 ∧ CheckedT6 211550208 22497992 q807 ∧ CheckedT6 211812352 22524466 q808) := ⟨by decide +kernel⟩

theorem ok805 : CheckedT6 211025920 22445265 q805 := certificate_g805.down.1

theorem ok806 : CheckedT6 211288064 22471575 q806 := certificate_g805.down.2.1

theorem ok807 : CheckedT6 211550208 22497992 q807 := certificate_g805.down.2.2.1

theorem ok808 : CheckedT6 211812352 22524466 q808 := certificate_g805.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g809 : PLift (CheckedT6 212074496 22550755 q809 ∧ CheckedT6 212336640 22577374 q810 ∧ CheckedT6 212598784 22603762 q811 ∧ CheckedT6 212860928 22630259 q812) := ⟨by decide +kernel⟩

theorem ok809 : CheckedT6 212074496 22550755 q809 := certificate_g809.down.1

theorem ok810 : CheckedT6 212336640 22577374 q810 := certificate_g809.down.2.1

theorem ok811 : CheckedT6 212598784 22603762 q811 := certificate_g809.down.2.2.1

theorem ok812 : CheckedT6 212860928 22630259 q812 := certificate_g809.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g813 : PLift (CheckedT6 213123072 22656631 q813 ∧ CheckedT6 213385216 22682941 q814 ∧ CheckedT6 213647360 22709218 q815 ∧ CheckedT6 213909504 22735639 q816) := ⟨by decide +kernel⟩

theorem ok813 : CheckedT6 213123072 22656631 q813 := certificate_g813.down.1

theorem ok814 : CheckedT6 213385216 22682941 q814 := certificate_g813.down.2.1

theorem ok815 : CheckedT6 213647360 22709218 q815 := certificate_g813.down.2.2.1

theorem ok816 : CheckedT6 213909504 22735639 q816 := certificate_g813.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g817 : PLift (CheckedT6 214171648 22762061 q817 ∧ CheckedT6 214433792 22788451 q818 ∧ CheckedT6 214695936 22814721 q819 ∧ CheckedT6 214958080 22841114 q820) := ⟨by decide +kernel⟩

theorem ok817 : CheckedT6 214171648 22762061 q817 := certificate_g817.down.1

theorem ok818 : CheckedT6 214433792 22788451 q818 := certificate_g817.down.2.1

theorem ok819 : CheckedT6 214695936 22814721 q819 := certificate_g817.down.2.2.1

theorem ok820 : CheckedT6 214958080 22841114 q820 := certificate_g817.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g821 : PLift (CheckedT6 215220224 22867487 q821 ∧ CheckedT6 215482368 22893889 q822 ∧ CheckedT6 215744512 22920203 q823 ∧ CheckedT6 216006656 22946554 q824) := ⟨by decide +kernel⟩

theorem ok821 : CheckedT6 215220224 22867487 q821 := certificate_g821.down.1

theorem ok822 : CheckedT6 215482368 22893889 q822 := certificate_g821.down.2.1

theorem ok823 : CheckedT6 215744512 22920203 q823 := certificate_g821.down.2.2.1

theorem ok824 : CheckedT6 216006656 22946554 q824 := certificate_g821.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g825 : PLift (CheckedT6 216268800 22972863 q825 ∧ CheckedT6 216530944 22999192 q826 ∧ CheckedT6 216793088 23025416 q827 ∧ CheckedT6 217055232 23051836 q828) := ⟨by decide +kernel⟩

theorem ok825 : CheckedT6 216268800 22972863 q825 := certificate_g825.down.1

theorem ok826 : CheckedT6 216530944 22999192 q826 := certificate_g825.down.2.1

theorem ok827 : CheckedT6 216793088 23025416 q827 := certificate_g825.down.2.2.1

theorem ok828 : CheckedT6 217055232 23051836 q828 := certificate_g825.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g829 : PLift (CheckedT6 217317376 23078404 q829 ∧ CheckedT6 217579520 23104650 q830 ∧ CheckedT6 217841664 23130999 q831 ∧ CheckedT6 218103808 23157260 q832) := ⟨by decide +kernel⟩

theorem ok829 : CheckedT6 217317376 23078404 q829 := certificate_g829.down.1

theorem ok830 : CheckedT6 217579520 23104650 q830 := certificate_g829.down.2.1

theorem ok831 : CheckedT6 217841664 23130999 q831 := certificate_g829.down.2.2.1

theorem ok832 : CheckedT6 218103808 23157260 q832 := certificate_g829.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g833 : PLift (CheckedT6 218365952 23183695 q833 ∧ CheckedT6 218628096 23209990 q834 ∧ CheckedT6 218890240 23236439 q835 ∧ CheckedT6 219152384 23262688 q836) := ⟨by decide +kernel⟩

theorem ok833 : CheckedT6 218365952 23183695 q833 := certificate_g833.down.1

theorem ok834 : CheckedT6 218628096 23209990 q834 := certificate_g833.down.2.1

theorem ok835 : CheckedT6 218890240 23236439 q835 := certificate_g833.down.2.2.1

theorem ok836 : CheckedT6 219152384 23262688 q836 := certificate_g833.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g837 : PLift (CheckedT6 219414528 23289138 q837 ∧ CheckedT6 219676672 23315418 q838 ∧ CheckedT6 219938816 23341822 q839 ∧ CheckedT6 220200960 23368047 q840) := ⟨by decide +kernel⟩

theorem ok837 : CheckedT6 219414528 23289138 q837 := certificate_g837.down.1

theorem ok838 : CheckedT6 219676672 23315418 q838 := certificate_g837.down.2.1

theorem ok839 : CheckedT6 219938816 23341822 q839 := certificate_g837.down.2.2.1

theorem ok840 : CheckedT6 220200960 23368047 q840 := certificate_g837.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g841 : PLift (Checked 220463104 23394555 q841 ∧ Checked 220725248 23420928 q842 ∧ Checked 220987392 23447230 q843 ∧ Checked 221249536 23473616 q844) := ⟨by decide +kernel⟩

theorem ok841 : Checked 220463104 23394555 q841 := certificate_g841.down.1

theorem ok842 : Checked 220725248 23420928 q842 := certificate_g841.down.2.1

theorem ok843 : Checked 220987392 23447230 q843 := certificate_g841.down.2.2.1

theorem ok844 : Checked 221249536 23473616 q844 := certificate_g841.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g845 : PLift (Checked 221511680 23500102 q845 ∧ Checked 221773824 23526522 q846 ∧ Checked 222035968 23552702 q847 ∧ Checked 222298112 23579070 q848) := ⟨by decide +kernel⟩

theorem ok845 : Checked 221511680 23500102 q845 := certificate_g845.down.1

theorem ok846 : Checked 221773824 23526522 q846 := certificate_g845.down.2.1

theorem ok847 : Checked 222035968 23552702 q847 := certificate_g845.down.2.2.1

theorem ok848 : Checked 222298112 23579070 q848 := certificate_g845.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g849 : PLift (Checked 222560256 23605352 q849 ∧ Checked 222822400 23631609 q850 ∧ Checked 223084544 23657915 q851 ∧ Checked 223346688 23684307 q852) := ⟨by decide +kernel⟩

theorem ok849 : Checked 222560256 23605352 q849 := certificate_g849.down.1

theorem ok850 : Checked 222822400 23631609 q850 := certificate_g849.down.2.1

theorem ok851 : Checked 223084544 23657915 q851 := certificate_g849.down.2.2.1

theorem ok852 : Checked 223346688 23684307 q852 := certificate_g849.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g853 : PLift (Checked 223608832 23710525 q853 ∧ Checked 223870976 23737016 q854 ∧ Checked 224133120 23763327 q855 ∧ Checked 224395264 23789557 q856) := ⟨by decide +kernel⟩

theorem ok853 : Checked 223608832 23710525 q853 := certificate_g853.down.1

theorem ok854 : Checked 223870976 23737016 q854 := certificate_g853.down.2.1

theorem ok855 : Checked 224133120 23763327 q855 := certificate_g853.down.2.2.1

theorem ok856 : Checked 224395264 23789557 q856 := certificate_g853.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g857 : PLift (Checked 224657408 23815892 q857 ∧ Checked 224919552 23842272 q858 ∧ Checked 225181696 23868430 q859 ∧ Checked 225443840 23894761 q860) := ⟨by decide +kernel⟩

theorem ok857 : Checked 224657408 23815892 q857 := certificate_g857.down.1

theorem ok858 : Checked 224919552 23842272 q858 := certificate_g857.down.2.1

theorem ok859 : Checked 225181696 23868430 q859 := certificate_g857.down.2.2.1

theorem ok860 : Checked 225443840 23894761 q860 := certificate_g857.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g861 : PLift (Checked 225705984 23921162 q861 ∧ Checked 225968128 23947457 q862 ∧ Checked 226230272 23973741 q863 ∧ Checked 226492416 24000007 q864) := ⟨by decide +kernel⟩

theorem ok861 : Checked 225705984 23921162 q861 := certificate_g861.down.1

theorem ok862 : Checked 225968128 23947457 q862 := certificate_g861.down.2.1

theorem ok863 : Checked 226230272 23973741 q863 := certificate_g861.down.2.2.1

theorem ok864 : Checked 226492416 24000007 q864 := certificate_g861.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g865 : PLift (Checked 226754560 24026276 q865 ∧ Checked 227016704 24052695 q866 ∧ Checked 227278848 24078927 q867 ∧ Checked 227540992 24105191 q868) := ⟨by decide +kernel⟩

theorem ok865 : Checked 226754560 24026276 q865 := certificate_g865.down.1

theorem ok866 : Checked 227016704 24052695 q866 := certificate_g865.down.2.1

theorem ok867 : Checked 227278848 24078927 q867 := certificate_g865.down.2.2.1

theorem ok868 : Checked 227540992 24105191 q868 := certificate_g865.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g869 : PLift (Checked 227803136 24131580 q869 ∧ Checked 228065280 24157938 q870 ∧ Checked 228327424 24184416 q871 ∧ Checked 228589568 24210584 q872) := ⟨by decide +kernel⟩

theorem ok869 : Checked 227803136 24131580 q869 := certificate_g869.down.1

theorem ok870 : Checked 228065280 24157938 q870 := certificate_g869.down.2.1

theorem ok871 : Checked 228327424 24184416 q871 := certificate_g869.down.2.2.1

theorem ok872 : Checked 228589568 24210584 q872 := certificate_g869.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g873 : PLift (Checked 228851712 24236814 q873 ∧ Checked 229113856 24263064 q874 ∧ Checked 229376000 24289322 q875 ∧ Checked 229638144 24315613 q876) := ⟨by decide +kernel⟩

theorem ok873 : Checked 228851712 24236814 q873 := certificate_g873.down.1

theorem ok874 : Checked 229113856 24263064 q874 := certificate_g873.down.2.1

theorem ok875 : Checked 229376000 24289322 q875 := certificate_g873.down.2.2.1

theorem ok876 : Checked 229638144 24315613 q876 := certificate_g873.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g877 : PLift (Checked 229900288 24341876 q877 ∧ Checked 230162432 24368111 q878 ∧ Checked 230424576 24394424 q879 ∧ Checked 230686720 24420672 q880) := ⟨by decide +kernel⟩

theorem ok877 : Checked 229900288 24341876 q877 := certificate_g877.down.1

theorem ok878 : Checked 230162432 24368111 q878 := certificate_g877.down.2.1

theorem ok879 : Checked 230424576 24394424 q879 := certificate_g877.down.2.2.1

theorem ok880 : Checked 230686720 24420672 q880 := certificate_g877.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g881 : PLift (Checked 230948864 24446934 q881 ∧ Checked 231211008 24473182 q882 ∧ Checked 231473152 24499588 q883 ∧ Checked 231735296 24525888 q884) := ⟨by decide +kernel⟩

theorem ok881 : Checked 230948864 24446934 q881 := certificate_g881.down.1

theorem ok882 : Checked 231211008 24473182 q882 := certificate_g881.down.2.1

theorem ok883 : Checked 231473152 24499588 q883 := certificate_g881.down.2.2.1

theorem ok884 : Checked 231735296 24525888 q884 := certificate_g881.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g885 : PLift (Checked 231997440 24552253 q885 ∧ Checked 232259584 24578461 q886 ∧ Checked 232521728 24604715 q887 ∧ Checked 232783872 24630940 q888) := ⟨by decide +kernel⟩

theorem ok885 : Checked 231997440 24552253 q885 := certificate_g885.down.1

theorem ok886 : Checked 232259584 24578461 q886 := certificate_g885.down.2.1

theorem ok887 : Checked 232521728 24604715 q887 := certificate_g885.down.2.2.1

theorem ok888 : Checked 232783872 24630940 q888 := certificate_g885.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g889 : PLift (Checked 233046016 24657283 q889 ∧ Checked 233308160 24683598 q890 ∧ Checked 233570304 24709838 q891 ∧ Checked 233832448 24736182 q892) := ⟨by decide +kernel⟩

theorem ok889 : Checked 233046016 24657283 q889 := certificate_g889.down.1

theorem ok890 : Checked 233308160 24683598 q890 := certificate_g889.down.2.1

theorem ok891 : Checked 233570304 24709838 q891 := certificate_g889.down.2.2.1

theorem ok892 : Checked 233832448 24736182 q892 := certificate_g889.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g893 : PLift (Checked 234094592 24762461 q893 ∧ Checked 234356736 24788739 q894 ∧ Checked 234618880 24814889 q895 ∧ Checked 234881024 24841112 q896) := ⟨by decide +kernel⟩

theorem ok893 : Checked 234094592 24762461 q893 := certificate_g893.down.1

theorem ok894 : Checked 234356736 24788739 q894 := certificate_g893.down.2.1

theorem ok895 : Checked 234618880 24814889 q895 := certificate_g893.down.2.2.1

theorem ok896 : Checked 234881024 24841112 q896 := certificate_g893.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g897 : PLift (Checked 235143168 24867430 q897 ∧ Checked 235405312 24893691 q898 ∧ Checked 235667456 24919973 q899 ∧ Checked 235929600 24946207 q900) := ⟨by decide +kernel⟩

theorem ok897 : Checked 235143168 24867430 q897 := certificate_g897.down.1

theorem ok898 : Checked 235405312 24893691 q898 := certificate_g897.down.2.1

theorem ok899 : Checked 235667456 24919973 q899 := certificate_g897.down.2.2.1

theorem ok900 : Checked 235929600 24946207 q900 := certificate_g897.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g901 : PLift (Checked 236191744 24972427 q901 ∧ Checked 236453888 24998607 q902 ∧ Checked 236716032 25024865 q903 ∧ Checked 236978176 25050975 q904) := ⟨by decide +kernel⟩

theorem ok901 : Checked 236191744 24972427 q901 := certificate_g901.down.1

theorem ok902 : Checked 236453888 24998607 q902 := certificate_g901.down.2.1

theorem ok903 : Checked 236716032 25024865 q903 := certificate_g901.down.2.2.1

theorem ok904 : Checked 236978176 25050975 q904 := certificate_g901.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g905 : PLift (Checked 237240320 25077195 q905 ∧ Checked 237502464 25103388 q906 ∧ Checked 237764608 25129480 q907 ∧ Checked 238026752 25155852 q908) := ⟨by decide +kernel⟩

theorem ok905 : Checked 237240320 25077195 q905 := certificate_g905.down.1

theorem ok906 : Checked 237502464 25103388 q906 := certificate_g905.down.2.1

theorem ok907 : Checked 237764608 25129480 q907 := certificate_g905.down.2.2.1

theorem ok908 : Checked 238026752 25155852 q908 := certificate_g905.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g909 : PLift (Checked 238288896 25182110 q909 ∧ Checked 238551040 25208377 q910 ∧ Checked 238813184 25234641 q911 ∧ Checked 239075328 25261034 q912) := ⟨by decide +kernel⟩

theorem ok909 : Checked 238288896 25182110 q909 := certificate_g909.down.1

theorem ok910 : Checked 238551040 25208377 q910 := certificate_g909.down.2.1

theorem ok911 : Checked 238813184 25234641 q911 := certificate_g909.down.2.2.1

theorem ok912 : Checked 239075328 25261034 q912 := certificate_g909.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g913 : PLift (Checked 239337472 25287207 q913 ∧ Checked 239599616 25313551 q914 ∧ Checked 239861760 25339888 q915 ∧ Checked 240123904 25366188 q916) := ⟨by decide +kernel⟩

theorem ok913 : Checked 239337472 25287207 q913 := certificate_g913.down.1

theorem ok914 : Checked 239599616 25313551 q914 := certificate_g913.down.2.1

theorem ok915 : Checked 239861760 25339888 q915 := certificate_g913.down.2.2.1

theorem ok916 : Checked 240123904 25366188 q916 := certificate_g913.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g917 : PLift (Checked 240386048 25392289 q917 ∧ Checked 240648192 25418569 q918 ∧ Checked 240910336 25444753 q919 ∧ Checked 241172480 25470942 q920) := ⟨by decide +kernel⟩

theorem ok917 : Checked 240386048 25392289 q917 := certificate_g917.down.1

theorem ok918 : Checked 240648192 25418569 q918 := certificate_g917.down.2.1

theorem ok919 : Checked 240910336 25444753 q919 := certificate_g917.down.2.2.1

theorem ok920 : Checked 241172480 25470942 q920 := certificate_g917.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g921 : PLift (Checked 241434624 25497122 q921 ∧ Checked 241696768 25523388 q922 ∧ Checked 241958912 25549554 q923 ∧ Checked 242221056 25575869 q924) := ⟨by decide +kernel⟩

theorem ok921 : Checked 241434624 25497122 q921 := certificate_g921.down.1

theorem ok922 : Checked 241696768 25523388 q922 := certificate_g921.down.2.1

theorem ok923 : Checked 241958912 25549554 q923 := certificate_g921.down.2.2.1

theorem ok924 : Checked 242221056 25575869 q924 := certificate_g921.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g925 : PLift (Checked 242483200 25602027 q925 ∧ Checked 242745344 25628262 q926 ∧ Checked 243007488 25654529 q927 ∧ Checked 243269632 25680729 q928) := ⟨by decide +kernel⟩

theorem ok925 : Checked 242483200 25602027 q925 := certificate_g925.down.1

theorem ok926 : Checked 242745344 25628262 q926 := certificate_g925.down.2.1

theorem ok927 : Checked 243007488 25654529 q927 := certificate_g925.down.2.2.1

theorem ok928 : Checked 243269632 25680729 q928 := certificate_g925.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g929 : PLift (Checked 243531776 25706832 q929 ∧ Checked 243793920 25733064 q930 ∧ Checked 244056064 25759273 q931 ∧ Checked 244318208 25785419 q932) := ⟨by decide +kernel⟩

theorem ok929 : Checked 243531776 25706832 q929 := certificate_g929.down.1

theorem ok930 : Checked 243793920 25733064 q930 := certificate_g929.down.2.1

theorem ok931 : Checked 244056064 25759273 q931 := certificate_g929.down.2.2.1

theorem ok932 : Checked 244318208 25785419 q932 := certificate_g929.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g933 : PLift (Checked 244580352 25811591 q933 ∧ Checked 244842496 25837816 q934 ∧ Checked 245104640 25864161 q935 ∧ Checked 245366784 25890298 q936) := ⟨by decide +kernel⟩

theorem ok933 : Checked 244580352 25811591 q933 := certificate_g933.down.1

theorem ok934 : Checked 244842496 25837816 q934 := certificate_g933.down.2.1

theorem ok935 : Checked 245104640 25864161 q935 := certificate_g933.down.2.2.1

theorem ok936 : Checked 245366784 25890298 q936 := certificate_g933.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g937 : PLift (Checked 245628928 25916526 q937 ∧ Checked 245891072 25942675 q938 ∧ Checked 246153216 25968937 q939 ∧ Checked 246415360 25995054 q940) := ⟨by decide +kernel⟩

theorem ok937 : Checked 245628928 25916526 q937 := certificate_g937.down.1

theorem ok938 : Checked 245891072 25942675 q938 := certificate_g937.down.2.1

theorem ok939 : Checked 246153216 25968937 q939 := certificate_g937.down.2.2.1

theorem ok940 : Checked 246415360 25995054 q940 := certificate_g937.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g941 : PLift (Checked 246677504 26021206 q941 ∧ Checked 246939648 26047447 q942 ∧ Checked 247201792 26073615 q943 ∧ Checked 247463936 26099798 q944) := ⟨by decide +kernel⟩

theorem ok941 : Checked 246677504 26021206 q941 := certificate_g941.down.1

theorem ok942 : Checked 246939648 26047447 q942 := certificate_g941.down.2.1

theorem ok943 : Checked 247201792 26073615 q943 := certificate_g941.down.2.2.1

theorem ok944 : Checked 247463936 26099798 q944 := certificate_g941.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g945 : PLift (Checked 247726080 26126116 q945 ∧ Checked 247988224 26152354 q946 ∧ Checked 248250368 26178507 q947 ∧ Checked 248512512 26204695 q948) := ⟨by decide +kernel⟩

theorem ok945 : Checked 247726080 26126116 q945 := certificate_g945.down.1

theorem ok946 : Checked 247988224 26152354 q946 := certificate_g945.down.2.1

theorem ok947 : Checked 248250368 26178507 q947 := certificate_g945.down.2.2.1

theorem ok948 : Checked 248512512 26204695 q948 := certificate_g945.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g949 : PLift (Checked 248774656 26230957 q949 ∧ Checked 249036800 26257037 q950 ∧ Checked 249298944 26283302 q951 ∧ Checked 249561088 26309352 q952) := ⟨by decide +kernel⟩

theorem ok949 : Checked 248774656 26230957 q949 := certificate_g949.down.1

theorem ok950 : Checked 249036800 26257037 q950 := certificate_g949.down.2.1

theorem ok951 : Checked 249298944 26283302 q951 := certificate_g949.down.2.2.1

theorem ok952 : Checked 249561088 26309352 q952 := certificate_g949.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g953 : PLift (Checked 249823232 26335581 q953 ∧ Checked 250085376 26361602 q954 ∧ Checked 250347520 26387880 q955 ∧ Checked 250609664 26413971 q956) := ⟨by decide +kernel⟩

theorem ok953 : Checked 249823232 26335581 q953 := certificate_g953.down.1

theorem ok954 : Checked 250085376 26361602 q954 := certificate_g953.down.2.1

theorem ok955 : Checked 250347520 26387880 q955 := certificate_g953.down.2.2.1

theorem ok956 : Checked 250609664 26413971 q956 := certificate_g953.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g957 : PLift (Checked 250871808 26439928 q957 ∧ Checked 251133952 26466117 q958 ∧ Checked 251396096 26492212 q959 ∧ Checked 251658240 26518322 q960) := ⟨by decide +kernel⟩

theorem ok957 : Checked 250871808 26439928 q957 := certificate_g957.down.1

theorem ok958 : Checked 251133952 26466117 q958 := certificate_g957.down.2.1

theorem ok959 : Checked 251396096 26492212 q959 := certificate_g957.down.2.2.1

theorem ok960 : Checked 251658240 26518322 q960 := certificate_g957.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g961 : PLift (Checked 251920384 26544602 q961 ∧ Checked 252182528 26570684 q962 ∧ Checked 252444672 26596786 q963 ∧ Checked 252706816 26622803 q964) := ⟨by decide +kernel⟩

theorem ok961 : Checked 251920384 26544602 q961 := certificate_g961.down.1

theorem ok962 : Checked 252182528 26570684 q962 := certificate_g961.down.2.1

theorem ok963 : Checked 252444672 26596786 q963 := certificate_g961.down.2.2.1

theorem ok964 : Checked 252706816 26622803 q964 := certificate_g961.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g965 : PLift (Checked 252968960 26648991 q965 ∧ Checked 253231104 26675194 q966 ∧ Checked 253493248 26701385 q967 ∧ Checked 253755392 26727414 q968) := ⟨by decide +kernel⟩

theorem ok965 : Checked 252968960 26648991 q965 := certificate_g965.down.1

theorem ok966 : Checked 253231104 26675194 q966 := certificate_g965.down.2.1

theorem ok967 : Checked 253493248 26701385 q967 := certificate_g965.down.2.2.1

theorem ok968 : Checked 253755392 26727414 q968 := certificate_g965.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g969 : PLift (Checked 254017536 26753589 q969 ∧ Checked 254279680 26779755 q970 ∧ Checked 254541824 26805908 q971 ∧ Checked 254803968 26832168 q972) := ⟨by decide +kernel⟩

theorem ok969 : Checked 254017536 26753589 q969 := certificate_g969.down.1

theorem ok970 : Checked 254279680 26779755 q970 := certificate_g969.down.2.1

theorem ok971 : Checked 254541824 26805908 q971 := certificate_g969.down.2.2.1

theorem ok972 : Checked 254803968 26832168 q972 := certificate_g969.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g973 : PLift (Checked 255066112 26858140 q973 ∧ Checked 255328256 26884254 q974 ∧ Checked 255590400 26910169 q975 ∧ Checked 255852544 26936285 q976) := ⟨by decide +kernel⟩

theorem ok973 : Checked 255066112 26858140 q973 := certificate_g973.down.1

theorem ok974 : Checked 255328256 26884254 q974 := certificate_g973.down.2.1

theorem ok975 : Checked 255590400 26910169 q975 := certificate_g973.down.2.2.1

theorem ok976 : Checked 255852544 26936285 q976 := certificate_g973.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g977 : PLift (Checked 256114688 26962521 q977 ∧ Checked 256376832 26988715 q978 ∧ Checked 256638976 27014811 q979 ∧ Checked 256901120 27040931 q980) := ⟨by decide +kernel⟩

theorem ok977 : Checked 256114688 26962521 q977 := certificate_g977.down.1

theorem ok978 : Checked 256376832 26988715 q978 := certificate_g977.down.2.1

theorem ok979 : Checked 256638976 27014811 q979 := certificate_g977.down.2.2.1

theorem ok980 : Checked 256901120 27040931 q980 := certificate_g977.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g981 : PLift (Checked 257163264 27066944 q981 ∧ Checked 257425408 27093048 q982 ∧ Checked 257687552 27119153 q983 ∧ Checked 257949696 27145251 q984) := ⟨by decide +kernel⟩

theorem ok981 : Checked 257163264 27066944 q981 := certificate_g981.down.1

theorem ok982 : Checked 257425408 27093048 q982 := certificate_g981.down.2.1

theorem ok983 : Checked 257687552 27119153 q983 := certificate_g981.down.2.2.1

theorem ok984 : Checked 257949696 27145251 q984 := certificate_g981.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g985 : PLift (Checked 258211840 27171499 q985 ∧ Checked 258473984 27197726 q986 ∧ Checked 258736128 27223884 q987 ∧ Checked 258998272 27250104 q988) := ⟨by decide +kernel⟩

theorem ok985 : Checked 258211840 27171499 q985 := certificate_g985.down.1

theorem ok986 : Checked 258473984 27197726 q986 := certificate_g985.down.2.1

theorem ok987 : Checked 258736128 27223884 q987 := certificate_g985.down.2.2.1

theorem ok988 : Checked 258998272 27250104 q988 := certificate_g985.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g989 : PLift (Checked 259260416 27276202 q989 ∧ Checked 259522560 27302348 q990 ∧ Checked 259784704 27328490 q991 ∧ Checked 260046848 27354660 q992) := ⟨by decide +kernel⟩

theorem ok989 : Checked 259260416 27276202 q989 := certificate_g989.down.1

theorem ok990 : Checked 259522560 27302348 q990 := certificate_g989.down.2.1

theorem ok991 : Checked 259784704 27328490 q991 := certificate_g989.down.2.2.1

theorem ok992 : Checked 260046848 27354660 q992 := certificate_g989.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g993 : PLift (Checked 260308992 27380684 q993 ∧ Checked 260571136 27406721 q994 ∧ Checked 260833280 27432811 q995 ∧ Checked 261095424 27458939 q996) := ⟨by decide +kernel⟩

theorem ok993 : Checked 260308992 27380684 q993 := certificate_g993.down.1

theorem ok994 : Checked 260571136 27406721 q994 := certificate_g993.down.2.1

theorem ok995 : Checked 260833280 27432811 q995 := certificate_g993.down.2.2.1

theorem ok996 : Checked 261095424 27458939 q996 := certificate_g993.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g997 : PLift (Checked 261357568 27485079 q997 ∧ Checked 261619712 27511288 q998 ∧ Checked 261881856 27537335 q999 ∧ Checked 262144000 27563447 q1000) := ⟨by decide +kernel⟩

theorem ok997 : Checked 261357568 27485079 q997 := certificate_g997.down.1

theorem ok998 : Checked 261619712 27511288 q998 := certificate_g997.down.2.1

theorem ok999 : Checked 261881856 27537335 q999 := certificate_g997.down.2.2.1

theorem ok1000 : Checked 262144000 27563447 q1000 := certificate_g997.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1001 : PLift (Checked 262406144 27589571 q1001 ∧ Checked 262668288 27615716 q1002 ∧ Checked 262930432 27641682 q1003 ∧ Checked 263192576 27667820 q1004) := ⟨by decide +kernel⟩

theorem ok1001 : Checked 262406144 27589571 q1001 := certificate_g1001.down.1

theorem ok1002 : Checked 262668288 27615716 q1002 := certificate_g1001.down.2.1

theorem ok1003 : Checked 262930432 27641682 q1003 := certificate_g1001.down.2.2.1

theorem ok1004 : Checked 263192576 27667820 q1004 := certificate_g1001.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1005 : PLift (Checked 263454720 27694046 q1005 ∧ Checked 263716864 27720146 q1006 ∧ Checked 263979008 27746287 q1007 ∧ Checked 264241152 27772459 q1008) := ⟨by decide +kernel⟩

theorem ok1005 : Checked 263454720 27694046 q1005 := certificate_g1005.down.1

theorem ok1006 : Checked 263716864 27720146 q1006 := certificate_g1005.down.2.1

theorem ok1007 : Checked 263979008 27746287 q1007 := certificate_g1005.down.2.2.1

theorem ok1008 : Checked 264241152 27772459 q1008 := certificate_g1005.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1009 : PLift (Checked 264503296 27798567 q1009 ∧ Checked 264765440 27824598 q1010 ∧ Checked 265027584 27850861 q1011 ∧ Checked 265289728 27876901 q1012) := ⟨by decide +kernel⟩

theorem ok1009 : Checked 264503296 27798567 q1009 := certificate_g1009.down.1

theorem ok1010 : Checked 264765440 27824598 q1010 := certificate_g1009.down.2.1

theorem ok1011 : Checked 265027584 27850861 q1011 := certificate_g1009.down.2.2.1

theorem ok1012 : Checked 265289728 27876901 q1012 := certificate_g1009.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1013 : PLift (Checked 265551872 27902869 q1013 ∧ Checked 265814016 27928973 q1014 ∧ Checked 266076160 27955103 q1015 ∧ Checked 266338304 27981150 q1016) := ⟨by decide +kernel⟩

theorem ok1013 : Checked 265551872 27902869 q1013 := certificate_g1013.down.1

theorem ok1014 : Checked 265814016 27928973 q1014 := certificate_g1013.down.2.1

theorem ok1015 : Checked 266076160 27955103 q1015 := certificate_g1013.down.2.2.1

theorem ok1016 : Checked 266338304 27981150 q1016 := certificate_g1013.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1017 : PLift (Checked 266600448 28007280 q1017 ∧ Checked 266862592 28033300 q1018 ∧ Checked 267124736 28059398 q1019 ∧ Checked 267386880 28085502 q1020) := ⟨by decide +kernel⟩

theorem ok1017 : Checked 266600448 28007280 q1017 := certificate_g1017.down.1

theorem ok1018 : Checked 266862592 28033300 q1018 := certificate_g1017.down.2.1

theorem ok1019 : Checked 267124736 28059398 q1019 := certificate_g1017.down.2.2.1

theorem ok1020 : Checked 267386880 28085502 q1020 := certificate_g1017.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1021 : PLift (Checked 267649024 28111741 q1021 ∧ Checked 267911168 28137771 q1022 ∧ Checked 268173312 28163971 q1023 ∧ Checked 268435456 28190051 q1024) := ⟨by decide +kernel⟩

theorem ok1021 : Checked 267649024 28111741 q1021 := certificate_g1021.down.1

theorem ok1022 : Checked 267911168 28137771 q1022 := certificate_g1021.down.2.1

theorem ok1023 : Checked 268173312 28163971 q1023 := certificate_g1021.down.2.2.1

theorem ok1024 : Checked 268435456 28190051 q1024 := certificate_g1021.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1025 : PLift (Checked 268697600 28216123 q1025 ∧ Checked 268959744 28242262 q1026 ∧ Checked 269221888 28268230 q1027 ∧ Checked 269484032 28294287 q1028) := ⟨by decide +kernel⟩

theorem ok1025 : Checked 268697600 28216123 q1025 := certificate_g1025.down.1

theorem ok1026 : Checked 268959744 28242262 q1026 := certificate_g1025.down.2.1

theorem ok1027 : Checked 269221888 28268230 q1027 := certificate_g1025.down.2.2.1

theorem ok1028 : Checked 269484032 28294287 q1028 := certificate_g1025.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1029 : PLift (Checked 269746176 28320488 q1029 ∧ Checked 270008320 28346480 q1030 ∧ Checked 270270464 28372560 q1031 ∧ Checked 270532608 28398697 q1032) := ⟨by decide +kernel⟩

theorem ok1029 : Checked 269746176 28320488 q1029 := certificate_g1029.down.1

theorem ok1030 : Checked 270008320 28346480 q1030 := certificate_g1029.down.2.1

theorem ok1031 : Checked 270270464 28372560 q1031 := certificate_g1029.down.2.2.1

theorem ok1032 : Checked 270532608 28398697 q1032 := certificate_g1029.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1033 : PLift (Checked 270794752 28424702 q1033 ∧ Checked 271056896 28450697 q1034 ∧ Checked 271319040 28476711 q1035 ∧ Checked 271581184 28502773 q1036) := ⟨by decide +kernel⟩

theorem ok1033 : Checked 270794752 28424702 q1033 := certificate_g1033.down.1

theorem ok1034 : Checked 271056896 28450697 q1034 := certificate_g1033.down.2.1

theorem ok1035 : Checked 271319040 28476711 q1035 := certificate_g1033.down.2.2.1

theorem ok1036 : Checked 271581184 28502773 q1036 := certificate_g1033.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1037 : PLift (Checked 271843328 28528756 q1037 ∧ Checked 272105472 28554812 q1038 ∧ Checked 272367616 28580766 q1039 ∧ Checked 272629760 28606880 q1040) := ⟨by decide +kernel⟩

theorem ok1037 : Checked 271843328 28528756 q1037 := certificate_g1037.down.1

theorem ok1038 : Checked 272105472 28554812 q1038 := certificate_g1037.down.2.1

theorem ok1039 : Checked 272367616 28580766 q1039 := certificate_g1037.down.2.2.1

theorem ok1040 : Checked 272629760 28606880 q1040 := certificate_g1037.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1041 : PLift (Checked 272891904 28632992 q1041 ∧ Checked 273154048 28658998 q1042 ∧ Checked 273416192 28684945 q1043 ∧ Checked 273678336 28711194 q1044) := ⟨by decide +kernel⟩

theorem ok1041 : Checked 272891904 28632992 q1041 := certificate_g1041.down.1

theorem ok1042 : Checked 273154048 28658998 q1042 := certificate_g1041.down.2.1

theorem ok1043 : Checked 273416192 28684945 q1043 := certificate_g1041.down.2.2.1

theorem ok1044 : Checked 273678336 28711194 q1044 := certificate_g1041.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1045 : PLift (Checked 273940480 28737254 q1045 ∧ Checked 274202624 28763340 q1046 ∧ Checked 274464768 28789393 q1047 ∧ Checked 274726912 28815456 q1048) := ⟨by decide +kernel⟩

theorem ok1045 : Checked 273940480 28737254 q1045 := certificate_g1045.down.1

theorem ok1046 : Checked 274202624 28763340 q1046 := certificate_g1045.down.2.1

theorem ok1047 : Checked 274464768 28789393 q1047 := certificate_g1045.down.2.2.1

theorem ok1048 : Checked 274726912 28815456 q1048 := certificate_g1045.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1049 : PLift (Checked 274989056 28841572 q1049 ∧ Checked 275251200 28867720 q1050 ∧ Checked 275513344 28893859 q1051 ∧ Checked 275775488 28919875 q1052) := ⟨by decide +kernel⟩

theorem ok1049 : Checked 274989056 28841572 q1049 := certificate_g1049.down.1

theorem ok1050 : Checked 275251200 28867720 q1050 := certificate_g1049.down.2.1

theorem ok1051 : Checked 275513344 28893859 q1051 := certificate_g1049.down.2.2.1

theorem ok1052 : Checked 275775488 28919875 q1052 := certificate_g1049.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1053 : PLift (Checked 276037632 28945992 q1053 ∧ Checked 276299776 28972080 q1054 ∧ Checked 276561920 28998242 q1055 ∧ Checked 276824064 29024290 q1056) := ⟨by decide +kernel⟩

theorem ok1053 : Checked 276037632 28945992 q1053 := certificate_g1053.down.1

theorem ok1054 : Checked 276299776 28972080 q1054 := certificate_g1053.down.2.1

theorem ok1055 : Checked 276561920 28998242 q1055 := certificate_g1053.down.2.2.1

theorem ok1056 : Checked 276824064 29024290 q1056 := certificate_g1053.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1057 : PLift (Checked 277086208 29050328 q1057 ∧ Checked 277348352 29076196 q1058 ∧ Checked 277610496 29102364 q1059 ∧ Checked 277872640 29128314 q1060) := ⟨by decide +kernel⟩

theorem ok1057 : Checked 277086208 29050328 q1057 := certificate_g1057.down.1

theorem ok1058 : Checked 277348352 29076196 q1058 := certificate_g1057.down.2.1

theorem ok1059 : Checked 277610496 29102364 q1059 := certificate_g1057.down.2.2.1

theorem ok1060 : Checked 277872640 29128314 q1060 := certificate_g1057.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1061 : PLift (Checked 278134784 29154328 q1061 ∧ Checked 278396928 29180367 q1062 ∧ Checked 278659072 29206428 q1063 ∧ Checked 278921216 29232368 q1064) := ⟨by decide +kernel⟩

theorem ok1061 : Checked 278134784 29154328 q1061 := certificate_g1061.down.1

theorem ok1062 : Checked 278396928 29180367 q1062 := certificate_g1061.down.2.1

theorem ok1063 : Checked 278659072 29206428 q1063 := certificate_g1061.down.2.2.1

theorem ok1064 : Checked 278921216 29232368 q1064 := certificate_g1061.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1065 : PLift (Checked 279183360 29258483 q1065 ∧ Checked 279445504 29284526 q1066 ∧ Checked 279707648 29310462 q1067 ∧ Checked 279969792 29336480 q1068) := ⟨by decide +kernel⟩

theorem ok1065 : Checked 279183360 29258483 q1065 := certificate_g1065.down.1

theorem ok1066 : Checked 279445504 29284526 q1066 := certificate_g1065.down.2.1

theorem ok1067 : Checked 279707648 29310462 q1067 := certificate_g1065.down.2.2.1

theorem ok1068 : Checked 279969792 29336480 q1068 := certificate_g1065.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1069 : PLift (Checked 280231936 29362519 q1069 ∧ Checked 280494080 29388517 q1070 ∧ Checked 280756224 29414419 q1071 ∧ Checked 281018368 29440594 q1072) := ⟨by decide +kernel⟩

theorem ok1069 : Checked 280231936 29362519 q1069 := certificate_g1069.down.1

theorem ok1070 : Checked 280494080 29388517 q1070 := certificate_g1069.down.2.1

theorem ok1071 : Checked 280756224 29414419 q1071 := certificate_g1069.down.2.2.1

theorem ok1072 : Checked 281018368 29440594 q1072 := certificate_g1069.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1073 : PLift (Checked 281280512 29466708 q1073 ∧ Checked 281542656 29492684 q1074 ∧ Checked 281804800 29518640 q1075 ∧ Checked 282066944 29544723 q1076) := ⟨by decide +kernel⟩

theorem ok1073 : Checked 281280512 29466708 q1073 := certificate_g1073.down.1

theorem ok1074 : Checked 281542656 29492684 q1074 := certificate_g1073.down.2.1

theorem ok1075 : Checked 281804800 29518640 q1075 := certificate_g1073.down.2.2.1

theorem ok1076 : Checked 282066944 29544723 q1076 := certificate_g1073.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1077 : PLift (Checked 282329088 29570636 q1077 ∧ Checked 282591232 29596712 q1078 ∧ Checked 282853376 29622647 q1079 ∧ Checked 283115520 29648694 q1080) := ⟨by decide +kernel⟩

theorem ok1077 : Checked 282329088 29570636 q1077 := certificate_g1077.down.1

theorem ok1078 : Checked 282591232 29596712 q1078 := certificate_g1077.down.2.1

theorem ok1079 : Checked 282853376 29622647 q1079 := certificate_g1077.down.2.2.1

theorem ok1080 : Checked 283115520 29648694 q1080 := certificate_g1077.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1081 : PLift (Checked 283377664 29674733 q1081 ∧ Checked 283639808 29700675 q1082 ∧ Checked 283901952 29726736 q1083 ∧ Checked 284164096 29752806 q1084) := ⟨by decide +kernel⟩

theorem ok1081 : Checked 283377664 29674733 q1081 := certificate_g1081.down.1

theorem ok1082 : Checked 283639808 29700675 q1082 := certificate_g1081.down.2.1

theorem ok1083 : Checked 283901952 29726736 q1083 := certificate_g1081.down.2.2.1

theorem ok1084 : Checked 284164096 29752806 q1084 := certificate_g1081.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1085 : PLift (Checked 284426240 29778723 q1085 ∧ Checked 284688384 29804764 q1086 ∧ Checked 284950528 29830682 q1087 ∧ Checked 285212672 29856702 q1088) := ⟨by decide +kernel⟩

theorem ok1085 : Checked 284426240 29778723 q1085 := certificate_g1085.down.1

theorem ok1086 : Checked 284688384 29804764 q1086 := certificate_g1085.down.2.1

theorem ok1087 : Checked 284950528 29830682 q1087 := certificate_g1085.down.2.2.1

theorem ok1088 : Checked 285212672 29856702 q1088 := certificate_g1085.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1089 : PLift (Checked 285474816 29882651 q1089 ∧ Checked 285736960 29908605 q1090 ∧ Checked 285999104 29934614 q1091 ∧ Checked 286261248 29960709 q1092) := ⟨by decide +kernel⟩

theorem ok1089 : Checked 285474816 29882651 q1089 := certificate_g1089.down.1

theorem ok1090 : Checked 285736960 29908605 q1090 := certificate_g1089.down.2.1

theorem ok1091 : Checked 285999104 29934614 q1091 := certificate_g1089.down.2.2.1

theorem ok1092 : Checked 286261248 29960709 q1092 := certificate_g1089.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1093 : PLift (Checked 286523392 29986734 q1093 ∧ Checked 286785536 30012798 q1094 ∧ Checked 287047680 30038743 q1095 ∧ Checked 287309824 30064613 q1096) := ⟨by decide +kernel⟩

theorem ok1093 : Checked 286523392 29986734 q1093 := certificate_g1093.down.1

theorem ok1094 : Checked 286785536 30012798 q1094 := certificate_g1093.down.2.1

theorem ok1095 : Checked 287047680 30038743 q1095 := certificate_g1093.down.2.2.1

theorem ok1096 : Checked 287309824 30064613 q1096 := certificate_g1093.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1097 : PLift (Checked 287571968 30090709 q1097 ∧ Checked 287834112 30116681 q1098 ∧ Checked 288096256 30142601 q1099 ∧ Checked 288358400 30168701 q1100) := ⟨by decide +kernel⟩

theorem ok1097 : Checked 287571968 30090709 q1097 := certificate_g1097.down.1

theorem ok1098 : Checked 287834112 30116681 q1098 := certificate_g1097.down.2.1

theorem ok1099 : Checked 288096256 30142601 q1099 := certificate_g1097.down.2.2.1

theorem ok1100 : Checked 288358400 30168701 q1100 := certificate_g1097.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1101 : PLift (Checked 288620544 30194727 q1101 ∧ Checked 288882688 30220718 q1102 ∧ Checked 289144832 30246635 q1103 ∧ Checked 289406976 30272568 q1104) := ⟨by decide +kernel⟩

theorem ok1101 : Checked 288620544 30194727 q1101 := certificate_g1101.down.1

theorem ok1102 : Checked 288882688 30220718 q1102 := certificate_g1101.down.2.1

theorem ok1103 : Checked 289144832 30246635 q1103 := certificate_g1101.down.2.2.1

theorem ok1104 : Checked 289406976 30272568 q1104 := certificate_g1101.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1105 : PLift (Checked 289669120 30298665 q1105 ∧ Checked 289931264 30324645 q1106 ∧ Checked 290193408 30350612 q1107 ∧ Checked 290455552 30376631 q1108) := ⟨by decide +kernel⟩

theorem ok1105 : Checked 289669120 30298665 q1105 := certificate_g1105.down.1

theorem ok1106 : Checked 289931264 30324645 q1106 := certificate_g1105.down.2.1

theorem ok1107 : Checked 290193408 30350612 q1107 := certificate_g1105.down.2.2.1

theorem ok1108 : Checked 290455552 30376631 q1108 := certificate_g1105.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1109 : PLift (Checked 290717696 30402498 q1109 ∧ Checked 290979840 30428508 q1110 ∧ Checked 291241984 30454533 q1111 ∧ Checked 291504128 30480639 q1112) := ⟨by decide +kernel⟩

theorem ok1109 : Checked 290717696 30402498 q1109 := certificate_g1109.down.1

theorem ok1110 : Checked 290979840 30428508 q1110 := certificate_g1109.down.2.1

theorem ok1111 : Checked 291241984 30454533 q1111 := certificate_g1109.down.2.2.1

theorem ok1112 : Checked 291504128 30480639 q1112 := certificate_g1109.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1113 : PLift (Checked 291766272 30506711 q1113 ∧ Checked 292028416 30532631 q1114 ∧ Checked 292290560 30558459 q1115 ∧ Checked 292552704 30584422 q1116) := ⟨by decide +kernel⟩

theorem ok1113 : Checked 291766272 30506711 q1113 := certificate_g1113.down.1

theorem ok1114 : Checked 292028416 30532631 q1114 := certificate_g1113.down.2.1

theorem ok1115 : Checked 292290560 30558459 q1115 := certificate_g1113.down.2.2.1

theorem ok1116 : Checked 292552704 30584422 q1116 := certificate_g1113.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1117 : PLift (Checked 292814848 30610435 q1117 ∧ Checked 293076992 30636199 q1118 ∧ Checked 293339136 30662321 q1119 ∧ Checked 293601280 30688210 q1120) := ⟨by decide +kernel⟩

theorem ok1117 : Checked 292814848 30610435 q1117 := certificate_g1117.down.1

theorem ok1118 : Checked 293076992 30636199 q1118 := certificate_g1117.down.2.1

theorem ok1119 : Checked 293339136 30662321 q1119 := certificate_g1117.down.2.2.1

theorem ok1120 : Checked 293601280 30688210 q1120 := certificate_g1117.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1121 : PLift (Checked 293863424 30714176 q1121 ∧ Checked 294125568 30739969 q1122 ∧ Checked 294387712 30765890 q1123 ∧ Checked 294649856 30792023 q1124) := ⟨by decide +kernel⟩

theorem ok1121 : Checked 293863424 30714176 q1121 := certificate_g1121.down.1

theorem ok1122 : Checked 294125568 30739969 q1122 := certificate_g1121.down.2.1

theorem ok1123 : Checked 294387712 30765890 q1123 := certificate_g1121.down.2.2.1

theorem ok1124 : Checked 294649856 30792023 q1124 := certificate_g1121.down.2.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_g1125 : PLift (Checked 294912000 30818062 q1125) := ⟨by decide +kernel⟩

theorem ok1125 : Checked 294912000 30818062 q1125 := certificate_g1125.down

theorem boundary1 : Fc 24300 262144 = 40691 := boundary boundary0 ok0

theorem boundary2 : Fc 24300 524288 = 79326 := boundaryP primeListT0 boundary1 ok1

theorem boundary3 : Fc 24300 786432 = 116569 := boundaryP primeListT0 boundary2 ok2

theorem boundary4 : Fc 24300 1048576 = 152912 := boundaryP primeListT0 boundary3 ok3

theorem boundary5 : Fc 24300 1310720 = 188609 := boundaryP primeListT0 boundary4 ok4

theorem boundary6 : Fc 24300 1572864 = 223850 := boundaryP primeListT0 boundary5 ok5

theorem boundary7 : Fc 24300 1835008 = 258679 := boundaryP primeListT0 boundary6 ok6

theorem boundary8 : Fc 24300 2097152 = 293248 := boundaryP primeListT0 boundary7 ok7

theorem boundary9 : Fc 24300 2359296 = 327478 := boundaryP primeListT0 boundary8 ok8

theorem boundary10 : Fc 24300 2621440 = 361496 := boundaryP primeListT0 boundary9 ok9

theorem boundary11 : Fc 24300 2883584 = 395207 := boundaryP primeListT0 boundary10 ok10

theorem boundary12 : Fc 24300 3145728 = 428803 := boundaryP primeListT0 boundary11 ok11

theorem boundary13 : Fc 24300 3407872 = 462182 := boundaryP primeListT0 boundary12 ok12

theorem boundary14 : Fc 24300 3670016 = 495478 := boundaryP primeListT0 boundary13 ok13

theorem boundary15 : Fc 24300 3932160 = 528553 := boundaryP primeListT0 boundary14 ok14

theorem boundary16 : Fc 24300 4194304 = 561464 := boundaryP primeListT0 boundary15 ok15

theorem boundary17 : Fc 24300 4456448 = 594317 := boundaryP primeListT0 boundary16 ok16

theorem boundary18 : Fc 24300 4718592 = 626987 := boundaryP primeListT1 boundary17 ok17

theorem boundary19 : Fc 24300 4980736 = 659527 := boundaryP primeListT1 boundary18 ok18

theorem boundary20 : Fc 24300 5242880 = 692017 := boundaryP primeListT1 boundary19 ok19

theorem boundary21 : Fc 24300 5505024 = 724429 := boundaryP primeListT1 boundary20 ok20

theorem boundary22 : Fc 24300 5767168 = 756702 := boundaryP primeListT1 boundary21 ok21

theorem boundary23 : Fc 24300 6029312 = 788953 := boundaryP primeListT1 boundary22 ok22

theorem boundary24 : Fc 24300 6291456 = 821050 := boundaryP primeListT1 boundary23 ok23

theorem boundary25 : Fc 24300 6553600 = 853033 := boundaryP primeListT1 boundary24 ok24

theorem boundary26 : Fc 24300 6815744 = 884943 := boundaryP primeListT1 boundary25 ok25

theorem boundary27 : Fc 24300 7077888 = 916853 := boundaryP primeListT1 boundary26 ok26

theorem boundary28 : Fc 24300 7340032 = 948652 := boundaryP primeListT1 boundary27 ok27

theorem boundary29 : Fc 24300 7602176 = 980330 := boundaryP primeListT1 boundary28 ok28

theorem boundary30 : Fc 24300 7864320 = 1012034 := boundaryP primeListT1 boundary29 ok29

theorem boundary31 : Fc 24300 8126464 = 1043625 := boundaryP primeListT1 boundary30 ok30

theorem boundary32 : Fc 24300 8388608 = 1075172 := boundaryP primeListT1 boundary31 ok31

theorem boundary33 : Fc 24300 8650752 = 1106677 := boundaryP primeListT1 boundary32 ok32

theorem boundary34 : Fc 24300 8912896 = 1138180 := boundaryP primeListT1 boundary33 ok33

theorem boundary35 : Fc 24300 9175040 = 1169568 := boundaryP primeListT1 boundary34 ok34

theorem boundary36 : Fc 24300 9437184 = 1200870 := boundaryP primeListT1 boundary35 ok35

theorem boundary37 : Fc 24300 9699328 = 1232099 := boundaryP primeListT1 boundary36 ok36

theorem boundary38 : Fc 24300 9961472 = 1263312 := boundaryP primeListT1 boundary37 ok37

theorem boundary39 : Fc 24300 10223616 = 1294407 := boundaryP primeListT1 boundary38 ok38

theorem boundary40 : Fc 24300 10485760 = 1325531 := boundaryP primeListT1 boundary39 ok39

theorem boundary41 : Fc 24300 10747904 = 1356683 := boundaryP primeListT1 boundary40 ok40

theorem boundary42 : Fc 24300 11010048 = 1387740 := boundaryP primeListT1 boundary41 ok41

theorem boundary43 : Fc 24300 11272192 = 1418585 := boundaryP primeListT1 boundary42 ok42

theorem boundary44 : Fc 24300 11534336 = 1449614 := boundaryP primeListT1 boundary43 ok43

theorem boundary45 : Fc 24300 11796480 = 1480474 := boundaryP primeListT1 boundary44 ok44

theorem boundary46 : Fc 24300 12058624 = 1511323 := boundaryP primeListT1 boundary45 ok45

theorem boundary47 : Fc 24300 12320768 = 1542179 := boundaryP primeListT1 boundary46 ok46

theorem boundary48 : Fc 24300 12582912 = 1572962 := boundaryP primeListT1 boundary47 ok47

theorem boundary49 : Fc 24300 12845056 = 1603611 := boundaryP primeListT1 boundary48 ok48

theorem boundary50 : Fc 24300 13107200 = 1634355 := boundaryP primeListT1 boundary49 ok49

theorem boundary51 : Fc 24300 13369344 = 1665077 := boundaryP primeListT1 boundary50 ok50

theorem boundary52 : Fc 24300 13631488 = 1695717 := boundaryP primeListT1 boundary51 ok51

theorem boundary53 : Fc 24300 13893632 = 1726341 := boundaryP primeListT1 boundary52 ok52

theorem boundary54 : Fc 24300 14155776 = 1756952 := boundaryP primeListT1 boundary53 ok53

theorem boundary55 : Fc 24300 14417920 = 1787409 := boundaryP primeListT1 boundary54 ok54

theorem boundary56 : Fc 24300 14680064 = 1817946 := boundaryP primeListT1 boundary55 ok55

theorem boundary57 : Fc 24300 14942208 = 1848381 := boundaryP primeListT1 boundary56 ok56

theorem boundary58 : Fc 24300 15204352 = 1879021 := boundaryP primeListT1 boundary57 ok57

theorem boundary59 : Fc 24300 15466496 = 1909455 := boundaryP primeListT1 boundary58 ok58

theorem boundary60 : Fc 24300 15728640 = 1939685 := boundaryP primeListT1 boundary59 ok59

theorem boundary61 : Fc 24300 15990784 = 1970042 := boundaryP primeListT1 boundary60 ok60

theorem boundary62 : Fc 24300 16252928 = 2000392 := boundaryP primeListT1 boundary61 ok61

theorem boundary63 : Fc 24300 16515072 = 2030700 := boundaryP primeListT1 boundary62 ok62

theorem boundary64 : Fc 24300 16777216 = 2060990 := boundaryP primeListT1 boundary63 ok63

theorem boundary65 : Fc 24300 17039360 = 2091163 := boundaryP primeListT1 boundary64 ok64

theorem boundary66 : Fc 24300 17301504 = 2121273 := boundaryP primeListT1 boundary65 ok65

theorem boundary67 : Fc 24300 17563648 = 2151353 := boundaryP primeListT1 boundary66 ok66

theorem boundary68 : Fc 24300 17825792 = 2181556 := boundaryP primeListT1 boundary67 ok67

theorem boundary69 : Fc 24300 18087936 = 2211656 := boundaryP primeListT2 boundary68 ok68

theorem boundary70 : Fc 24300 18350080 = 2241782 := boundaryP primeListT2 boundary69 ok69

theorem boundary71 : Fc 24300 18612224 = 2271884 := boundaryP primeListT2 boundary70 ok70

theorem boundary72 : Fc 24300 18874368 = 2301956 := boundaryP primeListT2 boundary71 ok71

theorem boundary73 : Fc 24300 19136512 = 2332019 := boundaryP primeListT2 boundary72 ok72

theorem boundary74 : Fc 24300 19398656 = 2362090 := boundaryP primeListT2 boundary73 ok73

theorem boundary75 : Fc 24300 19660800 = 2392191 := boundaryP primeListT2 boundary74 ok74

theorem boundary76 : Fc 24300 19922944 = 2422208 := boundaryP primeListT2 boundary75 ok75

theorem boundary77 : Fc 24300 20185088 = 2452159 := boundaryP primeListT2 boundary76 ok76

theorem boundary78 : Fc 24300 20447232 = 2482076 := boundaryP primeListT2 boundary77 ok77

theorem boundary79 : Fc 24300 20709376 = 2511895 := boundaryP primeListT2 boundary78 ok78

theorem boundary80 : Fc 24300 20971520 = 2541702 := boundaryP primeListT2 boundary79 ok79

theorem boundary81 : Fc 24300 21233664 = 2571598 := boundaryP primeListT2 boundary80 ok80

theorem boundary82 : Fc 24300 21495808 = 2601354 := boundaryP primeListT2 boundary81 ok81

theorem boundary83 : Fc 24300 21757952 = 2631206 := boundaryP primeListT2 boundary82 ok82

theorem boundary84 : Fc 24300 22020096 = 2660956 := boundaryP primeListT2 boundary83 ok83

theorem boundary85 : Fc 24300 22282240 = 2690694 := boundaryP primeListT2 boundary84 ok84

theorem boundary86 : Fc 24300 22544384 = 2720563 := boundaryP primeListT2 boundary85 ok85

theorem boundary87 : Fc 24300 22806528 = 2750425 := boundaryP primeListT2 boundary86 ok86

theorem boundary88 : Fc 24300 23068672 = 2780106 := boundaryP primeListT2 boundary87 ok87

theorem boundary89 : Fc 24300 23330816 = 2809810 := boundaryP primeListT2 boundary88 ok88

theorem boundary90 : Fc 24300 23592960 = 2839492 := boundaryP primeListT2 boundary89 ok89

theorem boundary91 : Fc 24300 23855104 = 2869071 := boundaryP primeListT2 boundary90 ok90

theorem boundary92 : Fc 24300 24117248 = 2898608 := boundaryP primeListT2 boundary91 ok91

theorem boundary93 : Fc 24300 24379392 = 2928184 := boundaryP primeListT2 boundary92 ok92

theorem boundary94 : Fc 24300 24641536 = 2957839 := boundaryP primeListT2 boundary93 ok93

theorem boundary95 : Fc 24300 24903680 = 2987536 := boundaryP primeListT2 boundary94 ok94

theorem boundary96 : Fc 24300 25165824 = 3017116 := boundaryP primeListT2 boundary95 ok95

theorem boundary97 : Fc 24300 25427968 = 3046726 := boundaryP primeListT2 boundary96 ok96

theorem boundary98 : Fc 24300 25690112 = 3076203 := boundaryP primeListT2 boundary97 ok97

theorem boundary99 : Fc 24300 25952256 = 3105771 := boundaryP primeListT2 boundary98 ok98

theorem boundary100 : Fc 24300 26214400 = 3135213 := boundaryP primeListT2 boundary99 ok99

theorem boundary101 : Fc 24300 26476544 = 3164712 := boundaryP primeListT2 boundary100 ok100

theorem boundary102 : Fc 24300 26738688 = 3194178 := boundaryP primeListT2 boundary101 ok101

theorem boundary103 : Fc 24300 27000832 = 3223590 := boundaryP primeListT2 boundary102 ok102

theorem boundary104 : Fc 24300 27262976 = 3252903 := boundaryP primeListT2 boundary103 ok103

theorem boundary105 : Fc 24300 27525120 = 3282332 := boundaryP primeListT2 boundary104 ok104

theorem boundary106 : Fc 24300 27787264 = 3311708 := boundaryP primeListT2 boundary105 ok105

theorem boundary107 : Fc 24300 28049408 = 3341186 := boundaryP primeListT2 boundary106 ok106

theorem boundary108 : Fc 24300 28311552 = 3370544 := boundaryP primeListT2 boundary107 ok107

theorem boundary109 : Fc 24300 28573696 = 3400005 := boundaryP primeListT2 boundary108 ok108

theorem boundary110 : Fc 24300 28835840 = 3429380 := boundaryP primeListT2 boundary109 ok109

theorem boundary111 : Fc 24300 29097984 = 3458604 := boundaryP primeListT2 boundary110 ok110

theorem boundary112 : Fc 24300 29360128 = 3487955 := boundaryP primeListT2 boundary111 ok111

theorem boundary113 : Fc 24300 29622272 = 3517217 := boundaryP primeListT2 boundary112 ok112

theorem boundary114 : Fc 24300 29884416 = 3546488 := boundaryP primeListT2 boundary113 ok113

theorem boundary115 : Fc 24300 30146560 = 3575737 := boundaryP primeListT2 boundary114 ok114

theorem boundary116 : Fc 24300 30408704 = 3605092 := boundaryP primeListT2 boundary115 ok115

theorem boundary117 : Fc 24300 30670848 = 3634241 := boundaryP primeListT2 boundary116 ok116

theorem boundary118 : Fc 24300 30932992 = 3663434 := boundaryP primeListT2 boundary117 ok117

theorem boundary119 : Fc 24300 31195136 = 3692697 := boundaryP primeListT2 boundary118 ok118

theorem boundary120 : Fc 24300 31457280 = 3721879 := boundaryP primeListT2 boundary119 ok119

theorem boundary121 : Fc 24300 31719424 = 3751057 := boundaryP primeListT2 boundary120 ok120

theorem boundary122 : Fc 24300 31981568 = 3780341 := boundaryP primeListT2 boundary121 ok121

theorem boundary123 : Fc 24300 32243712 = 3809479 := boundaryP primeListT2 boundary122 ok122

theorem boundary124 : Fc 24300 32505856 = 3838496 := boundaryP primeListT2 boundary123 ok123

theorem boundary125 : Fc 24300 32768000 = 3867667 := boundaryP primeListT2 boundary124 ok124

theorem boundary126 : Fc 24300 33030144 = 3896810 := boundaryP primeListT2 boundary125 ok125

theorem boundary127 : Fc 24300 33292288 = 3925999 := boundaryP primeListT2 boundary126 ok126

theorem boundary128 : Fc 24300 33554432 = 3955110 := boundaryP primeListT2 boundary127 ok127

theorem boundary129 : Fc 24300 33816576 = 3984243 := boundaryP primeListT2 boundary128 ok128

theorem boundary130 : Fc 24300 34078720 = 4013344 := boundaryP primeListT2 boundary129 ok129

theorem boundary131 : Fc 24300 34340864 = 4042362 := boundaryP primeListT2 boundary130 ok130

theorem boundary132 : Fc 24300 34603008 = 4071344 := boundaryP primeListT2 boundary131 ok131

theorem boundary133 : Fc 24300 34865152 = 4100503 := boundaryP primeListT2 boundary132 ok132

theorem boundary134 : Fc 24300 35127296 = 4129459 := boundaryP primeListT2 boundary133 ok133

theorem boundary135 : Fc 24300 35389440 = 4158449 := boundaryP primeListT2 boundary134 ok134

theorem boundary136 : Fc 24300 35651584 = 4187452 := boundaryP primeListT2 boundary135 ok135

theorem boundary137 : Fc 24300 35913728 = 4216450 := boundaryP primeListT2 boundary136 ok136

theorem boundary138 : Fc 24300 36175872 = 4245570 := boundaryP primeListT2 boundary137 ok137

theorem boundary139 : Fc 24300 36438016 = 4274487 := boundaryP primeListT2 boundary138 ok138

theorem boundary140 : Fc 24300 36700160 = 4303440 := boundaryP primeListT2 boundary139 ok139

theorem boundary141 : Fc 24300 36962304 = 4332412 := boundaryP primeListT2 boundary140 ok140

theorem boundary142 : Fc 24300 37224448 = 4361245 := boundaryP primeListT2 boundary141 ok141

theorem boundary143 : Fc 24300 37486592 = 4390141 := boundaryP primeListT2 boundary142 ok142

theorem boundary144 : Fc 24300 37748736 = 4419119 := boundaryP primeListT2 boundary143 ok143

theorem boundary145 : Fc 24300 38010880 = 4448123 := boundaryP primeListT2 boundary144 ok144

theorem boundary146 : Fc 24300 38273024 = 4476881 := boundaryP primeListT2 boundary145 ok145

theorem boundary147 : Fc 24300 38535168 = 4505706 := boundaryP primeListT2 boundary146 ok146

theorem boundary148 : Fc 24300 38797312 = 4534577 := boundaryP primeListT2 boundary147 ok147

theorem boundary149 : Fc 24300 39059456 = 4563408 := boundaryP primeListT2 boundary148 ok148

theorem boundary150 : Fc 24300 39321600 = 4592134 := boundaryP primeListT2 boundary149 ok149

theorem boundary151 : Fc 24300 39583744 = 4620986 := boundaryP primeListT2 boundary150 ok150

theorem boundary152 : Fc 24300 39845888 = 4649789 := boundaryP primeListT2 boundary151 ok151

theorem boundary153 : Fc 24300 40108032 = 4678495 := boundaryP primeListT2 boundary152 ok152

theorem boundary154 : Fc 24300 40370176 = 4707362 := boundaryP primeListT2 boundary153 ok153

theorem boundary155 : Fc 24300 40632320 = 4736379 := boundaryP primeListT3 boundary154 ok154

theorem boundary156 : Fc 24300 40894464 = 4765105 := boundaryP primeListT3 boundary155 ok155

theorem boundary157 : Fc 24300 41156608 = 4793826 := boundaryP primeListT3 boundary156 ok156

theorem boundary158 : Fc 24300 41418752 = 4822679 := boundaryP primeListT3 boundary157 ok157

theorem boundary159 : Fc 24300 41680896 = 4851331 := boundaryP primeListT3 boundary158 ok158

theorem boundary160 : Fc 24300 41943040 = 4880107 := boundaryP primeListT3 boundary159 ok159

theorem boundary161 : Fc 24300 42205184 = 4908770 := boundaryP primeListT3 boundary160 ok160

theorem boundary162 : Fc 24300 42467328 = 4937416 := boundaryP primeListT3 boundary161 ok161

theorem boundary163 : Fc 24300 42729472 = 4966164 := boundaryP primeListT3 boundary162 ok162

theorem boundary164 : Fc 24300 42991616 = 4994865 := boundaryP primeListT3 boundary163 ok163

theorem boundary165 : Fc 24300 43253760 = 5023544 := boundaryP primeListT3 boundary164 ok164

theorem boundary166 : Fc 24300 43515904 = 5052261 := boundaryP primeListT3 boundary165 ok165

theorem boundary167 : Fc 24300 43778048 = 5080870 := boundaryP primeListT3 boundary166 ok166

theorem boundary168 : Fc 24300 44040192 = 5109579 := boundaryP primeListT3 boundary167 ok167

theorem boundary169 : Fc 24300 44302336 = 5138159 := boundaryP primeListT3 boundary168 ok168

theorem boundary170 : Fc 24300 44564480 = 5166886 := boundaryP primeListT3 boundary169 ok169

theorem boundary171 : Fc 24300 44826624 = 5195433 := boundaryP primeListT3 boundary170 ok170

theorem boundary172 : Fc 24300 45088768 = 5224037 := boundaryP primeListT3 boundary171 ok171

theorem boundary173 : Fc 24300 45350912 = 5252672 := boundaryP primeListT3 boundary172 ok172

theorem boundary174 : Fc 24300 45613056 = 5281337 := boundaryP primeListT3 boundary173 ok173

theorem boundary175 : Fc 24300 45875200 = 5309982 := boundaryP primeListT3 boundary174 ok174

theorem boundary176 : Fc 24300 46137344 = 5338497 := boundaryP primeListT3 boundary175 ok175

theorem boundary177 : Fc 24300 46399488 = 5367083 := boundaryP primeListT3 boundary176 ok176

theorem boundary178 : Fc 24300 46661632 = 5395545 := boundaryP primeListT3 boundary177 ok177

theorem boundary179 : Fc 24300 46923776 = 5424088 := boundaryP primeListT3 boundary178 ok178

theorem boundary180 : Fc 24300 47185920 = 5452680 := boundaryP primeListT3 boundary179 ok179

theorem boundary181 : Fc 24300 47448064 = 5481337 := boundaryP primeListT3 boundary180 ok180

theorem boundary182 : Fc 24300 47710208 = 5509904 := boundaryP primeListT3 boundary181 ok181

theorem boundary183 : Fc 24300 47972352 = 5538454 := boundaryP primeListT3 boundary182 ok182

theorem boundary184 : Fc 24300 48234496 = 5566929 := boundaryP primeListT3 boundary183 ok183

theorem boundary185 : Fc 24300 48496640 = 5595482 := boundaryP primeListT3 boundary184 ok184

theorem boundary186 : Fc 24300 48758784 = 5624006 := boundaryP primeListT3 boundary185 ok185

theorem boundary187 : Fc 24300 49020928 = 5652521 := boundaryP primeListT3 boundary186 ok186

theorem boundary188 : Fc 24300 49283072 = 5681053 := boundaryP primeListT3 boundary187 ok187

theorem boundary189 : Fc 24300 49545216 = 5709426 := boundaryP primeListT3 boundary188 ok188

theorem boundary190 : Fc 24300 49807360 = 5737851 := boundaryP primeListT3 boundary189 ok189

theorem boundary191 : Fc 24300 50069504 = 5766326 := boundaryP primeListT3 boundary190 ok190

theorem boundary192 : Fc 24300 50331648 = 5794707 := boundaryP primeListT3 boundary191 ok191

theorem boundary193 : Fc 24300 50593792 = 5823154 := boundaryP primeListT3 boundary192 ok192

theorem boundary194 : Fc 24300 50855936 = 5851609 := boundaryP primeListT3 boundary193 ok193

theorem boundary195 : Fc 24300 51118080 = 5880108 := boundaryP primeListT3 boundary194 ok194

theorem boundary196 : Fc 24300 51380224 = 5908651 := boundaryP primeListT3 boundary195 ok195

theorem boundary197 : Fc 24300 51642368 = 5936992 := boundaryP primeListT3 boundary196 ok196

theorem boundary198 : Fc 24300 51904512 = 5965394 := boundaryP primeListT3 boundary197 ok197

theorem boundary199 : Fc 24300 52166656 = 5993944 := boundaryP primeListT3 boundary198 ok198

theorem boundary200 : Fc 24300 52428800 = 6022310 := boundaryP primeListT3 boundary199 ok199

theorem boundary201 : Fc 24300 52690944 = 6050697 := boundaryP primeListT3 boundary200 ok200

theorem boundary202 : Fc 24300 52953088 = 6079030 := boundaryP primeListT3 boundary201 ok201

theorem boundary203 : Fc 24300 53215232 = 6107333 := boundaryP primeListT3 boundary202 ok202

theorem boundary204 : Fc 24300 53477376 = 6135660 := boundaryP primeListT3 boundary203 ok203

theorem boundary205 : Fc 24300 53739520 = 6164151 := boundaryP primeListT3 boundary204 ok204

theorem boundary206 : Fc 24300 54001664 = 6192447 := boundaryP primeListT3 boundary205 ok205

theorem boundary207 : Fc 24300 54263808 = 6220998 := boundaryP primeListT3 boundary206 ok206

theorem boundary208 : Fc 24300 54525952 = 6249284 := boundaryP primeListT3 boundary207 ok207

theorem boundary209 : Fc 24300 54788096 = 6277694 := boundaryP primeListT3 boundary208 ok208

theorem boundary210 : Fc 24300 55050240 = 6306136 := boundaryP primeListT3 boundary209 ok209

theorem boundary211 : Fc 24300 55312384 = 6334222 := boundaryP primeListT3 boundary210 ok210

theorem boundary212 : Fc 24300 55574528 = 6362538 := boundaryP primeListT3 boundary211 ok211

theorem boundary213 : Fc 24300 55836672 = 6390697 := boundaryP primeListT3 boundary212 ok212

theorem boundary214 : Fc 24300 56098816 = 6419170 := boundaryP primeListT3 boundary213 ok213

theorem boundary215 : Fc 24300 56360960 = 6447355 := boundaryP primeListT3 boundary214 ok214

theorem boundary216 : Fc 24300 56623104 = 6475693 := boundaryP primeListT3 boundary215 ok215

theorem boundary217 : Fc 24300 56885248 = 6503828 := boundaryP primeListT3 boundary216 ok216

theorem boundary218 : Fc 24300 57147392 = 6532058 := boundaryP primeListT3 boundary217 ok217

theorem boundary219 : Fc 24300 57409536 = 6560212 := boundaryP primeListT3 boundary218 ok218

theorem boundary220 : Fc 24300 57671680 = 6588448 := boundaryP primeListT3 boundary219 ok219

theorem boundary221 : Fc 24300 57933824 = 6616652 := boundaryP primeListT3 boundary220 ok220

theorem boundary222 : Fc 24300 58195968 = 6645046 := boundaryP primeListT3 boundary221 ok221

theorem boundary223 : Fc 24300 58458112 = 6673214 := boundaryP primeListT3 boundary222 ok222

theorem boundary224 : Fc 24300 58720256 = 6701396 := boundaryP primeListT3 boundary223 ok223

theorem boundary225 : Fc 24300 58982400 = 6729664 := boundaryP primeListT3 boundary224 ok224

theorem boundary226 : Fc 24300 59244544 = 6757856 := boundaryP primeListT3 boundary225 ok225

theorem boundary227 : Fc 24300 59506688 = 6785934 := boundaryP primeListT3 boundary226 ok226

theorem boundary228 : Fc 24300 59768832 = 6814050 := boundaryP primeListT3 boundary227 ok227

theorem boundary229 : Fc 24300 60030976 = 6842341 := boundaryP primeListT3 boundary228 ok228

theorem boundary230 : Fc 24300 60293120 = 6870403 := boundaryP primeListT3 boundary229 ok229

theorem boundary231 : Fc 24300 60555264 = 6898600 := boundaryP primeListT3 boundary230 ok230

theorem boundary232 : Fc 24300 60817408 = 6926728 := boundaryP primeListT3 boundary231 ok231

theorem boundary233 : Fc 24300 61079552 = 6954885 := boundaryP primeListT3 boundary232 ok232

theorem boundary234 : Fc 24300 61341696 = 6982924 := boundaryP primeListT3 boundary233 ok233

theorem boundary235 : Fc 24300 61603840 = 7011108 := boundaryP primeListT3 boundary234 ok234

theorem boundary236 : Fc 24300 61865984 = 7039324 := boundaryP primeListT3 boundary235 ok235

theorem boundary237 : Fc 24300 62128128 = 7067531 := boundaryP primeListT3 boundary236 ok236

theorem boundary238 : Fc 24300 62390272 = 7095677 := boundaryP primeListT3 boundary237 ok237

theorem boundary239 : Fc 24300 62652416 = 7123795 := boundaryP primeListT3 boundary238 ok238

theorem boundary240 : Fc 24300 62914560 = 7151933 := boundaryP primeListT3 boundary239 ok239

theorem boundary241 : Fc 24300 63176704 = 7180084 := boundaryP primeListT3 boundary240 ok240

theorem boundary242 : Fc 24300 63438848 = 7208178 := boundaryP primeListT3 boundary241 ok241

theorem boundary243 : Fc 24300 63700992 = 7236242 := boundaryP primeListT3 boundary242 ok242

theorem boundary244 : Fc 24300 63963136 = 7264309 := boundaryP primeListT3 boundary243 ok243

theorem boundary245 : Fc 24300 64225280 = 7292394 := boundaryP primeListT3 boundary244 ok244

theorem boundary246 : Fc 24300 64487424 = 7320649 := boundaryP primeListT3 boundary245 ok245

theorem boundary247 : Fc 24300 64749568 = 7348777 := boundaryP primeListT3 boundary246 ok246

theorem boundary248 : Fc 24300 65011712 = 7376715 := boundaryP primeListT3 boundary247 ok247

theorem boundary249 : Fc 24300 65273856 = 7404669 := boundaryP primeListT3 boundary248 ok248

theorem boundary250 : Fc 24300 65536000 = 7432898 := boundaryP primeListT3 boundary249 ok249

theorem boundary251 : Fc 24300 65798144 = 7460895 := boundaryP primeListT3 boundary250 ok250

theorem boundary252 : Fc 24300 66060288 = 7488883 := boundaryP primeListT3 boundary251 ok251

theorem boundary253 : Fc 24300 66322432 = 7516909 := boundaryP primeListT3 boundary252 ok252

theorem boundary254 : Fc 24300 66584576 = 7544999 := boundaryP primeListT3 boundary253 ok253

theorem boundary255 : Fc 24300 66846720 = 7572886 := boundaryP primeListT3 boundary254 ok254

theorem boundary256 : Fc 24300 67108864 = 7600854 := boundaryP primeListT3 boundary255 ok255

theorem boundary257 : Fc 24300 67371008 = 7628928 := boundaryP primeListT3 boundary256 ok256

theorem boundary258 : Fc 24300 67633152 = 7657005 := boundaryP primeListT3 boundary257 ok257

theorem boundary259 : Fc 24300 67895296 = 7684875 := boundaryP primeListT3 boundary258 ok258

theorem boundary260 : Fc 24300 68157440 = 7712786 := boundaryP primeListT3 boundary259 ok259

theorem boundary261 : Fc 24300 68419584 = 7740944 := boundaryP primeListT3 boundary260 ok260

theorem boundary262 : Fc 24300 68681728 = 7768868 := boundaryP primeListT3 boundary261 ok261

theorem boundary263 : Fc 24300 68943872 = 7796843 := boundaryP primeListT3 boundary262 ok262

theorem boundary264 : Fc 24300 69206016 = 7824717 := boundaryP primeListT3 boundary263 ok263

theorem boundary265 : Fc 24300 69468160 = 7852687 := boundaryP primeListT3 boundary264 ok264

theorem boundary266 : Fc 24300 69730304 = 7880674 := boundaryP primeListT3 boundary265 ok265

theorem boundary267 : Fc 24300 69992448 = 7908704 := boundaryP primeListT3 boundary266 ok266

theorem boundary268 : Fc 24300 70254592 = 7936564 := boundaryP primeListT3 boundary267 ok267

theorem boundary269 : Fc 24300 70516736 = 7964385 := boundaryP primeListT3 boundary268 ok268

theorem boundary270 : Fc 24300 70778880 = 7992325 := boundaryP primeListT3 boundary269 ok269

theorem boundary271 : Fc 24300 71041024 = 8020351 := boundaryP primeListT3 boundary270 ok270

theorem boundary272 : Fc 24300 71303168 = 8048334 := boundaryP primeListT3 boundary271 ok271

theorem boundary273 : Fc 24300 71565312 = 8076344 := boundaryP primeListT3 boundary272 ok272

theorem boundary274 : Fc 24300 71827456 = 8104314 := boundaryP primeListT3 boundary273 ok273

theorem boundary275 : Fc 24300 72089600 = 8132267 := boundaryP primeListT4 boundary274 ok274

theorem boundary276 : Fc 24300 72351744 = 8160235 := boundaryP primeListT4 boundary275 ok275

theorem boundary277 : Fc 24300 72613888 = 8187927 := boundaryP primeListT4 boundary276 ok276

theorem boundary278 : Fc 24300 72876032 = 8215900 := boundaryP primeListT4 boundary277 ok277

theorem boundary279 : Fc 24300 73138176 = 8243863 := boundaryP primeListT4 boundary278 ok278

theorem boundary280 : Fc 24300 73400320 = 8271729 := boundaryP primeListT4 boundary279 ok279

theorem boundary281 : Fc 24300 73662464 = 8299631 := boundaryP primeListT4 boundary280 ok280

theorem boundary282 : Fc 24300 73924608 = 8327472 := boundaryP primeListT4 boundary281 ok281

theorem boundary283 : Fc 24300 74186752 = 8355341 := boundaryP primeListT4 boundary282 ok282

theorem boundary284 : Fc 24300 74448896 = 8383237 := boundaryP primeListT4 boundary283 ok283

theorem boundary285 : Fc 24300 74711040 = 8411024 := boundaryP primeListT4 boundary284 ok284

theorem boundary286 : Fc 24300 74973184 = 8438881 := boundaryP primeListT4 boundary285 ok285

theorem boundary287 : Fc 24300 75235328 = 8466668 := boundaryP primeListT4 boundary286 ok286

theorem boundary288 : Fc 24300 75497472 = 8494422 := boundaryP primeListT4 boundary287 ok287

theorem boundary289 : Fc 24300 75759616 = 8522254 := boundaryP primeListT4 boundary288 ok288

theorem boundary290 : Fc 24300 76021760 = 8550036 := boundaryP primeListT4 boundary289 ok289

theorem boundary291 : Fc 24300 76283904 = 8577709 := boundaryP primeListT4 boundary290 ok290

theorem boundary292 : Fc 24300 76546048 = 8605678 := boundaryP primeListT4 boundary291 ok291

theorem boundary293 : Fc 24300 76808192 = 8633462 := boundaryP primeListT4 boundary292 ok292

theorem boundary294 : Fc 24300 77070336 = 8661282 := boundaryP primeListT4 boundary293 ok293

theorem boundary295 : Fc 24300 77332480 = 8689159 := boundaryP primeListT4 boundary294 ok294

theorem boundary296 : Fc 24300 77594624 = 8716925 := boundaryP primeListT4 boundary295 ok295

theorem boundary297 : Fc 24300 77856768 = 8744747 := boundaryP primeListT4 boundary296 ok296

theorem boundary298 : Fc 24300 78118912 = 8772552 := boundaryP primeListT4 boundary297 ok297

theorem boundary299 : Fc 24300 78381056 = 8800370 := boundaryP primeListT4 boundary298 ok298

theorem boundary300 : Fc 24300 78643200 = 8828150 := boundaryP primeListT4 boundary299 ok299

theorem boundary301 : Fc 24300 78905344 = 8855893 := boundaryP primeListT4 boundary300 ok300

theorem boundary302 : Fc 24300 79167488 = 8883659 := boundaryP primeListT4 boundary301 ok301

theorem boundary303 : Fc 24300 79429632 = 8911267 := boundaryP primeListT4 boundary302 ok302

theorem boundary304 : Fc 24300 79691776 = 8939101 := boundaryP primeListT4 boundary303 ok303

theorem boundary305 : Fc 24300 79953920 = 8966871 := boundaryP primeListT4 boundary304 ok304

theorem boundary306 : Fc 24300 80216064 = 8994622 := boundaryP primeListT4 boundary305 ok305

theorem boundary307 : Fc 24300 80478208 = 9022533 := boundaryP primeListT4 boundary306 ok306

theorem boundary308 : Fc 24300 80740352 = 9050101 := boundaryP primeListT4 boundary307 ok307

theorem boundary309 : Fc 24300 81002496 = 9077795 := boundaryP primeListT4 boundary308 ok308

theorem boundary310 : Fc 24300 81264640 = 9105522 := boundaryP primeListT4 boundary309 ok309

theorem boundary311 : Fc 24300 81526784 = 9133274 := boundaryP primeListT4 boundary310 ok310

theorem boundary312 : Fc 24300 81788928 = 9161132 := boundaryP primeListT4 boundary311 ok311

theorem boundary313 : Fc 24300 82051072 = 9188851 := boundaryP primeListT4 boundary312 ok312

theorem boundary314 : Fc 24300 82313216 = 9216572 := boundaryP primeListT4 boundary313 ok313

theorem boundary315 : Fc 24300 82575360 = 9244209 := boundaryP primeListT4 boundary314 ok314

theorem boundary316 : Fc 24300 82837504 = 9271757 := boundaryP primeListT4 boundary315 ok315

theorem boundary317 : Fc 24300 83099648 = 9299448 := boundaryP primeListT4 boundary316 ok316

theorem boundary318 : Fc 24300 83361792 = 9327270 := boundaryP primeListT4 boundary317 ok317

theorem boundary319 : Fc 24300 83623936 = 9354988 := boundaryP primeListT4 boundary318 ok318

theorem boundary320 : Fc 24300 83886080 = 9382701 := boundaryP primeListT4 boundary319 ok319

theorem boundary321 : Fc 24300 84148224 = 9410366 := boundaryP primeListT4 boundary320 ok320

theorem boundary322 : Fc 24300 84410368 = 9438032 := boundaryP primeListT4 boundary321 ok321

theorem boundary323 : Fc 24300 84672512 = 9465753 := boundaryP primeListT4 boundary322 ok322

theorem boundary324 : Fc 24300 84934656 = 9493522 := boundaryP primeListT4 boundary323 ok323

theorem boundary325 : Fc 24300 85196800 = 9521233 := boundaryP primeListT4 boundary324 ok324

theorem boundary326 : Fc 24300 85458944 = 9548793 := boundaryP primeListT4 boundary325 ok325

theorem boundary327 : Fc 24300 85721088 = 9576614 := boundaryP primeListT4 boundary326 ok326

theorem boundary328 : Fc 24300 85983232 = 9604244 := boundaryP primeListT4 boundary327 ok327

theorem boundary329 : Fc 24300 86245376 = 9631882 := boundaryP primeListT4 boundary328 ok328

theorem boundary330 : Fc 24300 86507520 = 9659504 := boundaryP primeListT4 boundary329 ok329

theorem boundary331 : Fc 24300 86769664 = 9687232 := boundaryP primeListT4 boundary330 ok330

theorem boundary332 : Fc 24300 87031808 = 9714874 := boundaryP primeListT4 boundary331 ok331

theorem boundary333 : Fc 24300 87293952 = 9742427 := boundaryP primeListT4 boundary332 ok332

theorem boundary334 : Fc 24300 87556096 = 9769981 := boundaryP primeListT4 boundary333 ok333

theorem boundary335 : Fc 24300 87818240 = 9797717 := boundaryP primeListT4 boundary334 ok334

theorem boundary336 : Fc 24300 88080384 = 9825330 := boundaryP primeListT4 boundary335 ok335

theorem boundary337 : Fc 24300 88342528 = 9852900 := boundaryP primeListT4 boundary336 ok336

theorem boundary338 : Fc 24300 88604672 = 9880658 := boundaryP primeListT4 boundary337 ok337

theorem boundary339 : Fc 24300 88866816 = 9908218 := boundaryP primeListT4 boundary338 ok338

theorem boundary340 : Fc 24300 89128960 = 9935984 := boundaryP primeListT4 boundary339 ok339

theorem boundary341 : Fc 24300 89391104 = 9963432 := boundaryP primeListT4 boundary340 ok340

theorem boundary342 : Fc 24300 89653248 = 9991037 := boundaryP primeListT4 boundary341 ok341

theorem boundary343 : Fc 24300 89915392 = 10018816 := boundaryP primeListT4 boundary342 ok342

theorem boundary344 : Fc 24300 90177536 = 10046338 := boundaryP primeListT4 boundary343 ok343

theorem boundary345 : Fc 24300 90439680 = 10073785 := boundaryP primeListT4 boundary344 ok344

theorem boundary346 : Fc 24300 90701824 = 10101275 := boundaryP primeListT4 boundary345 ok345

theorem boundary347 : Fc 24300 90963968 = 10128798 := boundaryP primeListT4 boundary346 ok346

theorem boundary348 : Fc 24300 91226112 = 10156243 := boundaryP primeListT4 boundary347 ok347

theorem boundary349 : Fc 24300 91488256 = 10183676 := boundaryP primeListT4 boundary348 ok348

theorem boundary350 : Fc 24300 91750400 = 10211240 := boundaryP primeListT4 boundary349 ok349

theorem boundary351 : Fc 24300 92012544 = 10238861 := boundaryP primeListT4 boundary350 ok350

theorem boundary352 : Fc 24300 92274688 = 10266512 := boundaryP primeListT4 boundary351 ok351

theorem boundary353 : Fc 24300 92536832 = 10294094 := boundaryP primeListT4 boundary352 ok352

theorem boundary354 : Fc 24300 92798976 = 10321723 := boundaryP primeListT4 boundary353 ok353

theorem boundary355 : Fc 24300 93061120 = 10349236 := boundaryP primeListT4 boundary354 ok354

theorem boundary356 : Fc 24300 93323264 = 10376790 := boundaryP primeListT4 boundary355 ok355

theorem boundary357 : Fc 24300 93585408 = 10404276 := boundaryP primeListT4 boundary356 ok356

theorem boundary358 : Fc 24300 93847552 = 10431815 := boundaryP primeListT4 boundary357 ok357

theorem boundary359 : Fc 24300 94109696 = 10459363 := boundaryP primeListT4 boundary358 ok358

theorem boundary360 : Fc 24300 94371840 = 10486781 := boundaryP primeListT4 boundary359 ok359

theorem boundary361 : Fc 24300 94633984 = 10514371 := boundaryP primeListT4 boundary360 ok360

theorem boundary362 : Fc 24300 94896128 = 10541809 := boundaryP primeListT4 boundary361 ok361

theorem boundary363 : Fc 24300 95158272 = 10569392 := boundaryP primeListT4 boundary362 ok362

theorem boundary364 : Fc 24300 95420416 = 10596820 := boundaryP primeListT4 boundary363 ok363

theorem boundary365 : Fc 24300 95682560 = 10624210 := boundaryP primeListT4 boundary364 ok364

theorem boundary366 : Fc 24300 95944704 = 10651531 := boundaryP primeListT4 boundary365 ok365

theorem boundary367 : Fc 24300 96206848 = 10679057 := boundaryP primeListT4 boundary366 ok366

theorem boundary368 : Fc 24300 96468992 = 10706576 := boundaryP primeListT4 boundary367 ok367

theorem boundary369 : Fc 24300 96731136 = 10733987 := boundaryP primeListT4 boundary368 ok368

theorem boundary370 : Fc 24300 96993280 = 10761639 := boundaryP primeListT4 boundary369 ok369

theorem boundary371 : Fc 24300 97255424 = 10789152 := boundaryP primeListT4 boundary370 ok370

theorem boundary372 : Fc 24300 97517568 = 10816727 := boundaryP primeListT4 boundary371 ok371

theorem boundary373 : Fc 24300 97779712 = 10844105 := boundaryP primeListT4 boundary372 ok372

theorem boundary374 : Fc 24300 98041856 = 10871587 := boundaryP primeListT4 boundary373 ok373

theorem boundary375 : Fc 24300 98304000 = 10898892 := boundaryP primeListT4 boundary374 ok374

theorem boundary376 : Fc 24300 98566144 = 10926302 := boundaryP primeListT4 boundary375 ok375

theorem boundary377 : Fc 24300 98828288 = 10953648 := boundaryP primeListT4 boundary376 ok376

theorem boundary378 : Fc 24300 99090432 = 10980936 := boundaryP primeListT4 boundary377 ok377

theorem boundary379 : Fc 24300 99352576 = 11008536 := boundaryP primeListT4 boundary378 ok378

theorem boundary380 : Fc 24300 99614720 = 11035856 := boundaryP primeListT4 boundary379 ok379

theorem boundary381 : Fc 24300 99876864 = 11063308 := boundaryP primeListT4 boundary380 ok380

theorem boundary382 : Fc 24300 100139008 = 11090922 := boundaryP primeListT4 boundary381 ok381

theorem boundary383 : Fc 24300 100401152 = 11118266 := boundaryP primeListT4 boundary382 ok382

theorem boundary384 : Fc 24300 100663296 = 11145681 := boundaryP primeListT4 boundary383 ok383

theorem boundary385 : Fc 24300 100925440 = 11173093 := boundaryP primeListT4 boundary384 ok384

theorem boundary386 : Fc 24300 101187584 = 11200534 := boundaryP primeListT4 boundary385 ok385

theorem boundary387 : Fc 24300 101449728 = 11227890 := boundaryP primeListT4 boundary386 ok386

theorem boundary388 : Fc 24300 101711872 = 11255356 := boundaryP primeListT4 boundary387 ok387

theorem boundary389 : Fc 24300 101974016 = 11282745 := boundaryP primeListT4 boundary388 ok388

theorem boundary390 : Fc 24300 102236160 = 11310117 := boundaryP primeListT4 boundary389 ok389

theorem boundary391 : Fc 24300 102498304 = 11337581 := boundaryP primeListT4 boundary390 ok390

theorem boundary392 : Fc 24300 102760448 = 11364953 := boundaryP primeListT4 boundary391 ok391

theorem boundary393 : Fc 24300 103022592 = 11392289 := boundaryP primeListT4 boundary392 ok392

theorem boundary394 : Fc 24300 103284736 = 11419688 := boundaryP primeListT4 boundary393 ok393

theorem boundary395 : Fc 24300 103546880 = 11447090 := boundaryP primeListT4 boundary394 ok394

theorem boundary396 : Fc 24300 103809024 = 11474539 := boundaryP primeListT4 boundary395 ok395

theorem boundary397 : Fc 24300 104071168 = 11501895 := boundaryP primeListT4 boundary396 ok396

theorem boundary398 : Fc 24300 104333312 = 11529188 := boundaryP primeListT4 boundary397 ok397

theorem boundary399 : Fc 24300 104595456 = 11556524 := boundaryP primeListT4 boundary398 ok398

theorem boundary400 : Fc 24300 104857600 = 11584059 := boundaryP primeListT4 boundary399 ok399

theorem boundary401 : Fc 24300 105119744 = 11611386 := boundaryP primeListT4 boundary400 ok400

theorem boundary402 : Fc 24300 105381888 = 11638644 := boundaryP primeListT4 boundary401 ok401

theorem boundary403 : Fc 24300 105644032 = 11666006 := boundaryP primeListT4 boundary402 ok402

theorem boundary404 : Fc 24300 105906176 = 11693403 := boundaryP primeListT4 boundary403 ok403

theorem boundary405 : Fc 24300 106168320 = 11720707 := boundaryP primeListT4 boundary404 ok404

theorem boundary406 : Fc 24300 106430464 = 11747956 := boundaryP primeListT4 boundary405 ok405

theorem boundary407 : Fc 24300 106692608 = 11775389 := boundaryP primeListT4 boundary406 ok406

theorem boundary408 : Fc 24300 106954752 = 11802573 := boundaryP primeListT4 boundary407 ok407

theorem boundary409 : Fc 24300 107216896 = 11829877 := boundaryP primeListT4 boundary408 ok408

theorem boundary410 : Fc 24300 107479040 = 11857384 := boundaryP primeListT4 boundary409 ok409

theorem boundary411 : Fc 24300 107741184 = 11884744 := boundaryP primeListT4 boundary410 ok410

theorem boundary412 : Fc 24300 108003328 = 11912035 := boundaryP primeListT4 boundary411 ok411

theorem boundary413 : Fc 24300 108265472 = 11939378 := boundaryP primeListT4 boundary412 ok412

theorem boundary414 : Fc 24300 108527616 = 11966567 := boundaryP primeListT4 boundary413 ok413

theorem boundary415 : Fc 24300 108789760 = 11993922 := boundaryP primeListT4 boundary414 ok414

theorem boundary416 : Fc 24300 109051904 = 12021191 := boundaryP primeListT4 boundary415 ok415

theorem boundary417 : Fc 24300 109314048 = 12048452 := boundaryP primeListT4 boundary416 ok416

theorem boundary418 : Fc 24300 109576192 = 12075780 := boundaryP primeListT4 boundary417 ok417

theorem boundary419 : Fc 24300 109838336 = 12103060 := boundaryP primeListT4 boundary418 ok418

theorem boundary420 : Fc 24300 110100480 = 12130300 := boundaryP primeListT4 boundary419 ok419

theorem boundary421 : Fc 24300 110362624 = 12157526 := boundaryP primeListT4 boundary420 ok420

theorem boundary422 : Fc 24300 110624768 = 12184825 := boundaryP primeListT4 boundary421 ok421

theorem boundary423 : Fc 24300 110886912 = 12212092 := boundaryP primeListT4 boundary422 ok422

theorem boundary424 : Fc 24300 111149056 = 12239492 := boundaryP primeListT4 boundary423 ok423

theorem boundary425 : Fc 24300 111411200 = 12266738 := boundaryP primeListT4 boundary424 ok424

theorem boundary426 : Fc 24300 111673344 = 12294132 := boundaryP primeListT4 boundary425 ok425

theorem boundary427 : Fc 24300 111935488 = 12321431 := boundaryP primeListT4 boundary426 ok426

theorem boundary428 : Fc 24300 112197632 = 12348795 := boundaryP primeListT4 boundary427 ok427

theorem boundary429 : Fc 24300 112459776 = 12375938 := boundaryP primeListT4 boundary428 ok428

theorem boundary430 : Fc 24300 112721920 = 12403144 := boundaryP primeListT5 boundary429 ok429

theorem boundary431 : Fc 24300 112984064 = 12430392 := boundaryP primeListT5 boundary430 ok430

theorem boundary432 : Fc 24300 113246208 = 12457678 := boundaryP primeListT5 boundary431 ok431

theorem boundary433 : Fc 24300 113508352 = 12484932 := boundaryP primeListT5 boundary432 ok432

theorem boundary434 : Fc 24300 113770496 = 12512189 := boundaryP primeListT5 boundary433 ok433

theorem boundary435 : Fc 24300 114032640 = 12539215 := boundaryP primeListT5 boundary434 ok434

theorem boundary436 : Fc 24300 114294784 = 12566532 := boundaryP primeListT5 boundary435 ok435

theorem boundary437 : Fc 24300 114556928 = 12593869 := boundaryP primeListT5 boundary436 ok436

theorem boundary438 : Fc 24300 114819072 = 12620958 := boundaryP primeListT5 boundary437 ok437

theorem boundary439 : Fc 24300 115081216 = 12648295 := boundaryP primeListT5 boundary438 ok438

theorem boundary440 : Fc 24300 115343360 = 12675607 := boundaryP primeListT5 boundary439 ok439

theorem boundary441 : Fc 24300 115605504 = 12702840 := boundaryP primeListT5 boundary440 ok440

theorem boundary442 : Fc 24300 115867648 = 12730123 := boundaryP primeListT5 boundary441 ok441

theorem boundary443 : Fc 24300 116129792 = 12757284 := boundaryP primeListT5 boundary442 ok442

theorem boundary444 : Fc 24300 116391936 = 12784465 := boundaryP primeListT5 boundary443 ok443

theorem boundary445 : Fc 24300 116654080 = 12811554 := boundaryP primeListT5 boundary444 ok444

theorem boundary446 : Fc 24300 116916224 = 12838672 := boundaryP primeListT5 boundary445 ok445

theorem boundary447 : Fc 24300 117178368 = 12865806 := boundaryP primeListT5 boundary446 ok446

theorem boundary448 : Fc 24300 117440512 = 12893156 := boundaryP primeListT5 boundary447 ok447

theorem boundary449 : Fc 24300 117702656 = 12920435 := boundaryP primeListT5 boundary448 ok448

theorem boundary450 : Fc 24300 117964800 = 12947542 := boundaryP primeListT5 boundary449 ok449

theorem boundary451 : Fc 24300 118226944 = 12974759 := boundaryP primeListT5 boundary450 ok450

theorem boundary452 : Fc 24300 118489088 = 13002082 := boundaryP primeListT5 boundary451 ok451

theorem boundary453 : Fc 24300 118751232 = 13029263 := boundaryP primeListT5 boundary452 ok452

theorem boundary454 : Fc 24300 119013376 = 13056615 := boundaryP primeListT5 boundary453 ok453

theorem boundary455 : Fc 24300 119275520 = 13083829 := boundaryP primeListT5 boundary454 ok454

theorem boundary456 : Fc 24300 119537664 = 13110952 := boundaryP primeListT5 boundary455 ok455

theorem boundary457 : Fc 24300 119799808 = 13138139 := boundaryP primeListT5 boundary456 ok456

theorem boundary458 : Fc 24300 120061952 = 13165316 := boundaryP primeListT5 boundary457 ok457

theorem boundary459 : Fc 24300 120324096 = 13192619 := boundaryP primeListT5 boundary458 ok458

theorem boundary460 : Fc 24300 120586240 = 13219802 := boundaryP primeListT5 boundary459 ok459

theorem boundary461 : Fc 24300 120848384 = 13246881 := boundaryP primeListT5 boundary460 ok460

theorem boundary462 : Fc 24300 121110528 = 13274019 := boundaryP primeListT5 boundary461 ok461

theorem boundary463 : Fc 24300 121372672 = 13301009 := boundaryP primeListT5 boundary462 ok462

theorem boundary464 : Fc 24300 121634816 = 13328218 := boundaryP primeListT5 boundary463 ok463

theorem boundary465 : Fc 24300 121896960 = 13355270 := boundaryP primeListT5 boundary464 ok464

theorem boundary466 : Fc 24300 122159104 = 13382387 := boundaryP primeListT5 boundary465 ok465

theorem boundary467 : Fc 24300 122421248 = 13409776 := boundaryP primeListT5 boundary466 ok466

theorem boundary468 : Fc 24300 122683392 = 13436984 := boundaryP primeListT5 boundary467 ok467

theorem boundary469 : Fc 24300 122945536 = 13464093 := boundaryP primeListT5 boundary468 ok468

theorem boundary470 : Fc 24300 123207680 = 13491086 := boundaryP primeListT5 boundary469 ok469

theorem boundary471 : Fc 24300 123469824 = 13518277 := boundaryP primeListT5 boundary470 ok470

theorem boundary472 : Fc 24300 123731968 = 13545382 := boundaryP primeListT5 boundary471 ok471

theorem boundary473 : Fc 24300 123994112 = 13572447 := boundaryP primeListT5 boundary472 ok472

theorem boundary474 : Fc 24300 124256256 = 13599667 := boundaryP primeListT5 boundary473 ok473

theorem boundary475 : Fc 24300 124518400 = 13626772 := boundaryP primeListT5 boundary474 ok474

theorem boundary476 : Fc 24300 124780544 = 13653946 := boundaryP primeListT5 boundary475 ok475

theorem boundary477 : Fc 24300 125042688 = 13680992 := boundaryP primeListT5 boundary476 ok476

theorem boundary478 : Fc 24300 125304832 = 13708152 := boundaryP primeListT5 boundary477 ok477

theorem boundary479 : Fc 24300 125566976 = 13735305 := boundaryP primeListT5 boundary478 ok478

theorem boundary480 : Fc 24300 125829120 = 13762474 := boundaryP primeListT5 boundary479 ok479

theorem boundary481 : Fc 24300 126091264 = 13789462 := boundaryP primeListT5 boundary480 ok480

theorem boundary482 : Fc 24300 126353408 = 13816523 := boundaryP primeListT5 boundary481 ok481

theorem boundary483 : Fc 24300 126615552 = 13843573 := boundaryP primeListT5 boundary482 ok482

theorem boundary484 : Fc 24300 126877696 = 13870672 := boundaryP primeListT5 boundary483 ok483

theorem boundary485 : Fc 24300 127139840 = 13897803 := boundaryP primeListT5 boundary484 ok484

theorem boundary486 : Fc 24300 127401984 = 13924953 := boundaryP primeListT5 boundary485 ok485

theorem boundary487 : Fc 24300 127664128 = 13951990 := boundaryP primeListT5 boundary486 ok486

theorem boundary488 : Fc 24300 127926272 = 13979208 := boundaryP primeListT5 boundary487 ok487

theorem boundary489 : Fc 24300 128188416 = 14006214 := boundaryP primeListT5 boundary488 ok488

theorem boundary490 : Fc 24300 128450560 = 14033116 := boundaryP primeListT5 boundary489 ok489

theorem boundary491 : Fc 24300 128712704 = 14060297 := boundaryP primeListT5 boundary490 ok490

theorem boundary492 : Fc 24300 128974848 = 14087403 := boundaryP primeListT5 boundary491 ok491

theorem boundary493 : Fc 24300 129236992 = 14114421 := boundaryP primeListT5 boundary492 ok492

theorem boundary494 : Fc 24300 129499136 = 14141517 := boundaryP primeListT5 boundary493 ok493

theorem boundary495 : Fc 24300 129761280 = 14168662 := boundaryP primeListT5 boundary494 ok494

theorem boundary496 : Fc 24300 130023424 = 14195622 := boundaryP primeListT5 boundary495 ok495

theorem boundary497 : Fc 24300 130285568 = 14222638 := boundaryP primeListT5 boundary496 ok496

theorem boundary498 : Fc 24300 130547712 = 14249742 := boundaryP primeListT5 boundary497 ok497

theorem boundary499 : Fc 24300 130809856 = 14276875 := boundaryP primeListT5 boundary498 ok498

theorem boundary500 : Fc 24300 131072000 = 14303984 := boundaryP primeListT5 boundary499 ok499

theorem boundary501 : Fc 24300 131334144 = 14331130 := boundaryP primeListT5 boundary500 ok500

theorem boundary502 : Fc 24300 131596288 = 14358165 := boundaryP primeListT5 boundary501 ok501

theorem boundary503 : Fc 24300 131858432 = 14384996 := boundaryP primeListT5 boundary502 ok502

theorem boundary504 : Fc 24300 132120576 = 14411969 := boundaryP primeListT5 boundary503 ok503

theorem boundary505 : Fc 24300 132382720 = 14438943 := boundaryP primeListT5 boundary504 ok504

theorem boundary506 : Fc 24300 132644864 = 14466055 := boundaryP primeListT5 boundary505 ok505

theorem boundary507 : Fc 24300 132907008 = 14493299 := boundaryP primeListT5 boundary506 ok506

theorem boundary508 : Fc 24300 133169152 = 14520299 := boundaryP primeListT5 boundary507 ok507

theorem boundary509 : Fc 24300 133431296 = 14547098 := boundaryP primeListT5 boundary508 ok508

theorem boundary510 : Fc 24300 133693440 = 14574111 := boundaryP primeListT5 boundary509 ok509

theorem boundary511 : Fc 24300 133955584 = 14601167 := boundaryP primeListT5 boundary510 ok510

theorem boundary512 : Fc 24300 134217728 = 14628144 := boundaryP primeListT5 boundary511 ok511

theorem boundary513 : Fc 24300 134479872 = 14655245 := boundaryP primeListT5 boundary512 ok512

theorem boundary514 : Fc 24300 134742016 = 14682294 := boundaryP primeListT5 boundary513 ok513

theorem boundary515 : Fc 24300 135004160 = 14709128 := boundaryP primeListT5 boundary514 ok514

theorem boundary516 : Fc 24300 135266304 = 14736119 := boundaryP primeListT5 boundary515 ok515

theorem boundary517 : Fc 24300 135528448 = 14763027 := boundaryP primeListT5 boundary516 ok516

theorem boundary518 : Fc 24300 135790592 = 14789875 := boundaryP primeListT5 boundary517 ok517

theorem boundary519 : Fc 24300 136052736 = 14816904 := boundaryP primeListT5 boundary518 ok518

theorem boundary520 : Fc 24300 136314880 = 14844065 := boundaryP primeListT5 boundary519 ok519

theorem boundary521 : Fc 24300 136577024 = 14870933 := boundaryP primeListT5 boundary520 ok520

theorem boundary522 : Fc 24300 136839168 = 14897896 := boundaryP primeListT5 boundary521 ok521

theorem boundary523 : Fc 24300 137101312 = 14925007 := boundaryP primeListT5 boundary522 ok522

theorem boundary524 : Fc 24300 137363456 = 14952116 := boundaryP primeListT5 boundary523 ok523

theorem boundary525 : Fc 24300 137625600 = 14979037 := boundaryP primeListT5 boundary524 ok524

theorem boundary526 : Fc 24300 137887744 = 15006102 := boundaryP primeListT5 boundary525 ok525

theorem boundary527 : Fc 24300 138149888 = 15032991 := boundaryP primeListT5 boundary526 ok526

theorem boundary528 : Fc 24300 138412032 = 15060051 := boundaryP primeListT5 boundary527 ok527

theorem boundary529 : Fc 24300 138674176 = 15086968 := boundaryP primeListT5 boundary528 ok528

theorem boundary530 : Fc 24300 138936320 = 15114084 := boundaryP primeListT5 boundary529 ok529

theorem boundary531 : Fc 24300 139198464 = 15141005 := boundaryP primeListT5 boundary530 ok530

theorem boundary532 : Fc 24300 139460608 = 15167796 := boundaryP primeListT5 boundary531 ok531

theorem boundary533 : Fc 24300 139722752 = 15194758 := boundaryP primeListT5 boundary532 ok532

theorem boundary534 : Fc 24300 139984896 = 15221804 := boundaryP primeListT5 boundary533 ok533

theorem boundary535 : Fc 24300 140247040 = 15248801 := boundaryP primeListT5 boundary534 ok534

theorem boundary536 : Fc 24300 140509184 = 15275711 := boundaryP primeListT5 boundary535 ok535

theorem boundary537 : Fc 24300 140771328 = 15302753 := boundaryP primeListT5 boundary536 ok536

theorem boundary538 : Fc 24300 141033472 = 15329679 := boundaryP primeListT5 boundary537 ok537

theorem boundary539 : Fc 24300 141295616 = 15356626 := boundaryP primeListT5 boundary538 ok538

theorem boundary540 : Fc 24300 141557760 = 15383519 := boundaryP primeListT5 boundary539 ok539

theorem boundary541 : Fc 24300 141819904 = 15410478 := boundaryP primeListT5 boundary540 ok540

theorem boundary542 : Fc 24300 142082048 = 15437386 := boundaryP primeListT5 boundary541 ok541

theorem boundary543 : Fc 24300 142344192 = 15464200 := boundaryP primeListT5 boundary542 ok542

theorem boundary544 : Fc 24300 142606336 = 15490968 := boundaryP primeListT5 boundary543 ok543

theorem boundary545 : Fc 24300 142868480 = 15517959 := boundaryP primeListT5 boundary544 ok544

theorem boundary546 : Fc 24300 143130624 = 15544860 := boundaryP primeListT5 boundary545 ok545

theorem boundary547 : Fc 24300 143392768 = 15571682 := boundaryP primeListT5 boundary546 ok546

theorem boundary548 : Fc 24300 143654912 = 15598749 := boundaryP primeListT5 boundary547 ok547

theorem boundary549 : Fc 24300 143917056 = 15625629 := boundaryP primeListT5 boundary548 ok548

theorem boundary550 : Fc 24300 144179200 = 15652479 := boundaryP primeListT5 boundary549 ok549

theorem boundary551 : Fc 24300 144441344 = 15679546 := boundaryP primeListT5 boundary550 ok550

theorem boundary552 : Fc 24300 144703488 = 15706379 := boundaryP primeListT5 boundary551 ok551

theorem boundary553 : Fc 24300 144965632 = 15733428 := boundaryP primeListT5 boundary552 ok552

theorem boundary554 : Fc 24300 145227776 = 15760173 := boundaryP primeListT5 boundary553 ok553

theorem boundary555 : Fc 24300 145489920 = 15787082 := boundaryP primeListT5 boundary554 ok554

theorem boundary556 : Fc 24300 145752064 = 15813981 := boundaryP primeListT5 boundary555 ok555

theorem boundary557 : Fc 24300 146014208 = 15840994 := boundaryP primeListT5 boundary556 ok556

theorem boundary558 : Fc 24300 146276352 = 15867920 := boundaryP primeListT5 boundary557 ok557

theorem boundary559 : Fc 24300 146538496 = 15894808 := boundaryP primeListT5 boundary558 ok558

theorem boundary560 : Fc 24300 146800640 = 15921639 := boundaryP primeListT5 boundary559 ok559

theorem boundary561 : Fc 24300 147062784 = 15948593 := boundaryP primeListT5 boundary560 ok560

theorem boundary562 : Fc 24300 147324928 = 15975552 := boundaryP primeListT5 boundary561 ok561

theorem boundary563 : Fc 24300 147587072 = 16002324 := boundaryP primeListT5 boundary562 ok562

theorem boundary564 : Fc 24300 147849216 = 16029171 := boundaryP primeListT5 boundary563 ok563

theorem boundary565 : Fc 24300 148111360 = 16056072 := boundaryP primeListT5 boundary564 ok564

theorem boundary566 : Fc 24300 148373504 = 16082984 := boundaryP primeListT5 boundary565 ok565

theorem boundary567 : Fc 24300 148635648 = 16109873 := boundaryP primeListT5 boundary566 ok566

theorem boundary568 : Fc 24300 148897792 = 16136686 := boundaryP primeListT5 boundary567 ok567

theorem boundary569 : Fc 24300 149159936 = 16163559 := boundaryP primeListT5 boundary568 ok568

theorem boundary570 : Fc 24300 149422080 = 16190346 := boundaryP primeListT5 boundary569 ok569

theorem boundary571 : Fc 24300 149684224 = 16217184 := boundaryP primeListT5 boundary570 ok570

theorem boundary572 : Fc 24300 149946368 = 16244147 := boundaryP primeListT5 boundary571 ok571

theorem boundary573 : Fc 24300 150208512 = 16271011 := boundaryP primeListT5 boundary572 ok572

theorem boundary574 : Fc 24300 150470656 = 16297965 := boundaryP primeListT5 boundary573 ok573

theorem boundary575 : Fc 24300 150732800 = 16324833 := boundaryP primeListT5 boundary574 ok574

theorem boundary576 : Fc 24300 150994944 = 16351676 := boundaryP primeListT5 boundary575 ok575

theorem boundary577 : Fc 24300 151257088 = 16378467 := boundaryP primeListT5 boundary576 ok576

theorem boundary578 : Fc 24300 151519232 = 16405266 := boundaryP primeListT5 boundary577 ok577

theorem boundary579 : Fc 24300 151781376 = 16432099 := boundaryP primeListT5 boundary578 ok578

theorem boundary580 : Fc 24300 152043520 = 16458763 := boundaryP primeListT5 boundary579 ok579

theorem boundary581 : Fc 24300 152305664 = 16485733 := boundaryP primeListT5 boundary580 ok580

theorem boundary582 : Fc 24300 152567808 = 16512672 := boundaryP primeListT5 boundary581 ok581

theorem boundary583 : Fc 24300 152829952 = 16539488 := boundaryP primeListT5 boundary582 ok582

theorem boundary584 : Fc 24300 153092096 = 16566346 := boundaryP primeListT5 boundary583 ok583

theorem boundary585 : Fc 24300 153354240 = 16593149 := boundaryP primeListT5 boundary584 ok584

theorem boundary586 : Fc 24300 153616384 = 16620056 := boundaryP primeListT5 boundary585 ok585

theorem boundary587 : Fc 24300 153878528 = 16646827 := boundaryP primeListT5 boundary586 ok586

theorem boundary588 : Fc 24300 154140672 = 16673813 := boundaryP primeListT5 boundary587 ok587

theorem boundary589 : Fc 24300 154402816 = 16700723 := boundaryP primeListT5 boundary588 ok588

theorem boundary590 : Fc 24300 154664960 = 16727524 := boundaryP primeListT5 boundary589 ok589

theorem boundary591 : Fc 24300 154927104 = 16754396 := boundaryP primeListT5 boundary590 ok590

theorem boundary592 : Fc 24300 155189248 = 16781171 := boundaryP primeListT5 boundary591 ok591

theorem boundary593 : Fc 24300 155451392 = 16807906 := boundaryP primeListT5 boundary592 ok592

theorem boundary594 : Fc 24300 155713536 = 16834639 := boundaryP primeListT5 boundary593 ok593

theorem boundary595 : Fc 24300 155975680 = 16861449 := boundaryP primeListT5 boundary594 ok594

theorem boundary596 : Fc 24300 156237824 = 16888347 := boundaryP primeListT5 boundary595 ok595

theorem boundary597 : Fc 24300 156499968 = 16915179 := boundaryP primeListT5 boundary596 ok596

theorem boundary598 : Fc 24300 156762112 = 16941909 := boundaryP primeListT5 boundary597 ok597

theorem boundary599 : Fc 24300 157024256 = 16968758 := boundaryP primeListT5 boundary598 ok598

theorem boundary600 : Fc 24300 157286400 = 16995587 := boundaryP primeListT5 boundary599 ok599

theorem boundary601 : Fc 24300 157548544 = 17022268 := boundaryP primeListT5 boundary600 ok600

theorem boundary602 : Fc 24300 157810688 = 17049090 := boundaryP primeListT5 boundary601 ok601

theorem boundary603 : Fc 24300 158072832 = 17075838 := boundaryP primeListT5 boundary602 ok602

theorem boundary604 : Fc 24300 158334976 = 17102627 := boundaryP primeListT5 boundary603 ok603

theorem boundary605 : Fc 24300 158597120 = 17129408 := boundaryP primeListT5 boundary604 ok604

theorem boundary606 : Fc 24300 158859264 = 17156188 := boundaryP primeListT5 boundary605 ok605

theorem boundary607 : Fc 24300 159121408 = 17183006 := boundaryP primeListT5 boundary606 ok606

theorem boundary608 : Fc 24300 159383552 = 17209665 := boundaryP primeListT5 boundary607 ok607

theorem boundary609 : Fc 24300 159645696 = 17236328 := boundaryP primeListT5 boundary608 ok608

theorem boundary610 : Fc 24300 159907840 = 17263095 := boundaryP primeListT5 boundary609 ok609

theorem boundary611 : Fc 24300 160169984 = 17289833 := boundaryP primeListT5 boundary610 ok610

theorem boundary612 : Fc 24300 160432128 = 17316732 := boundaryP primeListT5 boundary611 ok611

theorem boundary613 : Fc 24300 160694272 = 17343441 := boundaryP primeListT5 boundary612 ok612

theorem boundary614 : Fc 24300 160956416 = 17370083 := boundaryP primeListT5 boundary613 ok613

theorem boundary615 : Fc 24300 161218560 = 17396841 := boundaryP primeListT5 boundary614 ok614

theorem boundary616 : Fc 24300 161480704 = 17423613 := boundaryP primeListT5 boundary615 ok615

theorem boundary617 : Fc 24300 161742848 = 17450335 := boundaryP primeListT5 boundary616 ok616

theorem boundary618 : Fc 24300 162004992 = 17477232 := boundaryP primeListT6 boundary617 ok617

theorem boundary619 : Fc 24300 162267136 = 17503827 := boundaryP primeListT6 boundary618 ok618

theorem boundary620 : Fc 24300 162529280 = 17530664 := boundaryP primeListT6 boundary619 ok619

theorem boundary621 : Fc 24300 162791424 = 17557430 := boundaryP primeListT6 boundary620 ok620

theorem boundary622 : Fc 24300 163053568 = 17584186 := boundaryP primeListT6 boundary621 ok621

theorem boundary623 : Fc 24300 163315712 = 17611018 := boundaryP primeListT6 boundary622 ok622

theorem boundary624 : Fc 24300 163577856 = 17637668 := boundaryP primeListT6 boundary623 ok623

theorem boundary625 : Fc 24300 163840000 = 17664412 := boundaryP primeListT6 boundary624 ok624

theorem boundary626 : Fc 24300 164102144 = 17691199 := boundaryP primeListT6 boundary625 ok625

theorem boundary627 : Fc 24300 164364288 = 17717837 := boundaryP primeListT6 boundary626 ok626

theorem boundary628 : Fc 24300 164626432 = 17744541 := boundaryP primeListT6 boundary627 ok627

theorem boundary629 : Fc 24300 164888576 = 17771445 := boundaryP primeListT6 boundary628 ok628

theorem boundary630 : Fc 24300 165150720 = 17797996 := boundaryP primeListT6 boundary629 ok629

theorem boundary631 : Fc 24300 165412864 = 17824650 := boundaryP primeListT6 boundary630 ok630

theorem boundary632 : Fc 24300 165675008 = 17851423 := boundaryP primeListT6 boundary631 ok631

theorem boundary633 : Fc 24300 165937152 = 17878117 := boundaryP primeListT6 boundary632 ok632

theorem boundary634 : Fc 24300 166199296 = 17904748 := boundaryP primeListT6 boundary633 ok633

theorem boundary635 : Fc 24300 166461440 = 17931666 := boundaryP primeListT6 boundary634 ok634

theorem boundary636 : Fc 24300 166723584 = 17958262 := boundaryP primeListT6 boundary635 ok635

theorem boundary637 : Fc 24300 166985728 = 17984992 := boundaryP primeListT6 boundary636 ok636

theorem boundary638 : Fc 24300 167247872 = 18011657 := boundaryP primeListT6 boundary637 ok637

theorem boundary639 : Fc 24300 167510016 = 18038478 := boundaryP primeListT6 boundary638 ok638

theorem boundary640 : Fc 24300 167772160 = 18065229 := boundaryP primeListT6 boundary639 ok639

theorem boundary641 : Fc 24300 168034304 = 18091792 := boundaryP primeListT6 boundary640 ok640

theorem boundary642 : Fc 24300 168296448 = 18118527 := boundaryP primeListT6 boundary641 ok641

theorem boundary643 : Fc 24300 168558592 = 18145171 := boundaryP primeListT6 boundary642 ok642

theorem boundary644 : Fc 24300 168820736 = 18171935 := boundaryP primeListT6 boundary643 ok643

theorem boundary645 : Fc 24300 169082880 = 18198524 := boundaryP primeListT6 boundary644 ok644

theorem boundary646 : Fc 24300 169345024 = 18225169 := boundaryP primeListT6 boundary645 ok645

theorem boundary647 : Fc 24300 169607168 = 18251992 := boundaryP primeListT6 boundary646 ok646

theorem boundary648 : Fc 24300 169869312 = 18278633 := boundaryP primeListT6 boundary647 ok647

theorem boundary649 : Fc 24300 170131456 = 18305400 := boundaryP primeListT6 boundary648 ok648

theorem boundary650 : Fc 24300 170393600 = 18332159 := boundaryP primeListT6 boundary649 ok649

theorem boundary651 : Fc 24300 170655744 = 18358781 := boundaryP primeListT6 boundary650 ok650

theorem boundary652 : Fc 24300 170917888 = 18385578 := boundaryP primeListT6 boundary651 ok651

theorem boundary653 : Fc 24300 171180032 = 18412272 := boundaryP primeListT6 boundary652 ok652

theorem boundary654 : Fc 24300 171442176 = 18438824 := boundaryP primeListT6 boundary653 ok653

theorem boundary655 : Fc 24300 171704320 = 18465508 := boundaryP primeListT6 boundary654 ok654

theorem boundary656 : Fc 24300 171966464 = 18492283 := boundaryP primeListT6 boundary655 ok655

theorem boundary657 : Fc 24300 172228608 = 18519085 := boundaryP primeListT6 boundary656 ok656

theorem boundary658 : Fc 24300 172490752 = 18545676 := boundaryP primeListT6 boundary657 ok657

theorem boundary659 : Fc 24300 172752896 = 18572239 := boundaryP primeListT6 boundary658 ok658

theorem boundary660 : Fc 24300 173015040 = 18598986 := boundaryP primeListT6 boundary659 ok659

theorem boundary661 : Fc 24300 173277184 = 18625682 := boundaryP primeListT6 boundary660 ok660

theorem boundary662 : Fc 24300 173539328 = 18652289 := boundaryP primeListT6 boundary661 ok661

theorem boundary663 : Fc 24300 173801472 = 18678884 := boundaryP primeListT6 boundary662 ok662

theorem boundary664 : Fc 24300 174063616 = 18705448 := boundaryP primeListT6 boundary663 ok663

theorem boundary665 : Fc 24300 174325760 = 18732002 := boundaryP primeListT6 boundary664 ok664

theorem boundary666 : Fc 24300 174587904 = 18758719 := boundaryP primeListT6 boundary665 ok665

theorem boundary667 : Fc 24300 174850048 = 18785478 := boundaryP primeListT6 boundary666 ok666

theorem boundary668 : Fc 24300 175112192 = 18812233 := boundaryP primeListT6 boundary667 ok667

theorem boundary669 : Fc 24300 175374336 = 18838813 := boundaryP primeListT6 boundary668 ok668

theorem boundary670 : Fc 24300 175636480 = 18865519 := boundaryP primeListT6 boundary669 ok669

theorem boundary671 : Fc 24300 175898624 = 18892045 := boundaryP primeListT6 boundary670 ok670

theorem boundary672 : Fc 24300 176160768 = 18918608 := boundaryP primeListT6 boundary671 ok671

theorem boundary673 : Fc 24300 176422912 = 18945365 := boundaryP primeListT6 boundary672 ok672

theorem boundary674 : Fc 24300 176685056 = 18971999 := boundaryP primeListT6 boundary673 ok673

theorem boundary675 : Fc 24300 176947200 = 18998630 := boundaryP primeListT6 boundary674 ok674

theorem boundary676 : Fc 24300 177209344 = 19025325 := boundaryP primeListT6 boundary675 ok675

theorem boundary677 : Fc 24300 177471488 = 19051906 := boundaryP primeListT6 boundary676 ok676

theorem boundary678 : Fc 24300 177733632 = 19078586 := boundaryP primeListT6 boundary677 ok677

theorem boundary679 : Fc 24300 177995776 = 19105180 := boundaryP primeListT6 boundary678 ok678

theorem boundary680 : Fc 24300 178257920 = 19131813 := boundaryP primeListT6 boundary679 ok679

theorem boundary681 : Fc 24300 178520064 = 19158382 := boundaryP primeListT6 boundary680 ok680

theorem boundary682 : Fc 24300 178782208 = 19185006 := boundaryP primeListT6 boundary681 ok681

theorem boundary683 : Fc 24300 179044352 = 19211650 := boundaryP primeListT6 boundary682 ok682

theorem boundary684 : Fc 24300 179306496 = 19238188 := boundaryP primeListT6 boundary683 ok683

theorem boundary685 : Fc 24300 179568640 = 19264916 := boundaryP primeListT6 boundary684 ok684

theorem boundary686 : Fc 24300 179830784 = 19291424 := boundaryP primeListT6 boundary685 ok685

theorem boundary687 : Fc 24300 180092928 = 19317848 := boundaryP primeListT6 boundary686 ok686

theorem boundary688 : Fc 24300 180355072 = 19344376 := boundaryP primeListT6 boundary687 ok687

theorem boundary689 : Fc 24300 180617216 = 19371041 := boundaryP primeListT6 boundary688 ok688

theorem boundary690 : Fc 24300 180879360 = 19397742 := boundaryP primeListT6 boundary689 ok689

theorem boundary691 : Fc 24300 181141504 = 19424327 := boundaryP primeListT6 boundary690 ok690

theorem boundary692 : Fc 24300 181403648 = 19450835 := boundaryP primeListT6 boundary691 ok691

theorem boundary693 : Fc 24300 181665792 = 19477611 := boundaryP primeListT6 boundary692 ok692

theorem boundary694 : Fc 24300 181927936 = 19504184 := boundaryP primeListT6 boundary693 ok693

theorem boundary695 : Fc 24300 182190080 = 19530750 := boundaryP primeListT6 boundary694 ok694

theorem boundary696 : Fc 24300 182452224 = 19557222 := boundaryP primeListT6 boundary695 ok695

theorem boundary697 : Fc 24300 182714368 = 19583953 := boundaryP primeListT6 boundary696 ok696

theorem boundary698 : Fc 24300 182976512 = 19610510 := boundaryP primeListT6 boundary697 ok697

theorem boundary699 : Fc 24300 183238656 = 19637224 := boundaryP primeListT6 boundary698 ok698

theorem boundary700 : Fc 24300 183500800 = 19663820 := boundaryP primeListT6 boundary699 ok699

theorem boundary701 : Fc 24300 183762944 = 19690429 := boundaryP primeListT6 boundary700 ok700

theorem boundary702 : Fc 24300 184025088 = 19717026 := boundaryP primeListT6 boundary701 ok701

theorem boundary703 : Fc 24300 184287232 = 19743496 := boundaryP primeListT6 boundary702 ok702

theorem boundary704 : Fc 24300 184549376 = 19770047 := boundaryP primeListT6 boundary703 ok703

theorem boundary705 : Fc 24300 184811520 = 19796553 := boundaryP primeListT6 boundary704 ok704

theorem boundary706 : Fc 24300 185073664 = 19823119 := boundaryP primeListT6 boundary705 ok705

theorem boundary707 : Fc 24300 185335808 = 19849665 := boundaryP primeListT6 boundary706 ok706

theorem boundary708 : Fc 24300 185597952 = 19876138 := boundaryP primeListT6 boundary707 ok707

theorem boundary709 : Fc 24300 185860096 = 19902633 := boundaryP primeListT6 boundary708 ok708

theorem boundary710 : Fc 24300 186122240 = 19929314 := boundaryP primeListT6 boundary709 ok709

theorem boundary711 : Fc 24300 186384384 = 19955787 := boundaryP primeListT6 boundary710 ok710

theorem boundary712 : Fc 24300 186646528 = 19982301 := boundaryP primeListT6 boundary711 ok711

theorem boundary713 : Fc 24300 186908672 = 20008984 := boundaryP primeListT6 boundary712 ok712

theorem boundary714 : Fc 24300 187170816 = 20035491 := boundaryP primeListT6 boundary713 ok713

theorem boundary715 : Fc 24300 187432960 = 20062206 := boundaryP primeListT6 boundary714 ok714

theorem boundary716 : Fc 24300 187695104 = 20088877 := boundaryP primeListT6 boundary715 ok715

theorem boundary717 : Fc 24300 187957248 = 20115456 := boundaryP primeListT6 boundary716 ok716

theorem boundary718 : Fc 24300 188219392 = 20142008 := boundaryP primeListT6 boundary717 ok717

theorem boundary719 : Fc 24300 188481536 = 20168673 := boundaryP primeListT6 boundary718 ok718

theorem boundary720 : Fc 24300 188743680 = 20195204 := boundaryP primeListT6 boundary719 ok719

theorem boundary721 : Fc 24300 189005824 = 20221912 := boundaryP primeListT6 boundary720 ok720

theorem boundary722 : Fc 24300 189267968 = 20248588 := boundaryP primeListT6 boundary721 ok721

theorem boundary723 : Fc 24300 189530112 = 20275092 := boundaryP primeListT6 boundary722 ok722

theorem boundary724 : Fc 24300 189792256 = 20301616 := boundaryP primeListT6 boundary723 ok723

theorem boundary725 : Fc 24300 190054400 = 20328207 := boundaryP primeListT6 boundary724 ok724

theorem boundary726 : Fc 24300 190316544 = 20354865 := boundaryP primeListT6 boundary725 ok725

theorem boundary727 : Fc 24300 190578688 = 20381432 := boundaryP primeListT6 boundary726 ok726

theorem boundary728 : Fc 24300 190840832 = 20407978 := boundaryP primeListT6 boundary727 ok727

theorem boundary729 : Fc 24300 191102976 = 20434415 := boundaryP primeListT6 boundary728 ok728

theorem boundary730 : Fc 24300 191365120 = 20461021 := boundaryP primeListT6 boundary729 ok729

theorem boundary731 : Fc 24300 191627264 = 20487570 := boundaryP primeListT6 boundary730 ok730

theorem boundary732 : Fc 24300 191889408 = 20514070 := boundaryP primeListT6 boundary731 ok731

theorem boundary733 : Fc 24300 192151552 = 20540582 := boundaryP primeListT6 boundary732 ok732

theorem boundary734 : Fc 24300 192413696 = 20567029 := boundaryP primeListT6 boundary733 ok733

theorem boundary735 : Fc 24300 192675840 = 20593526 := boundaryP primeListT6 boundary734 ok734

theorem boundary736 : Fc 24300 192937984 = 20619987 := boundaryP primeListT6 boundary735 ok735

theorem boundary737 : Fc 24300 193200128 = 20646421 := boundaryP primeListT6 boundary736 ok736

theorem boundary738 : Fc 24300 193462272 = 20672956 := boundaryP primeListT6 boundary737 ok737

theorem boundary739 : Fc 24300 193724416 = 20699560 := boundaryP primeListT6 boundary738 ok738

theorem boundary740 : Fc 24300 193986560 = 20726104 := boundaryP primeListT6 boundary739 ok739

theorem boundary741 : Fc 24300 194248704 = 20752621 := boundaryP primeListT6 boundary740 ok740

theorem boundary742 : Fc 24300 194510848 = 20779048 := boundaryP primeListT6 boundary741 ok741

theorem boundary743 : Fc 24300 194772992 = 20805608 := boundaryP primeListT6 boundary742 ok742

theorem boundary744 : Fc 24300 195035136 = 20832014 := boundaryP primeListT6 boundary743 ok743

theorem boundary745 : Fc 24300 195297280 = 20858397 := boundaryP primeListT6 boundary744 ok744

theorem boundary746 : Fc 24300 195559424 = 20884907 := boundaryP primeListT6 boundary745 ok745

theorem boundary747 : Fc 24300 195821568 = 20911423 := boundaryP primeListT6 boundary746 ok746

theorem boundary748 : Fc 24300 196083712 = 20938029 := boundaryP primeListT6 boundary747 ok747

theorem boundary749 : Fc 24300 196345856 = 20964606 := boundaryP primeListT6 boundary748 ok748

theorem boundary750 : Fc 24300 196608000 = 20990918 := boundaryP primeListT6 boundary749 ok749

theorem boundary751 : Fc 24300 196870144 = 21017369 := boundaryP primeListT6 boundary750 ok750

theorem boundary752 : Fc 24300 197132288 = 21043955 := boundaryP primeListT6 boundary751 ok751

theorem boundary753 : Fc 24300 197394432 = 21070317 := boundaryP primeListT6 boundary752 ok752

theorem boundary754 : Fc 24300 197656576 = 21097029 := boundaryP primeListT6 boundary753 ok753

theorem boundary755 : Fc 24300 197918720 = 21123399 := boundaryP primeListT6 boundary754 ok754

theorem boundary756 : Fc 24300 198180864 = 21149704 := boundaryP primeListT6 boundary755 ok755

theorem boundary757 : Fc 24300 198443008 = 21176196 := boundaryP primeListT6 boundary756 ok756

theorem boundary758 : Fc 24300 198705152 = 21202685 := boundaryP primeListT6 boundary757 ok757

theorem boundary759 : Fc 24300 198967296 = 21229275 := boundaryP primeListT6 boundary758 ok758

theorem boundary760 : Fc 24300 199229440 = 21255759 := boundaryP primeListT6 boundary759 ok759

theorem boundary761 : Fc 24300 199491584 = 21282092 := boundaryP primeListT6 boundary760 ok760

theorem boundary762 : Fc 24300 199753728 = 21308551 := boundaryP primeListT6 boundary761 ok761

theorem boundary763 : Fc 24300 200015872 = 21335228 := boundaryP primeListT6 boundary762 ok762

theorem boundary764 : Fc 24300 200278016 = 21361600 := boundaryP primeListT6 boundary763 ok763

theorem boundary765 : Fc 24300 200540160 = 21388050 := boundaryP primeListT6 boundary764 ok764

theorem boundary766 : Fc 24300 200802304 = 21414453 := boundaryP primeListT6 boundary765 ok765

theorem boundary767 : Fc 24300 201064448 = 21441017 := boundaryP primeListT6 boundary766 ok766

theorem boundary768 : Fc 24300 201326592 = 21467426 := boundaryP primeListT6 boundary767 ok767

theorem boundary769 : Fc 24300 201588736 = 21493896 := boundaryP primeListT6 boundary768 ok768

theorem boundary770 : Fc 24300 201850880 = 21520424 := boundaryP primeListT6 boundary769 ok769

theorem boundary771 : Fc 24300 202113024 = 21546883 := boundaryP primeListT6 boundary770 ok770

theorem boundary772 : Fc 24300 202375168 = 21573273 := boundaryP primeListT6 boundary771 ok771

theorem boundary773 : Fc 24300 202637312 = 21599774 := boundaryP primeListT6 boundary772 ok772

theorem boundary774 : Fc 24300 202899456 = 21626217 := boundaryP primeListT6 boundary773 ok773

theorem boundary775 : Fc 24300 203161600 = 21652823 := boundaryP primeListT6 boundary774 ok774

theorem boundary776 : Fc 24300 203423744 = 21679098 := boundaryP primeListT6 boundary775 ok775

theorem boundary777 : Fc 24300 203685888 = 21705628 := boundaryP primeListT6 boundary776 ok776

theorem boundary778 : Fc 24300 203948032 = 21732019 := boundaryP primeListT6 boundary777 ok777

theorem boundary779 : Fc 24300 204210176 = 21758413 := boundaryP primeListT6 boundary778 ok778

theorem boundary780 : Fc 24300 204472320 = 21784865 := boundaryP primeListT6 boundary779 ok779

theorem boundary781 : Fc 24300 204734464 = 21811162 := boundaryP primeListT6 boundary780 ok780

theorem boundary782 : Fc 24300 204996608 = 21837682 := boundaryP primeListT6 boundary781 ok781

theorem boundary783 : Fc 24300 205258752 = 21864088 := boundaryP primeListT6 boundary782 ok782

theorem boundary784 : Fc 24300 205520896 = 21890594 := boundaryP primeListT6 boundary783 ok783

theorem boundary785 : Fc 24300 205783040 = 21917026 := boundaryP primeListT6 boundary784 ok784

theorem boundary786 : Fc 24300 206045184 = 21943453 := boundaryP primeListT6 boundary785 ok785

theorem boundary787 : Fc 24300 206307328 = 21969802 := boundaryP primeListT6 boundary786 ok786

theorem boundary788 : Fc 24300 206569472 = 21996316 := boundaryP primeListT6 boundary787 ok787

theorem boundary789 : Fc 24300 206831616 = 22022713 := boundaryP primeListT6 boundary788 ok788

theorem boundary790 : Fc 24300 207093760 = 22049184 := boundaryP primeListT6 boundary789 ok789

theorem boundary791 : Fc 24300 207355904 = 22075631 := boundaryP primeListT6 boundary790 ok790

theorem boundary792 : Fc 24300 207618048 = 22102082 := boundaryP primeListT6 boundary791 ok791

theorem boundary793 : Fc 24300 207880192 = 22128429 := boundaryP primeListT6 boundary792 ok792

theorem boundary794 : Fc 24300 208142336 = 22154850 := boundaryP primeListT6 boundary793 ok793

theorem boundary795 : Fc 24300 208404480 = 22181336 := boundaryP primeListT6 boundary794 ok794

theorem boundary796 : Fc 24300 208666624 = 22207802 := boundaryP primeListT6 boundary795 ok795

theorem boundary797 : Fc 24300 208928768 = 22234182 := boundaryP primeListT6 boundary796 ok796

theorem boundary798 : Fc 24300 209190912 = 22260547 := boundaryP primeListT6 boundary797 ok797

theorem boundary799 : Fc 24300 209453056 = 22286934 := boundaryP primeListT6 boundary798 ok798

theorem boundary800 : Fc 24300 209715200 = 22313219 := boundaryP primeListT6 boundary799 ok799

theorem boundary801 : Fc 24300 209977344 = 22339562 := boundaryP primeListT6 boundary800 ok800

theorem boundary802 : Fc 24300 210239488 = 22365878 := boundaryP primeListT6 boundary801 ok801

theorem boundary803 : Fc 24300 210501632 = 22392343 := boundaryP primeListT6 boundary802 ok802

theorem boundary804 : Fc 24300 210763776 = 22418755 := boundaryP primeListT6 boundary803 ok803

theorem boundary805 : Fc 24300 211025920 = 22445265 := boundaryP primeListT6 boundary804 ok804

theorem boundary806 : Fc 24300 211288064 = 22471575 := boundaryP primeListT6 boundary805 ok805

theorem boundary807 : Fc 24300 211550208 = 22497992 := boundaryP primeListT6 boundary806 ok806

theorem boundary808 : Fc 24300 211812352 = 22524466 := boundaryP primeListT6 boundary807 ok807

theorem boundary809 : Fc 24300 212074496 = 22550755 := boundaryP primeListT6 boundary808 ok808

theorem boundary810 : Fc 24300 212336640 = 22577374 := boundaryP primeListT6 boundary809 ok809

theorem boundary811 : Fc 24300 212598784 = 22603762 := boundaryP primeListT6 boundary810 ok810

theorem boundary812 : Fc 24300 212860928 = 22630259 := boundaryP primeListT6 boundary811 ok811

theorem boundary813 : Fc 24300 213123072 = 22656631 := boundaryP primeListT6 boundary812 ok812

theorem boundary814 : Fc 24300 213385216 = 22682941 := boundaryP primeListT6 boundary813 ok813

theorem boundary815 : Fc 24300 213647360 = 22709218 := boundaryP primeListT6 boundary814 ok814

theorem boundary816 : Fc 24300 213909504 = 22735639 := boundaryP primeListT6 boundary815 ok815

theorem boundary817 : Fc 24300 214171648 = 22762061 := boundaryP primeListT6 boundary816 ok816

theorem boundary818 : Fc 24300 214433792 = 22788451 := boundaryP primeListT6 boundary817 ok817

theorem boundary819 : Fc 24300 214695936 = 22814721 := boundaryP primeListT6 boundary818 ok818

theorem boundary820 : Fc 24300 214958080 = 22841114 := boundaryP primeListT6 boundary819 ok819

theorem boundary821 : Fc 24300 215220224 = 22867487 := boundaryP primeListT6 boundary820 ok820

theorem boundary822 : Fc 24300 215482368 = 22893889 := boundaryP primeListT6 boundary821 ok821

theorem boundary823 : Fc 24300 215744512 = 22920203 := boundaryP primeListT6 boundary822 ok822

theorem boundary824 : Fc 24300 216006656 = 22946554 := boundaryP primeListT6 boundary823 ok823

theorem boundary825 : Fc 24300 216268800 = 22972863 := boundaryP primeListT6 boundary824 ok824

theorem boundary826 : Fc 24300 216530944 = 22999192 := boundaryP primeListT6 boundary825 ok825

theorem boundary827 : Fc 24300 216793088 = 23025416 := boundaryP primeListT6 boundary826 ok826

theorem boundary828 : Fc 24300 217055232 = 23051836 := boundaryP primeListT6 boundary827 ok827

theorem boundary829 : Fc 24300 217317376 = 23078404 := boundaryP primeListT6 boundary828 ok828

theorem boundary830 : Fc 24300 217579520 = 23104650 := boundaryP primeListT6 boundary829 ok829

theorem boundary831 : Fc 24300 217841664 = 23130999 := boundaryP primeListT6 boundary830 ok830

theorem boundary832 : Fc 24300 218103808 = 23157260 := boundaryP primeListT6 boundary831 ok831

theorem boundary833 : Fc 24300 218365952 = 23183695 := boundaryP primeListT6 boundary832 ok832

theorem boundary834 : Fc 24300 218628096 = 23209990 := boundaryP primeListT6 boundary833 ok833

theorem boundary835 : Fc 24300 218890240 = 23236439 := boundaryP primeListT6 boundary834 ok834

theorem boundary836 : Fc 24300 219152384 = 23262688 := boundaryP primeListT6 boundary835 ok835

theorem boundary837 : Fc 24300 219414528 = 23289138 := boundaryP primeListT6 boundary836 ok836

theorem boundary838 : Fc 24300 219676672 = 23315418 := boundaryP primeListT6 boundary837 ok837

theorem boundary839 : Fc 24300 219938816 = 23341822 := boundaryP primeListT6 boundary838 ok838

theorem boundary840 : Fc 24300 220200960 = 23368047 := boundaryP primeListT6 boundary839 ok839

theorem boundary841 : Fc 24300 220463104 = 23394555 := boundaryP primeListT6 boundary840 ok840

theorem boundary842 : Fc 24300 220725248 = 23420928 := boundary boundary841 ok841

theorem boundary843 : Fc 24300 220987392 = 23447230 := boundary boundary842 ok842

theorem boundary844 : Fc 24300 221249536 = 23473616 := boundary boundary843 ok843

theorem boundary845 : Fc 24300 221511680 = 23500102 := boundary boundary844 ok844

theorem boundary846 : Fc 24300 221773824 = 23526522 := boundary boundary845 ok845

theorem boundary847 : Fc 24300 222035968 = 23552702 := boundary boundary846 ok846

theorem boundary848 : Fc 24300 222298112 = 23579070 := boundary boundary847 ok847

theorem boundary849 : Fc 24300 222560256 = 23605352 := boundary boundary848 ok848

theorem boundary850 : Fc 24300 222822400 = 23631609 := boundary boundary849 ok849

theorem boundary851 : Fc 24300 223084544 = 23657915 := boundary boundary850 ok850

theorem boundary852 : Fc 24300 223346688 = 23684307 := boundary boundary851 ok851

theorem boundary853 : Fc 24300 223608832 = 23710525 := boundary boundary852 ok852

theorem boundary854 : Fc 24300 223870976 = 23737016 := boundary boundary853 ok853

theorem boundary855 : Fc 24300 224133120 = 23763327 := boundary boundary854 ok854

theorem boundary856 : Fc 24300 224395264 = 23789557 := boundary boundary855 ok855

theorem boundary857 : Fc 24300 224657408 = 23815892 := boundary boundary856 ok856

theorem boundary858 : Fc 24300 224919552 = 23842272 := boundary boundary857 ok857

theorem boundary859 : Fc 24300 225181696 = 23868430 := boundary boundary858 ok858

theorem boundary860 : Fc 24300 225443840 = 23894761 := boundary boundary859 ok859

theorem boundary861 : Fc 24300 225705984 = 23921162 := boundary boundary860 ok860

theorem boundary862 : Fc 24300 225968128 = 23947457 := boundary boundary861 ok861

theorem boundary863 : Fc 24300 226230272 = 23973741 := boundary boundary862 ok862

theorem boundary864 : Fc 24300 226492416 = 24000007 := boundary boundary863 ok863

theorem boundary865 : Fc 24300 226754560 = 24026276 := boundary boundary864 ok864

theorem boundary866 : Fc 24300 227016704 = 24052695 := boundary boundary865 ok865

theorem boundary867 : Fc 24300 227278848 = 24078927 := boundary boundary866 ok866

theorem boundary868 : Fc 24300 227540992 = 24105191 := boundary boundary867 ok867

theorem boundary869 : Fc 24300 227803136 = 24131580 := boundary boundary868 ok868

theorem boundary870 : Fc 24300 228065280 = 24157938 := boundary boundary869 ok869

theorem boundary871 : Fc 24300 228327424 = 24184416 := boundary boundary870 ok870

theorem boundary872 : Fc 24300 228589568 = 24210584 := boundary boundary871 ok871

theorem boundary873 : Fc 24300 228851712 = 24236814 := boundary boundary872 ok872

theorem boundary874 : Fc 24300 229113856 = 24263064 := boundary boundary873 ok873

theorem boundary875 : Fc 24300 229376000 = 24289322 := boundary boundary874 ok874

theorem boundary876 : Fc 24300 229638144 = 24315613 := boundary boundary875 ok875

theorem boundary877 : Fc 24300 229900288 = 24341876 := boundary boundary876 ok876

theorem boundary878 : Fc 24300 230162432 = 24368111 := boundary boundary877 ok877

theorem boundary879 : Fc 24300 230424576 = 24394424 := boundary boundary878 ok878

theorem boundary880 : Fc 24300 230686720 = 24420672 := boundary boundary879 ok879

theorem boundary881 : Fc 24300 230948864 = 24446934 := boundary boundary880 ok880

theorem boundary882 : Fc 24300 231211008 = 24473182 := boundary boundary881 ok881

theorem boundary883 : Fc 24300 231473152 = 24499588 := boundary boundary882 ok882

theorem boundary884 : Fc 24300 231735296 = 24525888 := boundary boundary883 ok883

theorem boundary885 : Fc 24300 231997440 = 24552253 := boundary boundary884 ok884

theorem boundary886 : Fc 24300 232259584 = 24578461 := boundary boundary885 ok885

theorem boundary887 : Fc 24300 232521728 = 24604715 := boundary boundary886 ok886

theorem boundary888 : Fc 24300 232783872 = 24630940 := boundary boundary887 ok887

theorem boundary889 : Fc 24300 233046016 = 24657283 := boundary boundary888 ok888

theorem boundary890 : Fc 24300 233308160 = 24683598 := boundary boundary889 ok889

theorem boundary891 : Fc 24300 233570304 = 24709838 := boundary boundary890 ok890

theorem boundary892 : Fc 24300 233832448 = 24736182 := boundary boundary891 ok891

theorem boundary893 : Fc 24300 234094592 = 24762461 := boundary boundary892 ok892

theorem boundary894 : Fc 24300 234356736 = 24788739 := boundary boundary893 ok893

theorem boundary895 : Fc 24300 234618880 = 24814889 := boundary boundary894 ok894

theorem boundary896 : Fc 24300 234881024 = 24841112 := boundary boundary895 ok895

theorem boundary897 : Fc 24300 235143168 = 24867430 := boundary boundary896 ok896

theorem boundary898 : Fc 24300 235405312 = 24893691 := boundary boundary897 ok897

theorem boundary899 : Fc 24300 235667456 = 24919973 := boundary boundary898 ok898

theorem boundary900 : Fc 24300 235929600 = 24946207 := boundary boundary899 ok899

theorem boundary901 : Fc 24300 236191744 = 24972427 := boundary boundary900 ok900

theorem boundary902 : Fc 24300 236453888 = 24998607 := boundary boundary901 ok901

theorem boundary903 : Fc 24300 236716032 = 25024865 := boundary boundary902 ok902

theorem boundary904 : Fc 24300 236978176 = 25050975 := boundary boundary903 ok903

theorem boundary905 : Fc 24300 237240320 = 25077195 := boundary boundary904 ok904

theorem boundary906 : Fc 24300 237502464 = 25103388 := boundary boundary905 ok905

theorem boundary907 : Fc 24300 237764608 = 25129480 := boundary boundary906 ok906

theorem boundary908 : Fc 24300 238026752 = 25155852 := boundary boundary907 ok907

theorem boundary909 : Fc 24300 238288896 = 25182110 := boundary boundary908 ok908

theorem boundary910 : Fc 24300 238551040 = 25208377 := boundary boundary909 ok909

theorem boundary911 : Fc 24300 238813184 = 25234641 := boundary boundary910 ok910

theorem boundary912 : Fc 24300 239075328 = 25261034 := boundary boundary911 ok911

theorem boundary913 : Fc 24300 239337472 = 25287207 := boundary boundary912 ok912

theorem boundary914 : Fc 24300 239599616 = 25313551 := boundary boundary913 ok913

theorem boundary915 : Fc 24300 239861760 = 25339888 := boundary boundary914 ok914

theorem boundary916 : Fc 24300 240123904 = 25366188 := boundary boundary915 ok915

theorem boundary917 : Fc 24300 240386048 = 25392289 := boundary boundary916 ok916

theorem boundary918 : Fc 24300 240648192 = 25418569 := boundary boundary917 ok917

theorem boundary919 : Fc 24300 240910336 = 25444753 := boundary boundary918 ok918

theorem boundary920 : Fc 24300 241172480 = 25470942 := boundary boundary919 ok919

theorem boundary921 : Fc 24300 241434624 = 25497122 := boundary boundary920 ok920

theorem boundary922 : Fc 24300 241696768 = 25523388 := boundary boundary921 ok921

theorem boundary923 : Fc 24300 241958912 = 25549554 := boundary boundary922 ok922

theorem boundary924 : Fc 24300 242221056 = 25575869 := boundary boundary923 ok923

theorem boundary925 : Fc 24300 242483200 = 25602027 := boundary boundary924 ok924

theorem boundary926 : Fc 24300 242745344 = 25628262 := boundary boundary925 ok925

theorem boundary927 : Fc 24300 243007488 = 25654529 := boundary boundary926 ok926

theorem boundary928 : Fc 24300 243269632 = 25680729 := boundary boundary927 ok927

theorem boundary929 : Fc 24300 243531776 = 25706832 := boundary boundary928 ok928

theorem boundary930 : Fc 24300 243793920 = 25733064 := boundary boundary929 ok929

theorem boundary931 : Fc 24300 244056064 = 25759273 := boundary boundary930 ok930

theorem boundary932 : Fc 24300 244318208 = 25785419 := boundary boundary931 ok931

theorem boundary933 : Fc 24300 244580352 = 25811591 := boundary boundary932 ok932

theorem boundary934 : Fc 24300 244842496 = 25837816 := boundary boundary933 ok933

theorem boundary935 : Fc 24300 245104640 = 25864161 := boundary boundary934 ok934

theorem boundary936 : Fc 24300 245366784 = 25890298 := boundary boundary935 ok935

theorem boundary937 : Fc 24300 245628928 = 25916526 := boundary boundary936 ok936

theorem boundary938 : Fc 24300 245891072 = 25942675 := boundary boundary937 ok937

theorem boundary939 : Fc 24300 246153216 = 25968937 := boundary boundary938 ok938

theorem boundary940 : Fc 24300 246415360 = 25995054 := boundary boundary939 ok939

theorem boundary941 : Fc 24300 246677504 = 26021206 := boundary boundary940 ok940

theorem boundary942 : Fc 24300 246939648 = 26047447 := boundary boundary941 ok941

theorem boundary943 : Fc 24300 247201792 = 26073615 := boundary boundary942 ok942

theorem boundary944 : Fc 24300 247463936 = 26099798 := boundary boundary943 ok943

theorem boundary945 : Fc 24300 247726080 = 26126116 := boundary boundary944 ok944

theorem boundary946 : Fc 24300 247988224 = 26152354 := boundary boundary945 ok945

theorem boundary947 : Fc 24300 248250368 = 26178507 := boundary boundary946 ok946

theorem boundary948 : Fc 24300 248512512 = 26204695 := boundary boundary947 ok947

theorem boundary949 : Fc 24300 248774656 = 26230957 := boundary boundary948 ok948

theorem boundary950 : Fc 24300 249036800 = 26257037 := boundary boundary949 ok949

theorem boundary951 : Fc 24300 249298944 = 26283302 := boundary boundary950 ok950

theorem boundary952 : Fc 24300 249561088 = 26309352 := boundary boundary951 ok951

theorem boundary953 : Fc 24300 249823232 = 26335581 := boundary boundary952 ok952

theorem boundary954 : Fc 24300 250085376 = 26361602 := boundary boundary953 ok953

theorem boundary955 : Fc 24300 250347520 = 26387880 := boundary boundary954 ok954

theorem boundary956 : Fc 24300 250609664 = 26413971 := boundary boundary955 ok955

theorem boundary957 : Fc 24300 250871808 = 26439928 := boundary boundary956 ok956

theorem boundary958 : Fc 24300 251133952 = 26466117 := boundary boundary957 ok957

theorem boundary959 : Fc 24300 251396096 = 26492212 := boundary boundary958 ok958

theorem boundary960 : Fc 24300 251658240 = 26518322 := boundary boundary959 ok959

theorem boundary961 : Fc 24300 251920384 = 26544602 := boundary boundary960 ok960

theorem boundary962 : Fc 24300 252182528 = 26570684 := boundary boundary961 ok961

theorem boundary963 : Fc 24300 252444672 = 26596786 := boundary boundary962 ok962

theorem boundary964 : Fc 24300 252706816 = 26622803 := boundary boundary963 ok963

theorem boundary965 : Fc 24300 252968960 = 26648991 := boundary boundary964 ok964

theorem boundary966 : Fc 24300 253231104 = 26675194 := boundary boundary965 ok965

theorem boundary967 : Fc 24300 253493248 = 26701385 := boundary boundary966 ok966

theorem boundary968 : Fc 24300 253755392 = 26727414 := boundary boundary967 ok967

theorem boundary969 : Fc 24300 254017536 = 26753589 := boundary boundary968 ok968

theorem boundary970 : Fc 24300 254279680 = 26779755 := boundary boundary969 ok969

theorem boundary971 : Fc 24300 254541824 = 26805908 := boundary boundary970 ok970

theorem boundary972 : Fc 24300 254803968 = 26832168 := boundary boundary971 ok971

theorem boundary973 : Fc 24300 255066112 = 26858140 := boundary boundary972 ok972

theorem boundary974 : Fc 24300 255328256 = 26884254 := boundary boundary973 ok973

theorem boundary975 : Fc 24300 255590400 = 26910169 := boundary boundary974 ok974

theorem boundary976 : Fc 24300 255852544 = 26936285 := boundary boundary975 ok975

theorem boundary977 : Fc 24300 256114688 = 26962521 := boundary boundary976 ok976

theorem boundary978 : Fc 24300 256376832 = 26988715 := boundary boundary977 ok977

theorem boundary979 : Fc 24300 256638976 = 27014811 := boundary boundary978 ok978

theorem boundary980 : Fc 24300 256901120 = 27040931 := boundary boundary979 ok979

theorem boundary981 : Fc 24300 257163264 = 27066944 := boundary boundary980 ok980

theorem boundary982 : Fc 24300 257425408 = 27093048 := boundary boundary981 ok981

theorem boundary983 : Fc 24300 257687552 = 27119153 := boundary boundary982 ok982

theorem boundary984 : Fc 24300 257949696 = 27145251 := boundary boundary983 ok983

theorem boundary985 : Fc 24300 258211840 = 27171499 := boundary boundary984 ok984

theorem boundary986 : Fc 24300 258473984 = 27197726 := boundary boundary985 ok985

theorem boundary987 : Fc 24300 258736128 = 27223884 := boundary boundary986 ok986

theorem boundary988 : Fc 24300 258998272 = 27250104 := boundary boundary987 ok987

theorem boundary989 : Fc 24300 259260416 = 27276202 := boundary boundary988 ok988

theorem boundary990 : Fc 24300 259522560 = 27302348 := boundary boundary989 ok989

theorem boundary991 : Fc 24300 259784704 = 27328490 := boundary boundary990 ok990

theorem boundary992 : Fc 24300 260046848 = 27354660 := boundary boundary991 ok991

theorem boundary993 : Fc 24300 260308992 = 27380684 := boundary boundary992 ok992

theorem boundary994 : Fc 24300 260571136 = 27406721 := boundary boundary993 ok993

theorem boundary995 : Fc 24300 260833280 = 27432811 := boundary boundary994 ok994

theorem boundary996 : Fc 24300 261095424 = 27458939 := boundary boundary995 ok995

theorem boundary997 : Fc 24300 261357568 = 27485079 := boundary boundary996 ok996

theorem boundary998 : Fc 24300 261619712 = 27511288 := boundary boundary997 ok997

theorem boundary999 : Fc 24300 261881856 = 27537335 := boundary boundary998 ok998

theorem boundary1000 : Fc 24300 262144000 = 27563447 := boundary boundary999 ok999

theorem boundary1001 : Fc 24300 262406144 = 27589571 := boundary boundary1000 ok1000

theorem boundary1002 : Fc 24300 262668288 = 27615716 := boundary boundary1001 ok1001

theorem boundary1003 : Fc 24300 262930432 = 27641682 := boundary boundary1002 ok1002

theorem boundary1004 : Fc 24300 263192576 = 27667820 := boundary boundary1003 ok1003

theorem boundary1005 : Fc 24300 263454720 = 27694046 := boundary boundary1004 ok1004

theorem boundary1006 : Fc 24300 263716864 = 27720146 := boundary boundary1005 ok1005

theorem boundary1007 : Fc 24300 263979008 = 27746287 := boundary boundary1006 ok1006

theorem boundary1008 : Fc 24300 264241152 = 27772459 := boundary boundary1007 ok1007

theorem boundary1009 : Fc 24300 264503296 = 27798567 := boundary boundary1008 ok1008

theorem boundary1010 : Fc 24300 264765440 = 27824598 := boundary boundary1009 ok1009

theorem boundary1011 : Fc 24300 265027584 = 27850861 := boundary boundary1010 ok1010

theorem boundary1012 : Fc 24300 265289728 = 27876901 := boundary boundary1011 ok1011

theorem boundary1013 : Fc 24300 265551872 = 27902869 := boundary boundary1012 ok1012

theorem boundary1014 : Fc 24300 265814016 = 27928973 := boundary boundary1013 ok1013

theorem boundary1015 : Fc 24300 266076160 = 27955103 := boundary boundary1014 ok1014

theorem boundary1016 : Fc 24300 266338304 = 27981150 := boundary boundary1015 ok1015

theorem boundary1017 : Fc 24300 266600448 = 28007280 := boundary boundary1016 ok1016

theorem boundary1018 : Fc 24300 266862592 = 28033300 := boundary boundary1017 ok1017

theorem boundary1019 : Fc 24300 267124736 = 28059398 := boundary boundary1018 ok1018

theorem boundary1020 : Fc 24300 267386880 = 28085502 := boundary boundary1019 ok1019

theorem boundary1021 : Fc 24300 267649024 = 28111741 := boundary boundary1020 ok1020

theorem boundary1022 : Fc 24300 267911168 = 28137771 := boundary boundary1021 ok1021

theorem boundary1023 : Fc 24300 268173312 = 28163971 := boundary boundary1022 ok1022

theorem boundary1024 : Fc 24300 268435456 = 28190051 := boundary boundary1023 ok1023

theorem boundary1025 : Fc 24300 268697600 = 28216123 := boundary boundary1024 ok1024

theorem boundary1026 : Fc 24300 268959744 = 28242262 := boundary boundary1025 ok1025

theorem boundary1027 : Fc 24300 269221888 = 28268230 := boundary boundary1026 ok1026

theorem boundary1028 : Fc 24300 269484032 = 28294287 := boundary boundary1027 ok1027

theorem boundary1029 : Fc 24300 269746176 = 28320488 := boundary boundary1028 ok1028

theorem boundary1030 : Fc 24300 270008320 = 28346480 := boundary boundary1029 ok1029

theorem boundary1031 : Fc 24300 270270464 = 28372560 := boundary boundary1030 ok1030

theorem boundary1032 : Fc 24300 270532608 = 28398697 := boundary boundary1031 ok1031

theorem boundary1033 : Fc 24300 270794752 = 28424702 := boundary boundary1032 ok1032

theorem boundary1034 : Fc 24300 271056896 = 28450697 := boundary boundary1033 ok1033

theorem boundary1035 : Fc 24300 271319040 = 28476711 := boundary boundary1034 ok1034

theorem boundary1036 : Fc 24300 271581184 = 28502773 := boundary boundary1035 ok1035

theorem boundary1037 : Fc 24300 271843328 = 28528756 := boundary boundary1036 ok1036

theorem boundary1038 : Fc 24300 272105472 = 28554812 := boundary boundary1037 ok1037

theorem boundary1039 : Fc 24300 272367616 = 28580766 := boundary boundary1038 ok1038

theorem boundary1040 : Fc 24300 272629760 = 28606880 := boundary boundary1039 ok1039

theorem boundary1041 : Fc 24300 272891904 = 28632992 := boundary boundary1040 ok1040

theorem boundary1042 : Fc 24300 273154048 = 28658998 := boundary boundary1041 ok1041

theorem boundary1043 : Fc 24300 273416192 = 28684945 := boundary boundary1042 ok1042

theorem boundary1044 : Fc 24300 273678336 = 28711194 := boundary boundary1043 ok1043

theorem boundary1045 : Fc 24300 273940480 = 28737254 := boundary boundary1044 ok1044

theorem boundary1046 : Fc 24300 274202624 = 28763340 := boundary boundary1045 ok1045

theorem boundary1047 : Fc 24300 274464768 = 28789393 := boundary boundary1046 ok1046

theorem boundary1048 : Fc 24300 274726912 = 28815456 := boundary boundary1047 ok1047

theorem boundary1049 : Fc 24300 274989056 = 28841572 := boundary boundary1048 ok1048

theorem boundary1050 : Fc 24300 275251200 = 28867720 := boundary boundary1049 ok1049

theorem boundary1051 : Fc 24300 275513344 = 28893859 := boundary boundary1050 ok1050

theorem boundary1052 : Fc 24300 275775488 = 28919875 := boundary boundary1051 ok1051

theorem boundary1053 : Fc 24300 276037632 = 28945992 := boundary boundary1052 ok1052

theorem boundary1054 : Fc 24300 276299776 = 28972080 := boundary boundary1053 ok1053

theorem boundary1055 : Fc 24300 276561920 = 28998242 := boundary boundary1054 ok1054

theorem boundary1056 : Fc 24300 276824064 = 29024290 := boundary boundary1055 ok1055

theorem boundary1057 : Fc 24300 277086208 = 29050328 := boundary boundary1056 ok1056

theorem boundary1058 : Fc 24300 277348352 = 29076196 := boundary boundary1057 ok1057

theorem boundary1059 : Fc 24300 277610496 = 29102364 := boundary boundary1058 ok1058

theorem boundary1060 : Fc 24300 277872640 = 29128314 := boundary boundary1059 ok1059

theorem boundary1061 : Fc 24300 278134784 = 29154328 := boundary boundary1060 ok1060

theorem boundary1062 : Fc 24300 278396928 = 29180367 := boundary boundary1061 ok1061

theorem boundary1063 : Fc 24300 278659072 = 29206428 := boundary boundary1062 ok1062

theorem boundary1064 : Fc 24300 278921216 = 29232368 := boundary boundary1063 ok1063

theorem boundary1065 : Fc 24300 279183360 = 29258483 := boundary boundary1064 ok1064

theorem boundary1066 : Fc 24300 279445504 = 29284526 := boundary boundary1065 ok1065

theorem boundary1067 : Fc 24300 279707648 = 29310462 := boundary boundary1066 ok1066

theorem boundary1068 : Fc 24300 279969792 = 29336480 := boundary boundary1067 ok1067

theorem boundary1069 : Fc 24300 280231936 = 29362519 := boundary boundary1068 ok1068

theorem boundary1070 : Fc 24300 280494080 = 29388517 := boundary boundary1069 ok1069

theorem boundary1071 : Fc 24300 280756224 = 29414419 := boundary boundary1070 ok1070

theorem boundary1072 : Fc 24300 281018368 = 29440594 := boundary boundary1071 ok1071

theorem boundary1073 : Fc 24300 281280512 = 29466708 := boundary boundary1072 ok1072

theorem boundary1074 : Fc 24300 281542656 = 29492684 := boundary boundary1073 ok1073

theorem boundary1075 : Fc 24300 281804800 = 29518640 := boundary boundary1074 ok1074

theorem boundary1076 : Fc 24300 282066944 = 29544723 := boundary boundary1075 ok1075

theorem boundary1077 : Fc 24300 282329088 = 29570636 := boundary boundary1076 ok1076

theorem boundary1078 : Fc 24300 282591232 = 29596712 := boundary boundary1077 ok1077

theorem boundary1079 : Fc 24300 282853376 = 29622647 := boundary boundary1078 ok1078

theorem boundary1080 : Fc 24300 283115520 = 29648694 := boundary boundary1079 ok1079

theorem boundary1081 : Fc 24300 283377664 = 29674733 := boundary boundary1080 ok1080

theorem boundary1082 : Fc 24300 283639808 = 29700675 := boundary boundary1081 ok1081

theorem boundary1083 : Fc 24300 283901952 = 29726736 := boundary boundary1082 ok1082

theorem boundary1084 : Fc 24300 284164096 = 29752806 := boundary boundary1083 ok1083

theorem boundary1085 : Fc 24300 284426240 = 29778723 := boundary boundary1084 ok1084

theorem boundary1086 : Fc 24300 284688384 = 29804764 := boundary boundary1085 ok1085

theorem boundary1087 : Fc 24300 284950528 = 29830682 := boundary boundary1086 ok1086

theorem boundary1088 : Fc 24300 285212672 = 29856702 := boundary boundary1087 ok1087

theorem boundary1089 : Fc 24300 285474816 = 29882651 := boundary boundary1088 ok1088

theorem boundary1090 : Fc 24300 285736960 = 29908605 := boundary boundary1089 ok1089

theorem boundary1091 : Fc 24300 285999104 = 29934614 := boundary boundary1090 ok1090

theorem boundary1092 : Fc 24300 286261248 = 29960709 := boundary boundary1091 ok1091

theorem boundary1093 : Fc 24300 286523392 = 29986734 := boundary boundary1092 ok1092

theorem boundary1094 : Fc 24300 286785536 = 30012798 := boundary boundary1093 ok1093

theorem boundary1095 : Fc 24300 287047680 = 30038743 := boundary boundary1094 ok1094

theorem boundary1096 : Fc 24300 287309824 = 30064613 := boundary boundary1095 ok1095

theorem boundary1097 : Fc 24300 287571968 = 30090709 := boundary boundary1096 ok1096

theorem boundary1098 : Fc 24300 287834112 = 30116681 := boundary boundary1097 ok1097

theorem boundary1099 : Fc 24300 288096256 = 30142601 := boundary boundary1098 ok1098

theorem boundary1100 : Fc 24300 288358400 = 30168701 := boundary boundary1099 ok1099

theorem boundary1101 : Fc 24300 288620544 = 30194727 := boundary boundary1100 ok1100

theorem boundary1102 : Fc 24300 288882688 = 30220718 := boundary boundary1101 ok1101

theorem boundary1103 : Fc 24300 289144832 = 30246635 := boundary boundary1102 ok1102

theorem boundary1104 : Fc 24300 289406976 = 30272568 := boundary boundary1103 ok1103

theorem boundary1105 : Fc 24300 289669120 = 30298665 := boundary boundary1104 ok1104

theorem boundary1106 : Fc 24300 289931264 = 30324645 := boundary boundary1105 ok1105

theorem boundary1107 : Fc 24300 290193408 = 30350612 := boundary boundary1106 ok1106

theorem boundary1108 : Fc 24300 290455552 = 30376631 := boundary boundary1107 ok1107

theorem boundary1109 : Fc 24300 290717696 = 30402498 := boundary boundary1108 ok1108

theorem boundary1110 : Fc 24300 290979840 = 30428508 := boundary boundary1109 ok1109

theorem boundary1111 : Fc 24300 291241984 = 30454533 := boundary boundary1110 ok1110

theorem boundary1112 : Fc 24300 291504128 = 30480639 := boundary boundary1111 ok1111

theorem boundary1113 : Fc 24300 291766272 = 30506711 := boundary boundary1112 ok1112

theorem boundary1114 : Fc 24300 292028416 = 30532631 := boundary boundary1113 ok1113

theorem boundary1115 : Fc 24300 292290560 = 30558459 := boundary boundary1114 ok1114

theorem boundary1116 : Fc 24300 292552704 = 30584422 := boundary boundary1115 ok1115

theorem boundary1117 : Fc 24300 292814848 = 30610435 := boundary boundary1116 ok1116

theorem boundary1118 : Fc 24300 293076992 = 30636199 := boundary boundary1117 ok1117

theorem boundary1119 : Fc 24300 293339136 = 30662321 := boundary boundary1118 ok1118

theorem boundary1120 : Fc 24300 293601280 = 30688210 := boundary boundary1119 ok1119

theorem boundary1121 : Fc 24300 293863424 = 30714176 := boundary boundary1120 ok1120

theorem boundary1122 : Fc 24300 294125568 = 30739969 := boundary boundary1121 ok1121

theorem boundary1123 : Fc 24300 294387712 = 30765890 := boundary boundary1122 ok1122

theorem boundary1124 : Fc 24300 294649856 = 30792023 := boundary boundary1123 ok1123

theorem boundary1125 : Fc 24300 294912000 = 30818062 := boundary boundary1124 ok1124

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_1 : Nat.primeCounting' 4252662 = 299762 := pointP primeListT0 29179 297063 boundary8 ok8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_2 : Nat.primeCounting' 9948140 = 661409 := pointP primeListT1 255478 658710 boundary18 ok18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_3 : Nat.primeCounting' 16819433 = 1080449 := pointP primeListT1 21108 1077750 boundary32 ok32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_4 : Nat.primeCounting' 24781193 = 1553167 := pointP primeListT1 69828 1550468 boundary47 ok47

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_5 : Nat.primeCounting' 33762835 = 2075725 := pointP primeListT1 104201 2073026 boundary64 ok64

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_6 : Nat.primeCounting' 43691437 = 2643824 := pointP primeListT2 87766 2641125 boundary83 ok83

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_7 : Nat.primeCounting' 54485318 = 3253329 := pointP primeListT2 241827 3250630 boundary103 ok103

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_8 : Nat.primeCounting' 66065913 = 3899841 := pointP primeListT2 2812 3897142 boundary126 ok126

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_9 : Nat.primeCounting' 78349641 = 4578710 := pointP primeListT2 115364 4576011 boundary149 ok149

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_10 : Nat.primeCounting' 91248152 = 5285242 := pointP primeListT3 11020 5282543 boundary174 ok174

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_11 : Nat.primeCounting' 104672260 = 6014967 := pointP primeListT3 169474 6012268 boundary199 ok199

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_12 : Nat.primeCounting' 118537035 = 6763130 := pointP primeListT3 23973 6760431 boundary226 ok226

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_13 : Nat.primeCounting' 132752132 = 7525340 := pointP primeListT3 53634 7522641 boundary253 ok253

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_14 : Nat.primeCounting' 147234122 = 8297559 := pointP primeListT4 216741 8294860 boundary280 ok280

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_15 : Nat.primeCounting' 161906283 = 9075280 := pointP primeListT4 212789 9072581 boundary308 ok308

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_16 : Nat.primeCounting' 176682982 = 9855484 := pointP primeListT4 261107 9852785 boundary336 ok336

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_17 : Nat.primeCounting' 191506858 = 10634313 := pointP primeListT4 70869 10631614 boundary365 ok365

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_18 : Nat.primeCounting' 206304609 = 11408566 := pointP primeListT4 129712 11405867 boundary393 ok393

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_19 : Nat.primeCounting' 221015416 = 12175327 := pointP primeListT4 145084 12172628 boundary421 ok421

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_20 : Nat.primeCounting' 235583875 = 12932411 := pointP primeListT5 89281 12929712 boundary449 ok449

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_21 : Nat.primeCounting' 249968471 = 13677714 := pointP primeListT5 203691 13675015 boundary476 ok476

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_22 : Nat.primeCounting' 264129228 = 14408830 := pointP primeListT5 206182 14406131 boundary503 ok503

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_23 : Nat.primeCounting' 278020432 = 15124318 := pointP primeListT5 73896 15121619 boundary530 ok530

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_24 : Nat.primeCounting' 291614704 = 15822332 := pointP primeListT5 55288 15819633 boundary556 ok556

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_25 : Nat.primeCounting' 304876970 = 16502082 := pointP primeListT5 132821 16499383 boundary581 ok581

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_26 : Nat.primeCounting' 317792220 = 17162633 := pointP primeListT5 36846 17159934 boundary606 ok606

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_27 : Nat.primeCounting' 330342689 = 17802763 := pointP primeListT6 20624 17800064 boundary630 ok630

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_28 : Nat.primeCounting' 342505159 = 18422341 := pointP primeListT6 72547 18419642 boundary653 ok653

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_29 : Nat.primeCounting' 354277141 = 19020822 := pointP primeListT6 191370 19018123 boundary675 ok675

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_30 : Nat.primeCounting' 365648280 = 19597848 := pointP primeListT6 109772 19595149 boundary697 ok697

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_31 : Nat.primeCounting' 376611774 = 20153525 := pointP primeListT6 86495 20150826 boundary718 ok718

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_32 : Nat.primeCounting' 387169637 = 20688089 := pointP primeListT6 122546 20685390 boundary738 ok738

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_33 : Nat.primeCounting' 397326353 = 21201147 := pointP primeListT6 220168 21198448 boundary757 ok757

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_34 : Nat.primeCounting' 407074455 = 21693350 := pointP primeListT6 113483 21690651 boundary776 ok776

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_35 : Nat.primeCounting' 416426312 = 22164709 := pointP primeListT6 70820 22162010 boundary794 ok794

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_36 : Nat.primeCounting' 425382133 = 22615749 := pointP primeListT6 92282 22613050 boundary811 ok811

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_37 : Nat.primeCounting' 433951893 = 23046538 := pointP primeListT6 182858 23043839 boundary827 ok827

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_38 : Nat.primeCounting' 442136884 = 23458127 := point 81050 23455428 boundary843 ok843

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_39 : Nat.primeCounting' 449957075 = 23850869 := point 58985 23848170 boundary858 ok858

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_40 : Nat.primeCounting' 457419173 = 24225229 := point 120018 24222530 boundary872 ok872

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_41 : Nat.primeCounting' 464532013 = 24581784 := point 6422 24579085 boundary886 ok886

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_42 : Nat.primeCounting' 471306558 = 24921257 := point 247967 24918558 boundary898 ok898

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_43 : Nat.primeCounting' 477756545 = 25243930 := point 65088 25241231 boundary911 ok911

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_44 : Nat.primeCounting' 483887332 = 25550752 := point 246898 25548053 boundary922 ok922

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_45 : Nat.primeCounting' 489716950 = 25842137 := point 15979 25839438 boundary934 ok934

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_46 : Nat.primeCounting' 495253265 = 26118831 := point 162696 26116132 boundary944 ok944

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_47 : Nat.primeCounting' 500510451 = 26381366 := point 169849 26378667 boundary954 ok954

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_48 : Nat.primeCounting' 505498616 = 26629804 := point 42492 26627105 boundary964 ok964

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_49 : Nat.primeCounting' 510218938 = 26865144 := point 43357 26862445 boundary973 ok973

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_50 : Nat.primeCounting' 514690398 = 27087750 := point 181935 27085051 boundary981 ok981

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_51 : Nat.primeCounting' 518919912 = 27298778 := point 199540 27296079 boundary989 ok989

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_52 : Nat.primeCounting' 522929444 = 27498471 := point 107154 27495772 boundary997 ok997

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_53 : Nat.primeCounting' 526723611 = 27687463 := point 169229 27684764 boundary1004 ok1004

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_54 : Nat.primeCounting' 530314459 = 27866422 := point 129645 27863723 boundary1011 ok1011

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_55 : Nat.primeCounting' 533714680 = 28035501 := point 256892 28032802 boundary1017 ok1017

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_56 : Nat.primeCounting' 536927181 = 28195572 := point 28134 28192873 boundary1024 ok1024

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_57 : Nat.primeCounting' 539968530 = 28346839 := point 238089 28344140 boundary1029 ok1029

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_58 : Nat.primeCounting' 542842603 = 28489579 := point 102261 28486880 boundary1035 ok1035

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_59 : Nat.primeCounting' 545554663 = 28624202 := point 147571 28621503 boundary1040 ok1040

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_60 : Nat.primeCounting' 548112500 = 28751492 := point 115770 28748793 boundary1045 ok1045

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_61 : Nat.primeCounting' 550531010 = 28871851 := point 14305 28869152 boundary1050 ok1050

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_62 : Nat.primeCounting' 552817831 = 28985650 := point 109139 28982951 boundary1054 ok1054

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_63 : Nat.primeCounting' 554980012 = 29092973 := point 141654 29090274 boundary1058 ok1058

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_64 : Nat.primeCounting' 557019149 = 29194199 := point 112646 29191500 boundary1062 ok1062

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_65 : Nat.primeCounting' 558942443 = 29289789 := point 25717 29287090 boundary1066 ok1066

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_66 : Nat.primeCounting' 560758653 = 29379878 := point 147390 29377179 boundary1069 ok1069

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_67 : Nat.primeCounting' 562470344 = 29464888 := point 216804 29462189 boundary1072 ok1072

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_68 : Nat.primeCounting' 564085534 = 29545025 := point 237967 29542326 boundary1075 ok1075

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_69 : Nat.primeCounting' 565608137 = 29620466 := point 212836 29617767 boundary1078 ok1078

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_70 : Nat.primeCounting' 567041516 = 29691619 := point 143094 29688920 boundary1081 ok1081

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_71 : Nat.primeCounting' 568393423 = 29758692 := point 32615 29755993 boundary1084 ok1084

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_72 : Nat.primeCounting' 569667810 = 29821917 := point 145521 29819218 boundary1086 ok1086

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_73 : Nat.primeCounting' 570869085 = 29881328 := point 221870 29878629 boundary1088 ok1088

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_74 : Nat.primeCounting' 571997894 = 29937302 := point 261987 29934603 boundary1090 ok1090

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_75 : Nat.primeCounting' 573061400 = 29990161 := point 7308 29987462 boundary1093 ok1093

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_76 : Nat.primeCounting' 574065721 = 30039995 := point 247324 30037296 boundary1094 ok1094

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_77 : Nat.primeCounting' 575012567 = 30086937 := point 196459 30084238 boundary1096 ok1096

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_78 : Nat.primeCounting' 575904465 = 30131082 := point 118120 30128383 boundary1098 ok1098

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_79 : Nat.primeCounting' 576743220 = 30172759 := point 13210 30170060 boundary1100 ok1100

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_80 : Nat.primeCounting' 577535083 = 30211988 := point 146997 30209289 boundary1101 ok1101

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_81 : Nat.primeCounting' 578280434 = 30248850 := point 257529 30246151 boundary1102 ok1102

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_82 : Nat.primeCounting' 578980812 = 30283549 := point 83430 30280850 boundary1104 ok1104

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_83 : Nat.primeCounting' 579640093 = 30316350 := point 150926 30313651 boundary1105 ok1105

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_84 : Nat.primeCounting' 580263312 = 30347157 := point 200392 30344458 boundary1106 ok1106

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_85 : Nat.primeCounting' 580848645 = 30376276 := point 230914 30373577 boundary1107 ok1107

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_86 : Nat.primeCounting' 581401906 = 30403507 := point 245401 30400808 boundary1108 ok1108

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_87 : Nat.primeCounting' 581919295 = 30429232 := point 241951 30426533 boundary1109 ok1109

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_88 : Nat.primeCounting' 582408070 = 30453463 := point 224195 30450764 boundary1110 ok1110

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_89 : Nat.primeCounting' 582868459 = 30476350 := point 192245 30473651 boundary1111 ok1111

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_90 : Nat.primeCounting' 583303312 = 30497903 := point 147528 30495204 boundary1112 ok1112

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_91 : Nat.primeCounting' 583712819 = 30518344 := point 90137 30515645 boundary1113 ok1113

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_92 : Nat.primeCounting' 584101198 = 30537488 := point 22183 30534789 boundary1114 ok1114

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_93 : Nat.primeCounting' 584464934 = 30555391 := point 204051 30552692 boundary1114 ok1114

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_94 : Nat.primeCounting' 584805091 = 30572340 := point 111985 30569641 boundary1115 ok1115

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_95 : Nat.primeCounting' 585127122 = 30588171 := point 10857 30585472 boundary1116 ok1116

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_96 : Nat.primeCounting' 585427911 = 30603037 := point 161251 30600338 boundary1116 ok1116

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_97 : Nat.primeCounting' 585710365 = 30617158 := point 40334 30614459 boundary1117 ok1117

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_98 : Nat.primeCounting' 585978664 = 30630334 := point 174484 30627635 boundary1117 ok1117

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_99 : Nat.primeCounting' 586229008 = 30642651 := point 37512 30639952 boundary1118 ok1118

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_100 : Nat.primeCounting' 586463031 = 30654240 := point 154523 30651541 boundary1118 ok1118

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_101 : Nat.primeCounting' 586683222 = 30665262 := point 2475 30662563 boundary1119 ok1119

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_102 : Nat.primeCounting' 586892640 = 30675615 := point 107184 30672916 boundary1119 ok1119

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_103 : Nat.primeCounting' 587089347 = 30685320 := point 205537 30682621 boundary1119 ok1119

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_104 : Nat.primeCounting' 587273742 = 30694397 := point 35591 30691698 boundary1120 ok1120

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_105 : Nat.primeCounting' 587446205 = 30702991 := point 121822 30700292 boundary1120 ok1120

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_106 : Nat.primeCounting' 587609491 = 30711116 := point 203465 30708417 boundary1120 ok1120

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_107 : Nat.primeCounting' 587763866 = 30718699 := point 18509 30716000 boundary1121 ok1121

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_108 : Nat.primeCounting' 587907943 = 30725858 := point 90547 30723159 boundary1121 ok1121

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_109 : Nat.primeCounting' 588043964 = 30732489 := point 158558 30729790 boundary1121 ok1121

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_110 : Nat.primeCounting' 588169953 = 30738741 := point 221552 30736042 boundary1121 ok1121

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_111 : Nat.primeCounting' 588288741 = 30744604 := point 18802 30741905 boundary1122 ok1122

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_112 : Nat.primeCounting' 588400138 = 30750134 := point 74501 30747435 boundary1122 ok1122

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_113 : Nat.primeCounting' 588505208 = 30755347 := point 127036 30752648 boundary1122 ok1122

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_114 : Nat.primeCounting' 588604255 = 30760158 := point 176559 30757459 boundary1122 ok1122

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_115 : Nat.primeCounting' 588695664 = 30764642 := point 222264 30761943 boundary1122 ok1122

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_116 : Nat.primeCounting' 588780860 = 30768857 := point 2718 30766158 boundary1123 ok1123

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_117 : Nat.primeCounting' 588860945 = 30772845 := point 42760 30770146 boundary1123 ok1123

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_118 : Nat.primeCounting' 588936717 = 30776648 := point 80646 30773949 boundary1123 ok1123

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_119 : Nat.primeCounting' 589008974 = 30780275 := point 116775 30777576 boundary1123 ok1123

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_120 : Nat.primeCounting' 589077887 = 30783684 := point 151231 30780985 boundary1123 ok1123

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_121 : Nat.primeCounting' 589142658 = 30786912 := point 183617 30784213 boundary1123 ok1123

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_122 : Nat.primeCounting' 589203990 = 30790005 := point 214283 30787306 boundary1123 ok1123

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_123 : Nat.primeCounting' 589262757 = 30792931 := point 243666 30790232 boundary1123 ok1123

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_124 : Nat.primeCounting' 589318351 = 30795688 := point 9319 30792989 boundary1124 ok1124

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_125 : Nat.primeCounting' 589370734 = 30798242 := point 35511 30795543 boundary1124 ok1124

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_126 : Nat.primeCounting' 589419260 = 30800678 := point 59774 30797979 boundary1124 ok1124

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_127 : Nat.primeCounting' 589465544 = 30802981 := point 82916 30800282 boundary1124 ok1124

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_128 : Nat.primeCounting' 589509301 = 30805129 := point 104794 30802430 boundary1124 ok1124

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_129 : Nat.primeCounting' 589550113 = 30807142 := point 125200 30804443 boundary1124 ok1124

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_130 : Nat.primeCounting' 589588360 = 30809072 := point 144324 30806373 boundary1124 ok1124

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_131 : Nat.primeCounting' 589625030 = 30810849 := point 162659 30808150 boundary1124 ok1124

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_132 : Nat.primeCounting' 589658793 = 30812526 := point 179540 30809827 boundary1124 ok1124

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_133 : Nat.primeCounting' 589690656 = 30814112 := point 195472 30811413 boundary1124 ok1124

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_134 : Nat.primeCounting' 589720790 = 30815612 := point 210539 30812913 boundary1124 ok1124

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_135 : Nat.primeCounting' 589749290 = 30817013 := point 224789 30814314 boundary1124 ok1124

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_136 : Nat.primeCounting' 589775909 = 30818355 := point 238098 30815656 boundary1124 ok1124

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_137 : Nat.primeCounting' 589801407 = 30819603 := point 250847 30816904 boundary1124 ok1124

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_138 : Nat.primeCounting' 589825119 = 30820816 := point 559 30818117 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_139 : Nat.primeCounting' 589848166 = 30821966 := point 12083 30819267 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_140 : Nat.primeCounting' 589870016 = 30823072 := point 23008 30820373 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_141 : Nat.primeCounting' 589891030 = 30824117 := point 33515 30821418 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_142 : Nat.primeCounting' 589910885 = 30825104 := point 43442 30822405 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_143 : Nat.primeCounting' 589929638 = 30826029 := point 52819 30823330 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_144 : Nat.primeCounting' 589947213 = 30826918 := point 61606 30824219 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_145 : Nat.primeCounting' 589964104 = 30827728 := point 70052 30825029 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_146 : Nat.primeCounting' 589979494 = 30828518 := point 77747 30825819 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_147 : Nat.primeCounting' 589994504 = 30829264 := point 85252 30826565 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_148 : Nat.primeCounting' 590008678 = 30830004 := point 92339 30827305 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_149 : Nat.primeCounting' 590022738 = 30830676 := point 99369 30827977 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_150 : Nat.primeCounting' 590035506 = 30831303 := point 105753 30828604 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_151 : Nat.primeCounting' 590047419 = 30831879 := point 111709 30829180 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_152 : Nat.primeCounting' 590058363 = 30832426 := point 117181 30829727 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_153 : Nat.primeCounting' 590068756 = 30832947 := point 122378 30830248 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_154 : Nat.primeCounting' 590078655 = 30833442 := point 127327 30830743 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_155 : Nat.primeCounting' 590088060 = 30833913 := point 132030 30831214 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_156 : Nat.primeCounting' 590097009 = 30834362 := point 136504 30831663 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_157 : Nat.primeCounting' 590105540 = 30834751 := point 140770 30832052 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_158 : Nat.primeCounting' 590112931 = 30835113 := point 144465 30832414 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_159 : Nat.primeCounting' 590119809 = 30835476 := point 147904 30832777 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_160 : Nat.primeCounting' 590126706 = 30835800 := point 151353 30833101 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_161 : Nat.primeCounting' 590132862 = 30836110 := point 154431 30833411 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_162 : Nat.primeCounting' 590138752 = 30836402 := point 157376 30833703 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_163 : Nat.primeCounting' 590144300 = 30836678 := point 160150 30833979 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_164 : Nat.primeCounting' 590149544 = 30836924 := point 162772 30834225 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_165 : Nat.primeCounting' 590154218 = 30837159 := point 165109 30834460 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_166 : Nat.primeCounting' 590158683 = 30837381 := point 167341 30834682 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_167 : Nat.primeCounting' 590162901 = 30837602 := point 169450 30834903 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_168 : Nat.primeCounting' 590167100 = 30837814 := point 171550 30835115 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_169 : Nat.primeCounting' 590171128 = 30838010 := point 173564 30835311 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_170 : Nat.primeCounting' 590174852 = 30838202 := point 175426 30835503 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_171 : Nat.primeCounting' 590178500 = 30838374 := point 177250 30835675 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_172 : Nat.primeCounting' 590181768 = 30838531 := point 178884 30835832 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_173 : Nat.primeCounting' 590184751 = 30838680 := point 180375 30835981 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_174 : Nat.primeCounting' 590187582 = 30838821 := point 181791 30836122 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_175 : Nat.primeCounting' 590190261 = 30838962 := point 183130 30836263 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_176 : Nat.primeCounting' 590192940 = 30839092 := point 184470 30836393 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_177 : Nat.primeCounting' 590195410 = 30839210 := point 185705 30836511 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_178 : Nat.primeCounting' 590197652 = 30839312 := point 186826 30836613 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_179 : Nat.primeCounting' 590199590 = 30839404 := point 187795 30836705 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_180 : Nat.primeCounting' 590201338 = 30839496 := point 188669 30836797 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_181 : Nat.primeCounting' 590203086 = 30839590 := point 189543 30836891 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_182 : Nat.primeCounting' 590204872 = 30839681 := point 190436 30836982 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_183 : Nat.primeCounting' 590206601 = 30839773 := point 191300 30837074 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_184 : Nat.primeCounting' 590208349 = 30839863 := point 192174 30837164 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_185 : Nat.primeCounting' 590210059 = 30839952 := point 193029 30837253 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_186 : Nat.primeCounting' 590211750 = 30840038 := point 193875 30837339 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_187 : Nat.primeCounting' 590213384 = 30840115 := point 194692 30837416 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_188 : Nat.primeCounting' 590214847 = 30840189 := point 195423 30837490 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_189 : Nat.primeCounting' 590216253 = 30840268 := point 196126 30837569 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_190 : Nat.primeCounting' 590217754 = 30840344 := point 196877 30837645 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_191 : Nat.primeCounting' 590219198 = 30840417 := point 197599 30837718 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_192 : Nat.primeCounting' 590220585 = 30840488 := point 198292 30837789 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_193 : Nat.primeCounting' 590221934 = 30840546 := point 198967 30837847 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_194 : Nat.primeCounting' 590223036 = 30840607 := point 199518 30837908 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_195 : Nat.primeCounting' 590224195 = 30840658 := point 200097 30837959 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_196 : Nat.primeCounting' 590225164 = 30840701 := point 200582 30838002 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_197 : Nat.primeCounting' 590225981 = 30840745 := point 200990 30838046 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_198 : Nat.primeCounting' 590226817 = 30840791 := point 201408 30838092 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_199 : Nat.primeCounting' 590227691 = 30840829 := point 201845 30838130 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_200 : Nat.primeCounting' 590228413 = 30840867 := point 202206 30838168 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_201 : Nat.primeCounting' 590229135 = 30840901 := point 202567 30838202 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_202 : Nat.primeCounting' 590229781 = 30840930 := point 202890 30838231 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_203 : Nat.primeCounting' 590230332 = 30840953 := point 203166 30838254 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_204 : Nat.primeCounting' 590230769 = 30840976 := point 203384 30838277 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_205 : Nat.primeCounting' 590231206 = 30840999 := point 203603 30838300 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_206 : Nat.primeCounting' 590231643 = 30841018 := point 203821 30838319 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_207 : Nat.primeCounting' 590232004 = 30841041 := point 204002 30838342 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_208 : Nat.primeCounting' 590232441 = 30841060 := point 204220 30838361 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_209 : Nat.primeCounting' 590232802 = 30841074 := point 204401 30838375 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_210 : Nat.primeCounting' 590233068 = 30841089 := point 204534 30838390 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_211 : Nat.primeCounting' 590233353 = 30841107 := point 204676 30838408 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_212 : Nat.primeCounting' 590233695 = 30841121 := point 204847 30838422 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_213 : Nat.primeCounting' 590233961 = 30841138 := point 204980 30838439 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_214 : Nat.primeCounting' 590234284 = 30841152 := point 205142 30838453 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_215 : Nat.primeCounting' 590234550 = 30841169 := point 205275 30838470 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_216 : Nat.primeCounting' 590234873 = 30841184 := point 205436 30838485 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_217 : Nat.primeCounting' 590235158 = 30841202 := point 205579 30838503 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_218 : Nat.primeCounting' 590235500 = 30841221 := point 205750 30838522 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_219 : Nat.primeCounting' 590235861 = 30841234 := point 205930 30838535 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_220 : Nat.primeCounting' 590236108 = 30841243 := point 206054 30838544 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_221 : Nat.primeCounting' 590236279 = 30841251 := point 206139 30838552 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_222 : Nat.primeCounting' 590236431 = 30841258 := point 206215 30838559 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_223 : Nat.primeCounting' 590236564 = 30841266 := point 206282 30838567 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_224 : Nat.primeCounting' 590236716 = 30841279 := point 206358 30838580 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_225 : Nat.primeCounting' 590236963 = 30841288 := point 206481 30838589 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_226 : Nat.primeCounting' 590237134 = 30841297 := point 206567 30838598 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_227 : Nat.primeCounting' 590237305 = 30841301 := point 206652 30838602 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_228 : Nat.primeCounting' 590237381 = 30841304 := point 206690 30838605 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_229 : Nat.primeCounting' 590237438 = 30841307 := point 206719 30838608 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_230 : Nat.primeCounting' 590237495 = 30841309 := point 206747 30838610 boundary1125 ok1125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank19_231 : Nat.primeCounting' 590237533 = 30841310 := point 206766 30838611 boundary1125 ok1125

end W854.Slope19Ranks

namespace W854.Slope19Trajectory
open W854.Forward W854.Slope19Ranks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def values19 : List ℕ := [299763,661410,1080450,1553168,2075726,2643825,3253330,3899842,4578711,5285243,6014968,6763131,7525341,8297560,9075281,9855485,10634314,11408567,12175328,12932412,13677715,14408831,15124319,15822333,16502083,17162634,17802764,18422342,19020823,19597849,20153526,20688090,21201148,21693351,22164710,22615750,23046539,23458128,23850870,24225230,24581785,24921258,25243931,25550753,25842138,26118832,26381367,26629805,26865145,27087751,27298779,27498472,27687464,27866423,28035502,28195573,28346840,28489580,28624203,28751493,28871852,28985651,29092974,29194200,29289790,29379879,29464889,29545026,29620467,29691620,29758693,29821918,29881329,29937303,29990162,30039996,30086938,30131083,30172760,30211989,30248851,30283550,30316351,30347158,30376277,30403508,30429233,30453464,30476351,30497904,30518345,30537489,30555392,30572341,30588172,30603038,30617159,30630335,30642652,30654241,30665263,30675616,30685321,30694398,30702992,30711117,30718700,30725859,30732490,30738742,30744605,30750135,30755348,30760159,30764643,30768858,30772846,30776649,30780276,30783685,30786913,30790006,30792932,30795689,30798243,30800679,30802982,30805130,30807143,30809073,30810850,30812527,30814113,30815613,30817014,30818356,30819604,30820817,30821967,30823073,30824118,30825105,30826030,30826919,30827729,30828519,30829265,30830005,30830677,30831304,30831880,30832427,30832948,30833443,30833914,30834363,30834752,30835114,30835477,30835801,30836111,30836403,30836679,30836925,30837160,30837382,30837603,30837815,30838011,30838203,30838375,30838532,30838681,30838822,30838963,30839093,30839211,30839313,30839405,30839497,30839591,30839682,30839774,30839864,30839953,30840039,30840116,30840190,30840269,30840345,30840418,30840489,30840547,30840608,30840659,30840702,30840746,30840792,30840830,30840868,30840902,30840931,30840954,30840977,30841000,30841019,30841042,30841061,30841075,30841090,30841108,30841122,30841139,30841153,30841170,30841185,30841203,30841222,30841235,30841244,30841252,30841259,30841267,30841280,30841289,30841298,30841302,30841305,30841308,30841310,30841311]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ranks19 : List (ℕ × ℕ) := [(4252662,299762),(9948140,661409),(16819433,1080449),(24781193,1553167),(33762835,2075725),(43691437,2643824),(54485318,3253329),(66065913,3899841),(78349641,4578710),(91248152,5285242),(104672260,6014967),(118537035,6763130),(132752132,7525340),(147234122,8297559),(161906283,9075280),(176682982,9855484),(191506858,10634313),(206304609,11408566),(221015416,12175327),(235583875,12932411),(249968471,13677714),(264129228,14408830),(278020432,15124318),(291614704,15822332),(304876970,16502082),(317792220,17162633),(330342689,17802763),(342505159,18422341),(354277141,19020822),(365648280,19597848),(376611774,20153525),(387169637,20688089),(397326353,21201147),(407074455,21693350),(416426312,22164709),(425382133,22615749),(433951893,23046538),(442136884,23458127),(449957075,23850869),(457419173,24225229),(464532013,24581784),(471306558,24921257),(477756545,25243930),(483887332,25550752),(489716950,25842137),(495253265,26118831),(500510451,26381366),(505498616,26629804),(510218938,26865144),(514690398,27087750),(518919912,27298778),(522929444,27498471),(526723611,27687463),(530314459,27866422),(533714680,28035501),(536927181,28195572),(539968530,28346839),(542842603,28489579),(545554663,28624202),(548112500,28751492),(550531010,28871851),(552817831,28985650),(554980012,29092973),(557019149,29194199),(558942443,29289789),(560758653,29379878),(562470344,29464888),(564085534,29545025),(565608137,29620466),(567041516,29691619),(568393423,29758692),(569667810,29821917),(570869085,29881328),(571997894,29937302),(573061400,29990161),(574065721,30039995),(575012567,30086937),(575904465,30131082),(576743220,30172759),(577535083,30211988),(578280434,30248850),(578980812,30283549),(579640093,30316350),(580263312,30347157),(580848645,30376276),(581401906,30403507),(581919295,30429232),(582408070,30453463),(582868459,30476350),(583303312,30497903),(583712819,30518344),(584101198,30537488),(584464934,30555391),(584805091,30572340),(585127122,30588171),(585427911,30603037),(585710365,30617158),(585978664,30630334),(586229008,30642651),(586463031,30654240),(586683222,30665262),(586892640,30675615),(587089347,30685320),(587273742,30694397),(587446205,30702991),(587609491,30711116),(587763866,30718699),(587907943,30725858),(588043964,30732489),(588169953,30738741),(588288741,30744604),(588400138,30750134),(588505208,30755347),(588604255,30760158),(588695664,30764642),(588780860,30768857),(588860945,30772845),(588936717,30776648),(589008974,30780275),(589077887,30783684),(589142658,30786912),(589203990,30790005),(589262757,30792931),(589318351,30795688),(589370734,30798242),(589419260,30800678),(589465544,30802981),(589509301,30805129),(589550113,30807142),(589588360,30809072),(589625030,30810849),(589658793,30812526),(589690656,30814112),(589720790,30815612),(589749290,30817013),(589775909,30818355),(589801407,30819603),(589825119,30820816),(589848166,30821966),(589870016,30823072),(589891030,30824117),(589910885,30825104),(589929638,30826029),(589947213,30826918),(589964104,30827728),(589979494,30828518),(589994504,30829264),(590008678,30830004),(590022738,30830676),(590035506,30831303),(590047419,30831879),(590058363,30832426),(590068756,30832947),(590078655,30833442),(590088060,30833913),(590097009,30834362),(590105540,30834751),(590112931,30835113),(590119809,30835476),(590126706,30835800),(590132862,30836110),(590138752,30836402),(590144300,30836678),(590149544,30836924),(590154218,30837159),(590158683,30837381),(590162901,30837602),(590167100,30837814),(590171128,30838010),(590174852,30838202),(590178500,30838374),(590181768,30838531),(590184751,30838680),(590187582,30838821),(590190261,30838962),(590192940,30839092),(590195410,30839210),(590197652,30839312),(590199590,30839404),(590201338,30839496),(590203086,30839590),(590204872,30839681),(590206601,30839773),(590208349,30839863),(590210059,30839952),(590211750,30840038),(590213384,30840115),(590214847,30840189),(590216253,30840268),(590217754,30840344),(590219198,30840417),(590220585,30840488),(590221934,30840546),(590223036,30840607),(590224195,30840658),(590225164,30840701),(590225981,30840745),(590226817,30840791),(590227691,30840829),(590228413,30840867),(590229135,30840901),(590229781,30840930),(590230332,30840953),(590230769,30840976),(590231206,30840999),(590231643,30841018),(590232004,30841041),(590232441,30841060),(590232802,30841074),(590233068,30841089),(590233353,30841107),(590233695,30841121),(590233961,30841138),(590234284,30841152),(590234550,30841169),(590234873,30841184),(590235158,30841202),(590235500,30841221),(590235861,30841234),(590236108,30841243),(590236279,30841251),(590236431,30841258),(590236564,30841266),(590236716,30841279),(590236963,30841288),(590237134,30841297),(590237305,30841301),(590237381,30841304),(590237438,30841307),(590237495,30841309),(590237533,30841310)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked19 : AllRanks ranks19 :=
  ⟨rank19_1.ge, rank19_2.ge, rank19_3.ge, rank19_4.ge, rank19_5.ge, rank19_6.ge, rank19_7.ge, rank19_8.ge, rank19_9.ge, rank19_10.ge, rank19_11.ge, rank19_12.ge, rank19_13.ge, rank19_14.ge, rank19_15.ge, rank19_16.ge, rank19_17.ge, rank19_18.ge, rank19_19.ge, rank19_20.ge, rank19_21.ge, rank19_22.ge, rank19_23.ge, rank19_24.ge, rank19_25.ge, rank19_26.ge, rank19_27.ge, rank19_28.ge, rank19_29.ge, rank19_30.ge, rank19_31.ge, rank19_32.ge, rank19_33.ge, rank19_34.ge, rank19_35.ge, rank19_36.ge, rank19_37.ge, rank19_38.ge, rank19_39.ge, rank19_40.ge, rank19_41.ge, rank19_42.ge, rank19_43.ge, rank19_44.ge, rank19_45.ge, rank19_46.ge, rank19_47.ge, rank19_48.ge, rank19_49.ge, rank19_50.ge, rank19_51.ge, rank19_52.ge, rank19_53.ge, rank19_54.ge, rank19_55.ge, rank19_56.ge, rank19_57.ge, rank19_58.ge, rank19_59.ge, rank19_60.ge, rank19_61.ge, rank19_62.ge, rank19_63.ge, rank19_64.ge, rank19_65.ge, rank19_66.ge, rank19_67.ge, rank19_68.ge, rank19_69.ge, rank19_70.ge, rank19_71.ge, rank19_72.ge, rank19_73.ge, rank19_74.ge, rank19_75.ge, rank19_76.ge, rank19_77.ge, rank19_78.ge, rank19_79.ge, rank19_80.ge, rank19_81.ge, rank19_82.ge, rank19_83.ge, rank19_84.ge, rank19_85.ge, rank19_86.ge, rank19_87.ge, rank19_88.ge, rank19_89.ge, rank19_90.ge, rank19_91.ge, rank19_92.ge, rank19_93.ge, rank19_94.ge, rank19_95.ge, rank19_96.ge, rank19_97.ge, rank19_98.ge, rank19_99.ge, rank19_100.ge, rank19_101.ge, rank19_102.ge, rank19_103.ge, rank19_104.ge, rank19_105.ge, rank19_106.ge, rank19_107.ge, rank19_108.ge, rank19_109.ge, rank19_110.ge, rank19_111.ge, rank19_112.ge, rank19_113.ge, rank19_114.ge, rank19_115.ge, rank19_116.ge, rank19_117.ge, rank19_118.ge, rank19_119.ge, rank19_120.ge, rank19_121.ge, rank19_122.ge, rank19_123.ge, rank19_124.ge, rank19_125.ge, rank19_126.ge, rank19_127.ge, rank19_128.ge, rank19_129.ge, rank19_130.ge, rank19_131.ge, rank19_132.ge, rank19_133.ge, rank19_134.ge, rank19_135.ge, rank19_136.ge, rank19_137.ge, rank19_138.ge, rank19_139.ge, rank19_140.ge, rank19_141.ge, rank19_142.ge, rank19_143.ge, rank19_144.ge, rank19_145.ge, rank19_146.ge, rank19_147.ge, rank19_148.ge, rank19_149.ge, rank19_150.ge, rank19_151.ge, rank19_152.ge, rank19_153.ge, rank19_154.ge, rank19_155.ge, rank19_156.ge, rank19_157.ge, rank19_158.ge, rank19_159.ge, rank19_160.ge, rank19_161.ge, rank19_162.ge, rank19_163.ge, rank19_164.ge, rank19_165.ge, rank19_166.ge, rank19_167.ge, rank19_168.ge, rank19_169.ge, rank19_170.ge, rank19_171.ge, rank19_172.ge, rank19_173.ge, rank19_174.ge, rank19_175.ge, rank19_176.ge, rank19_177.ge, rank19_178.ge, rank19_179.ge, rank19_180.ge, rank19_181.ge, rank19_182.ge, rank19_183.ge, rank19_184.ge, rank19_185.ge, rank19_186.ge, rank19_187.ge, rank19_188.ge, rank19_189.ge, rank19_190.ge, rank19_191.ge, rank19_192.ge, rank19_193.ge, rank19_194.ge, rank19_195.ge, rank19_196.ge, rank19_197.ge, rank19_198.ge, rank19_199.ge, rank19_200.ge, rank19_201.ge, rank19_202.ge, rank19_203.ge, rank19_204.ge, rank19_205.ge, rank19_206.ge, rank19_207.ge, rank19_208.ge, rank19_209.ge, rank19_210.ge, rank19_211.ge, rank19_212.ge, rank19_213.ge, rank19_214.ge, rank19_215.ge, rank19_216.ge, rank19_217.ge, rank19_218.ge, rank19_219.ge, rank19_220.ge, rank19_221.ge, rank19_222.ge, rank19_223.ge, rank19_224.ge, rank19_225.ge, rank19_226.ge, rank19_227.ge, rank19_228.ge, rank19_229.ge, rank19_230.ge, rank19_231.ge, trivial⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slope19 : 30841311 ≤ (step 19)^[850] 1 :=
  certifiedRanks values19 ranks19 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (allRanks_sound checked19)

end W854.Slope19Trajectory

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R2_H2_R1.H1 :=
  W854.Slope19Trajectory.slope19
