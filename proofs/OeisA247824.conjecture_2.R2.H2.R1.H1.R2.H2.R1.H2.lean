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



/-! Slope-18 prime ranks from the same segmented sieve, sieving primes below 15414. -/

namespace W854.Slope18Ranks
open H2Masks H2SegT H2TargetOrd H2TargetRank W854.RankBlocks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def primesTable : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973,10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169,10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357,10369,10391,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10501,10513,10529,10531,10559,10567,10589,10597,10601,10607,10613,10627,10631,10639,10651,10657,10663,10667,10687,10691,10709,10711,10723,10729,10733,10739,10753,10771,10781,10789,10799,10831,10837,10847,10853,10859,10861,10867,10883,10889,10891,10903,10909,10937,10939,10949,10957,10973,10979,10987,10993,11003,11027,11047,11057,11059,11069,11071,11083,11087,11093,11113,11117,11119,11131,11149,11159,11161,11171,11173,11177,11197,11213,11239,11243,11251,11257,11261,11273,11279,11287,11299,11311,11317,11321,11329,11351,11353,11369,11383,11393,11399,11411,11423,11437,11443,11447,11467,11471,11483,11489,11491,11497,11503,11519,11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681,11689,11699,11701,11717,11719,11731,11743,11777,11779,11783,11789,11801,11807,11813,11821,11827,11831,11833,11839,11863,11867,11887,11897,11903,11909,11923,11927,11933,11939,11941,11953,11959,11969,11971,11981,11987,12007,12011,12037,12041,12043,12049,12071,12073,12097,12101,12107,12109,12113,12119,12143,12149,12157,12161,12163,12197,12203,12211,12227,12239,12241,12251,12253,12263,12269,12277,12281,12289,12301,12323,12329,12343,12347,12373,12377,12379,12391,12401,12409,12413,12421,12433,12437,12451,12457,12473,12479,12487,12491,12497,12503,12511,12517,12527,12539,12541,12547,12553,12569,12577,12583,12589,12601,12611,12613,12619,12637,12641,12647,12653,12659,12671,12689,12697,12703,12713,12721,12739,12743,12757,12763,12781,12791,12799,12809,12821,12823,12829,12841,12853,12889,12893,12899,12907,12911,12917,12919,12923,12941,12953,12959,12967,12973,12979,12983,13001,13003,13007,13009,13033,13037,13043,13049,13063,13093,13099,13103,13109,13121,13127,13147,13151,13159,13163,13171,13177,13183,13187,13217,13219,13229,13241,13249,13259,13267,13291,13297,13309,13313,13327,13331,13337,13339,13367,13381,13397,13399,13411,13417,13421,13441,13451,13457,13463,13469,13477,13487,13499,13513,13523,13537,13553,13567,13577,13591,13597,13613,13619,13627,13633,13649,13669,13679,13681,13687,13691,13693,13697,13709,13711,13721,13723,13729,13751,13757,13759,13763,13781,13789,13799,13807,13829,13831,13841,13859,13873,13877,13879,13883,13901,13903,13907,13913,13921,13931,13933,13963,13967,13997,13999,14009,14011,14029,14033,14051,14057,14071,14081,14083,14087,14107,14143,14149,14153,14159,14173,14177,14197,14207,14221,14243,14249,14251,14281,14293,14303,14321,14323,14327,14341,14347,14369,14387,14389,14401,14407,14411,14419,14423,14431,14437,14447,14449,14461,14479,14489,14503,14519,14533,14537,14543,14549,14551,14557,14561,14563,14591,14593,14621,14627,14629,14633,14639,14653,14657,14669,14683,14699,14713,14717,14723,14731,14737,14741,14747,14753,14759,14767,14771,14779,14783,14797,14813,14821,14827,14831,14843,14851,14867,14869,14879,14887,14891,14897,14923,14929,14939,14947,14951,14957,14969,14983,15013,15017,15031,15053,15061,15073,15077,15083,15091,15101,15107,15121,15131,15137,15139,15149,15161,15173,15187,15193,15199,15217,15227,15233,15241,15259,15263,15269,15271,15277,15287,15289,15299,15307,15313,15319,15329,15331,15349,15359,15361,15373,15377,15383,15391,15401,15413]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primesTable_eq : primesTable = primes 15413 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primeList : PrimeList (15414 - 1) primesTable := by
  rw [primesTable_eq]
  exact primes_ok (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basePrimes : Nat.primeCounting (15414-1) = 1801 :=
  (primeCount_list primeList).trans (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev Checked (start base : ℕ) (queries : List (ℕ × ℕ)) : Prop :=
  validRows 262144 (segTab start 262144 primesTable) base queries = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary {start base stop endCount : ℕ} {queries : List (ℕ × ℕ)}
    (anchor : Fc 15414 start = base) (ok : Checked start base queries)
    (row : (262144, endCount) ∈ queries := by decide)
    (index : start + 262144 = stop := by decide) : Fc 15414 stop = endCount := by
  rw [← index]
  exact readBlock primeList (by decide) (by decide) anchor ok (262144, endCount) row

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point {start base arg n : ℕ} {queries : List (ℕ × ℕ)} (t f : ℕ)
    (anchor : Fc 15414 start = base) (ok : Checked start base queries)
    (row : (t, f) ∈ queries := by decide)
    (index : start + t = arg / 2 := by decide) (pos : 0 < arg := by decide)
    (lower : 15414 ≤ arg := by decide) (upper : arg - 1 < 15414^2 := by decide)
    (count : f + 1801 - 1 = n := by decide) : Nat.primeCounting' arg = n := by
  have hf : Fc 15414 (arg / 2) = f := index ▸ readBlock primeList (by decide) (by decide)
    anchor ok (t, f) row
  exact (strictRank (k := 15414) (by decide) pos upper lower hf basePrimes).trans count

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary0 : Fc 15414 0 = 0 := by simp [Fc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q0 : List (ℕ × ℕ) := [(262144,41590)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok0 : PLift (Checked 0 0 q0) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok0 : Checked 0 0 q0 := certificate_ok0.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary1 : Fc 15414 262144 = 41590 := boundary boundary0 ok0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q1 : List (ℕ × ℕ) := [(262144,80225)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok1 : PLift (Checked 262144 41590 q1) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok1 : Checked 262144 41590 q1 := certificate_ok1.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary2 : Fc 15414 524288 = 80225 := boundary boundary1 ok1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q2 : List (ℕ × ℕ) := [(262144,117468)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok2 : PLift (Checked 524288 80225 q2) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok2 : Checked 524288 80225 q2 := certificate_ok2.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary3 : Fc 15414 786432 = 117468 := boundary boundary2 ok2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q3 : List (ℕ × ℕ) := [(262144,153811)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok3 : PLift (Checked 786432 117468 q3) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok3 : Checked 786432 117468 q3 := certificate_ok3.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary4 : Fc 15414 1048576 = 153811 := boundary boundary3 ok3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q4 : List (ℕ × ℕ) := [(262144,189508)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok4 : PLift (Checked 1048576 153811 q4) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok4 : Checked 1048576 153811 q4 := certificate_ok4.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary5 : Fc 15414 1310720 = 189508 := boundary boundary4 ok4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q5 : List (ℕ × ℕ) := [(154528,210358),(262144,224749)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok5 : PLift (Checked 1310720 189508 q5) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok5 : Checked 1310720 189508 q5 := certificate_ok5.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary6 : Fc 15414 1572864 = 224749 := boundary boundary5 ok5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q6 : List (ℕ × ℕ) := [(262144,259578)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok6 : PLift (Checked 1572864 224749 q6) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok6 : Checked 1572864 224749 q6 := certificate_ok6.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary7 : Fc 15414 1835008 = 259578 := boundary boundary6 ok6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q7 : List (ℕ × ℕ) := [(262144,294147)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok7 : PLift (Checked 1835008 259578 q7) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok7 : Checked 1835008 259578 q7 := certificate_ok7.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary8 : Fc 15414 2097152 = 294147 := boundary boundary7 ok7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q8 : List (ℕ × ℕ) := [(262144,328377)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok8 : PLift (Checked 2097152 294147 q8) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok8 : Checked 2097152 294147 q8 := certificate_ok8.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary9 : Fc 15414 2359296 = 328377 := boundary boundary8 ok8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q9 : List (ℕ × ℕ) := [(262144,362395)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok9 : PLift (Checked 2359296 328377 q9) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok9 : Checked 2359296 328377 q9 := certificate_ok9.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary10 : Fc 15414 2621440 = 362395 := boundary boundary9 ok9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q10 : List (ℕ × ℕ) := [(262144,396106)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok10 : PLift (Checked 2621440 362395 q10) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok10 : Checked 2621440 362395 q10 := certificate_ok10.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary11 : Fc 15414 2883584 = 396106 := boundary boundary10 ok10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q11 : List (ℕ × ℕ) := [(262144,429702)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok11 : PLift (Checked 2883584 396106 q11) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok11 : Checked 2883584 396106 q11 := certificate_ok11.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary12 : Fc 15414 3145728 = 429702 := boundary boundary11 ok11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q12 : List (ℕ × ℕ) := [(228942,458870),(262144,463081)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok12 : PLift (Checked 3145728 429702 q12) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok12 : Checked 3145728 429702 q12 := certificate_ok12.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary13 : Fc 15414 3407872 = 463081 := boundary boundary12 ok12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q13 : List (ℕ × ℕ) := [(262144,496377)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok13 : PLift (Checked 3407872 463081 q13) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok13 : Checked 3407872 463081 q13 := certificate_ok13.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary14 : Fc 15414 3670016 = 496377 := boundary boundary13 ok13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q14 : List (ℕ × ℕ) := [(262144,529452)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok14 : PLift (Checked 3670016 496377 q14) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok14 : Checked 3670016 496377 q14 := certificate_ok14.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary15 : Fc 15414 3932160 = 529452 := boundary boundary14 ok14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q15 : List (ℕ × ℕ) := [(262144,562363)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok15 : PLift (Checked 3932160 529452 q15) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok15 : Checked 3932160 529452 q15 := certificate_ok15.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary16 : Fc 15414 4194304 = 562363 := boundary boundary15 ok15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q16 : List (ℕ × ℕ) := [(262144,595216)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok16 : PLift (Checked 4194304 562363 q16) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok16 : Checked 4194304 562363 q16 := certificate_ok16.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary17 : Fc 15414 4456448 = 595216 := boundary boundary16 ok16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q17 : List (ℕ × ℕ) := [(262144,627886)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok17 : PLift (Checked 4456448 595216 q17) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok17 : Checked 4456448 595216 q17 := certificate_ok17.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary18 : Fc 15414 4718592 = 627886 := boundary boundary17 ok17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q18 : List (ℕ × ℕ) := [(262144,660426)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok18 : PLift (Checked 4718592 627886 q18) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok18 : Checked 4718592 627886 q18 := certificate_ok18.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary19 : Fc 15414 4980736 = 660426 := boundary boundary18 ok18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q19 : List (ℕ × ℕ) := [(262144,692916)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok19 : PLift (Checked 4980736 660426 q19) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok19 : Checked 4980736 660426 q19 := certificate_ok19.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary20 : Fc 15414 5242880 = 692916 := boundary boundary19 ok19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q20 : List (ℕ × ℕ) := [(262144,725328)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok20 : PLift (Checked 5242880 692916 q20) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok20 : Checked 5242880 692916 q20 := certificate_ok20.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary21 : Fc 15414 5505024 = 725328 := boundary boundary20 ok20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q21 : List (ℕ × ℕ) := [(106254,738457),(262144,757601)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok21 : PLift (Checked 5505024 725328 q21) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok21 : Checked 5505024 725328 q21 := certificate_ok21.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary22 : Fc 15414 5767168 = 757601 := boundary boundary21 ok21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q22 : List (ℕ × ℕ) := [(262144,789852)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok22 : PLift (Checked 5767168 757601 q22) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok22 : Checked 5767168 757601 q22 := certificate_ok22.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary23 : Fc 15414 6029312 = 789852 := boundary boundary22 ok22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q23 : List (ℕ × ℕ) := [(262144,821949)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok23 : PLift (Checked 6029312 789852 q23) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok23 : Checked 6029312 789852 q23 := certificate_ok23.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary24 : Fc 15414 6291456 = 821949 := boundary boundary23 ok23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q24 : List (ℕ × ℕ) := [(262144,853932)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok24 : PLift (Checked 6291456 821949 q24) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok24 : Checked 6291456 821949 q24 := certificate_ok24.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary25 : Fc 15414 6553600 = 853932 := boundary boundary24 ok24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q25 : List (ℕ × ℕ) := [(262144,885842)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok25 : PLift (Checked 6553600 853932 q25) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok25 : Checked 6553600 853932 q25 := certificate_ok25.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary26 : Fc 15414 6815744 = 885842 := boundary boundary25 ok25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q26 : List (ℕ × ℕ) := [(262144,917752)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok26 : PLift (Checked 6815744 885842 q26) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok26 : Checked 6815744 885842 q26 := certificate_ok26.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary27 : Fc 15414 7077888 = 917752 := boundary boundary26 ok26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q27 : List (ℕ × ℕ) := [(262144,949551)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok27 : PLift (Checked 7077888 917752 q27) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok27 : Checked 7077888 917752 q27 := certificate_ok27.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary28 : Fc 15414 7340032 = 949551 := boundary boundary27 ok27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q28 : List (ℕ × ℕ) := [(262144,981229)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok28 : PLift (Checked 7340032 949551 q28) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok28 : Checked 7340032 949551 q28 := certificate_ok28.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary29 : Fc 15414 7602176 = 981229 := boundary boundary28 ok28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q29 : List (ℕ × ℕ) := [(262144,1012933)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok29 : PLift (Checked 7602176 981229 q29) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok29 : Checked 7602176 981229 q29 := certificate_ok29.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary30 : Fc 15414 7864320 = 1012933 := boundary boundary29 ok29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q30 : List (ℕ × ℕ) := [(262144,1044524)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok30 : PLift (Checked 7864320 1012933 q30) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok30 : Checked 7864320 1012933 q30 := certificate_ok30.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary31 : Fc 15414 8126464 = 1044524 := boundary boundary30 ok30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q31 : List (ℕ × ℕ) := [(1097,1044662),(262144,1076071)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok31 : PLift (Checked 8126464 1044524 q31) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok31 : Checked 8126464 1044524 q31 := certificate_ok31.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary32 : Fc 15414 8388608 = 1076071 := boundary boundary31 ok31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q32 : List (ℕ × ℕ) := [(262144,1107576)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok32 : PLift (Checked 8388608 1076071 q32) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok32 : Checked 8388608 1076071 q32 := certificate_ok32.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary33 : Fc 15414 8650752 = 1107576 := boundary boundary32 ok32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q33 : List (ℕ × ℕ) := [(262144,1139079)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok33 : PLift (Checked 8650752 1107576 q33) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok33 : Checked 8650752 1107576 q33 := certificate_ok33.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary34 : Fc 15414 8912896 = 1139079 := boundary boundary33 ok33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q34 : List (ℕ × ℕ) := [(262144,1170467)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok34 : PLift (Checked 8912896 1139079 q34) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok34 : Checked 8912896 1139079 q34 := certificate_ok34.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary35 : Fc 15414 9175040 = 1170467 := boundary boundary34 ok34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q35 : List (ℕ × ℕ) := [(262144,1201769)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok35 : PLift (Checked 9175040 1170467 q35) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok35 : Checked 9175040 1170467 q35 := certificate_ok35.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary36 : Fc 15414 9437184 = 1201769 := boundary boundary35 ok35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q36 : List (ℕ × ℕ) := [(262144,1232998)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok36 : PLift (Checked 9437184 1201769 q36) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok36 : Checked 9437184 1201769 q36 := certificate_ok36.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary37 : Fc 15414 9699328 = 1232998 := boundary boundary36 ok36

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q37 : List (ℕ × ℕ) := [(262144,1264211)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok37 : PLift (Checked 9699328 1232998 q37) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok37 : Checked 9699328 1232998 q37 := certificate_ok37.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary38 : Fc 15414 9961472 = 1264211 := boundary boundary37 ok37

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q38 : List (ℕ × ℕ) := [(262144,1295306)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok38 : PLift (Checked 9961472 1264211 q38) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok38 : Checked 9961472 1264211 q38 := certificate_ok38.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary39 : Fc 15414 10223616 = 1295306 := boundary boundary38 ok38

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q39 : List (ℕ × ℕ) := [(262144,1326430)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok39 : PLift (Checked 10223616 1295306 q39) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok39 : Checked 10223616 1295306 q39 := certificate_ok39.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary40 : Fc 15414 10485760 = 1326430 := boundary boundary39 ok39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q40 : List (ℕ × ℕ) := [(262144,1357582)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok40 : PLift (Checked 10485760 1326430 q40) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok40 : Checked 10485760 1326430 q40 := certificate_ok40.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary41 : Fc 15414 10747904 = 1357582 := boundary boundary40 ok40

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q41 : List (ℕ × ℕ) := [(135502,1373613),(262144,1388639)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok41 : PLift (Checked 10747904 1357582 q41) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok41 : Checked 10747904 1357582 q41 := certificate_ok41.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary42 : Fc 15414 11010048 = 1388639 := boundary boundary41 ok41

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q42 : List (ℕ × ℕ) := [(262144,1419484)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok42 : PLift (Checked 11010048 1388639 q42) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok42 : Checked 11010048 1388639 q42 := certificate_ok42.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary43 : Fc 15414 11272192 = 1419484 := boundary boundary42 ok42

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q43 : List (ℕ × ℕ) := [(262144,1450513)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok43 : PLift (Checked 11272192 1419484 q43) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok43 : Checked 11272192 1419484 q43 := certificate_ok43.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary44 : Fc 15414 11534336 = 1450513 := boundary boundary43 ok43

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q44 : List (ℕ × ℕ) := [(262144,1481373)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok44 : PLift (Checked 11534336 1450513 q44) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok44 : Checked 11534336 1450513 q44 := certificate_ok44.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary45 : Fc 15414 11796480 = 1481373 := boundary boundary44 ok44

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q45 : List (ℕ × ℕ) := [(262144,1512222)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok45 : PLift (Checked 11796480 1481373 q45) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok45 : Checked 11796480 1481373 q45 := certificate_ok45.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary46 : Fc 15414 12058624 = 1512222 := boundary boundary45 ok45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q46 : List (ℕ × ℕ) := [(262144,1543078)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok46 : PLift (Checked 12058624 1512222 q46) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok46 : Checked 12058624 1512222 q46 := certificate_ok46.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary47 : Fc 15414 12320768 = 1543078 := boundary boundary46 ok46

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q47 : List (ℕ × ℕ) := [(262144,1573861)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok47 : PLift (Checked 12320768 1543078 q47) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok47 : Checked 12320768 1543078 q47 := certificate_ok47.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary48 : Fc 15414 12582912 = 1573861 := boundary boundary47 ok47

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q48 : List (ℕ × ℕ) := [(262144,1604510)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok48 : PLift (Checked 12582912 1573861 q48) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok48 : Checked 12582912 1573861 q48 := certificate_ok48.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary49 : Fc 15414 12845056 = 1604510 := boundary boundary48 ok48

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q49 : List (ℕ × ℕ) := [(262144,1635254)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok49 : PLift (Checked 12845056 1604510 q49) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok49 : Checked 12845056 1604510 q49 := certificate_ok49.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary50 : Fc 15414 13107200 = 1635254 := boundary boundary49 ok49

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q50 : List (ℕ × ℕ) := [(262144,1665976)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok50 : PLift (Checked 13107200 1635254 q50) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok50 : Checked 13107200 1635254 q50 := certificate_ok50.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary51 : Fc 15414 13369344 = 1665976 := boundary boundary50 ok50

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q51 : List (ℕ × ℕ) := [(262144,1696616)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok51 : PLift (Checked 13369344 1665976 q51) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok51 : Checked 13369344 1665976 q51 := certificate_ok51.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary52 : Fc 15414 13631488 = 1696616 := boundary boundary51 ok51

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q52 : List (ℕ × ℕ) := [(212477,1721414),(262144,1727240)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok52 : PLift (Checked 13631488 1696616 q52) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok52 : Checked 13631488 1696616 q52 := certificate_ok52.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary53 : Fc 15414 13893632 = 1727240 := boundary boundary52 ok52

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q53 : List (ℕ × ℕ) := [(262144,1757851)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok53 : PLift (Checked 13893632 1727240 q53) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok53 : Checked 13893632 1727240 q53 := certificate_ok53.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary54 : Fc 15414 14155776 = 1757851 := boundary boundary53 ok53

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q54 : List (ℕ × ℕ) := [(262144,1788308)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok54 : PLift (Checked 14155776 1757851 q54) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok54 : Checked 14155776 1757851 q54 := certificate_ok54.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary55 : Fc 15414 14417920 = 1788308 := boundary boundary54 ok54

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q55 : List (ℕ × ℕ) := [(262144,1818845)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok55 : PLift (Checked 14417920 1788308 q55) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok55 : Checked 14417920 1788308 q55 := certificate_ok55.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary56 : Fc 15414 14680064 = 1818845 := boundary boundary55 ok55

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q56 : List (ℕ × ℕ) := [(262144,1849280)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok56 : PLift (Checked 14680064 1818845 q56) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok56 : Checked 14680064 1818845 q56 := certificate_ok56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary57 : Fc 15414 14942208 = 1849280 := boundary boundary56 ok56

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q57 : List (ℕ × ℕ) := [(262144,1879920)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok57 : PLift (Checked 14942208 1849280 q57) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok57 : Checked 14942208 1849280 q57 := certificate_ok57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary58 : Fc 15414 15204352 = 1879920 := boundary boundary57 ok57

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q58 : List (ℕ × ℕ) := [(262144,1910354)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok58 : PLift (Checked 15204352 1879920 q58) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok58 : Checked 15204352 1879920 q58 := certificate_ok58.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary59 : Fc 15414 15466496 = 1910354 := boundary boundary58 ok58

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q59 : List (ℕ × ℕ) := [(262144,1940584)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok59 : PLift (Checked 15466496 1910354 q59) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok59 : Checked 15466496 1910354 q59 := certificate_ok59.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary60 : Fc 15414 15728640 = 1940584 := boundary boundary59 ok59

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q60 : List (ℕ × ℕ) := [(262144,1970941)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok60 : PLift (Checked 15728640 1940584 q60) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok60 : Checked 15728640 1940584 q60 := certificate_ok60.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary61 : Fc 15414 15990784 = 1970941 := boundary boundary60 ok60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q61 : List (ℕ × ℕ) := [(262144,2001291)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok61 : PLift (Checked 15990784 1970941 q61) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok61 : Checked 15990784 1970941 q61 := certificate_ok61.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary62 : Fc 15414 16252928 = 2001291 := boundary boundary61 ok61

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q62 : List (ℕ × ℕ) := [(262144,2031599)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok62 : PLift (Checked 16252928 2001291 q62) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok62 : Checked 16252928 2001291 q62 := certificate_ok62.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary63 : Fc 15414 16515072 = 2031599 := boundary boundary62 ok62

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q63 : List (ℕ × ℕ) := [(262144,2061889)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok63 : PLift (Checked 16515072 2031599 q63) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok63 : Checked 16515072 2031599 q63 := certificate_ok63.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary64 : Fc 15414 16777216 = 2061889 := boundary boundary63 ok63

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q64 : List (ℕ × ℕ) := [(196958,2084631),(262144,2092062)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok64 : PLift (Checked 16777216 2061889 q64) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok64 : Checked 16777216 2061889 q64 := certificate_ok64.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary65 : Fc 15414 17039360 = 2092062 := boundary boundary64 ok64

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q65 : List (ℕ × ℕ) := [(262144,2122172)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok65 : PLift (Checked 17039360 2092062 q65) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok65 : Checked 17039360 2092062 q65 := certificate_ok65.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary66 : Fc 15414 17301504 = 2122172 := boundary boundary65 ok65

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q66 : List (ℕ × ℕ) := [(262144,2152252)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok66 : PLift (Checked 17301504 2122172 q66) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok66 : Checked 17301504 2122172 q66 := certificate_ok66.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary67 : Fc 15414 17563648 = 2152252 := boundary boundary66 ok66

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q67 : List (ℕ × ℕ) := [(262144,2182455)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok67 : PLift (Checked 17563648 2152252 q67) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok67 : Checked 17563648 2152252 q67 := certificate_ok67.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary68 : Fc 15414 17825792 = 2182455 := boundary boundary67 ok67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q68 : List (ℕ × ℕ) := [(262144,2212555)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok68 : PLift (Checked 17825792 2182455 q68) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok68 : Checked 17825792 2182455 q68 := certificate_ok68.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary69 : Fc 15414 18087936 = 2212555 := boundary boundary68 ok68

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q69 : List (ℕ × ℕ) := [(262144,2242681)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok69 : PLift (Checked 18087936 2212555 q69) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok69 : Checked 18087936 2212555 q69 := certificate_ok69.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary70 : Fc 15414 18350080 = 2242681 := boundary boundary69 ok69

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q70 : List (ℕ × ℕ) := [(262144,2272783)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok70 : PLift (Checked 18350080 2242681 q70) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok70 : Checked 18350080 2242681 q70 := certificate_ok70.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary71 : Fc 15414 18612224 = 2272783 := boundary boundary70 ok70

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q71 : List (ℕ × ℕ) := [(262144,2302855)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok71 : PLift (Checked 18612224 2272783 q71) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok71 : Checked 18612224 2272783 q71 := certificate_ok71.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary72 : Fc 15414 18874368 = 2302855 := boundary boundary71 ok71

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q72 : List (ℕ × ℕ) := [(262144,2332918)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok72 : PLift (Checked 18874368 2302855 q72) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok72 : Checked 18874368 2302855 q72 := certificate_ok72.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary73 : Fc 15414 19136512 = 2332918 := boundary boundary72 ok72

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q73 : List (ℕ × ℕ) := [(262144,2362989)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok73 : PLift (Checked 19136512 2332918 q73) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok73 : Checked 19136512 2332918 q73 := certificate_ok73.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary74 : Fc 15414 19398656 = 2362989 := boundary boundary73 ok73

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q74 : List (ℕ × ℕ) := [(262144,2393090)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok74 : PLift (Checked 19398656 2362989 q74) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok74 : Checked 19398656 2362989 q74 := certificate_ok74.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary75 : Fc 15414 19660800 = 2393090 := boundary boundary74 ok74

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q75 : List (ℕ × ℕ) := [(262144,2423107)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok75 : PLift (Checked 19660800 2393090 q75) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok75 : Checked 19660800 2393090 q75 := certificate_ok75.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary76 : Fc 15414 19922944 = 2423107 := boundary boundary75 ok75

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q76 : List (ℕ × ℕ) := [(262144,2453058)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok76 : PLift (Checked 19922944 2423107 q76) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok76 : Checked 19922944 2423107 q76 := certificate_ok76.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary77 : Fc 15414 20185088 = 2453058 := boundary boundary76 ok76

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q77 : List (ℕ × ℕ) := [(58039,2459662),(262144,2482975)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok77 : PLift (Checked 20185088 2453058 q77) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok77 : Checked 20185088 2453058 q77 := certificate_ok77.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary78 : Fc 15414 20447232 = 2482975 := boundary boundary77 ok77

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q78 : List (ℕ × ℕ) := [(262144,2512794)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok78 : PLift (Checked 20447232 2482975 q78) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok78 : Checked 20447232 2482975 q78 := certificate_ok78.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary79 : Fc 15414 20709376 = 2512794 := boundary boundary78 ok78

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q79 : List (ℕ × ℕ) := [(262144,2542601)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok79 : PLift (Checked 20709376 2512794 q79) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok79 : Checked 20709376 2512794 q79 := certificate_ok79.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary80 : Fc 15414 20971520 = 2542601 := boundary boundary79 ok79

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q80 : List (ℕ × ℕ) := [(262144,2572497)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok80 : PLift (Checked 20971520 2542601 q80) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok80 : Checked 20971520 2542601 q80 := certificate_ok80.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary81 : Fc 15414 21233664 = 2572497 := boundary boundary80 ok80

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q81 : List (ℕ × ℕ) := [(262144,2602253)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok81 : PLift (Checked 21233664 2572497 q81) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok81 : Checked 21233664 2572497 q81 := certificate_ok81.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary82 : Fc 15414 21495808 = 2602253 := boundary boundary81 ok81

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q82 : List (ℕ × ℕ) := [(262144,2632105)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok82 : PLift (Checked 21495808 2602253 q82) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok82 : Checked 21495808 2602253 q82 := certificate_ok82.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary83 : Fc 15414 21757952 = 2632105 := boundary boundary82 ok82

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q83 : List (ℕ × ℕ) := [(262144,2661855)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok83 : PLift (Checked 21757952 2632105 q83) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok83 : Checked 21757952 2632105 q83 := certificate_ok83.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary84 : Fc 15414 22020096 = 2661855 := boundary boundary83 ok83

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q84 : List (ℕ × ℕ) := [(262144,2691593)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok84 : PLift (Checked 22020096 2661855 q84) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok84 : Checked 22020096 2661855 q84 := certificate_ok84.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary85 : Fc 15414 22282240 = 2691593 := boundary boundary84 ok84

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q85 : List (ℕ × ℕ) := [(262144,2721462)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok85 : PLift (Checked 22282240 2691593 q85) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok85 : Checked 22282240 2691593 q85 := certificate_ok85.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary86 : Fc 15414 22544384 = 2721462 := boundary boundary85 ok85

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q86 : List (ℕ × ℕ) := [(262144,2751324)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok86 : PLift (Checked 22544384 2721462 q86) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok86 : Checked 22544384 2721462 q86 := certificate_ok86.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary87 : Fc 15414 22806528 = 2751324 := boundary boundary86 ok86

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q87 : List (ℕ × ℕ) := [(262144,2781005)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok87 : PLift (Checked 22806528 2751324 q87) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok87 : Checked 22806528 2751324 q87 := certificate_ok87.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary88 : Fc 15414 23068672 = 2781005 := boundary boundary87 ok87

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q88 : List (ℕ × ℕ) := [(262144,2810709)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok88 : PLift (Checked 23068672 2781005 q88) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok88 : Checked 23068672 2781005 q88 := certificate_ok88.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary89 : Fc 15414 23330816 = 2810709 := boundary boundary88 ok88

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q89 : List (ℕ × ℕ) := [(262144,2840391)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok89 : PLift (Checked 23330816 2810709 q89) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok89 : Checked 23330816 2810709 q89 := certificate_ok89.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary90 : Fc 15414 23592960 = 2840391 := boundary boundary89 ok89

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q90 : List (ℕ × ℕ) := [(25446,2843260),(262144,2869970)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok90 : PLift (Checked 23592960 2840391 q90) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok90 : Checked 23592960 2840391 q90 := certificate_ok90.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary91 : Fc 15414 23855104 = 2869970 := boundary boundary90 ok90

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q91 : List (ℕ × ℕ) := [(262144,2899507)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok91 : PLift (Checked 23855104 2869970 q91) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok91 : Checked 23855104 2869970 q91 := certificate_ok91.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary92 : Fc 15414 24117248 = 2899507 := boundary boundary91 ok91

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q92 : List (ℕ × ℕ) := [(262144,2929083)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok92 : PLift (Checked 24117248 2899507 q92) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok92 : Checked 24117248 2899507 q92 := certificate_ok92.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary93 : Fc 15414 24379392 = 2929083 := boundary boundary92 ok92

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q93 : List (ℕ × ℕ) := [(262144,2958738)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok93 : PLift (Checked 24379392 2929083 q93) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok93 : Checked 24379392 2929083 q93 := certificate_ok93.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary94 : Fc 15414 24641536 = 2958738 := boundary boundary93 ok93

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q94 : List (ℕ × ℕ) := [(262144,2988435)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok94 : PLift (Checked 24641536 2958738 q94) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok94 : Checked 24641536 2958738 q94 := certificate_ok94.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary95 : Fc 15414 24903680 = 2988435 := boundary boundary94 ok94

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q95 : List (ℕ × ℕ) := [(262144,3018015)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok95 : PLift (Checked 24903680 2988435 q95) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok95 : Checked 24903680 2988435 q95 := certificate_ok95.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary96 : Fc 15414 25165824 = 3018015 := boundary boundary95 ok95

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q96 : List (ℕ × ℕ) := [(262144,3047625)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok96 : PLift (Checked 25165824 3018015 q96) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok96 : Checked 25165824 3018015 q96 := certificate_ok96.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary97 : Fc 15414 25427968 = 3047625 := boundary boundary96 ok96

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q97 : List (ℕ × ℕ) := [(262144,3077102)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok97 : PLift (Checked 25427968 3047625 q97) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok97 : Checked 25427968 3047625 q97 := certificate_ok97.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary98 : Fc 15414 25690112 = 3077102 := boundary boundary97 ok97

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q98 : List (ℕ × ℕ) := [(262144,3106670)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok98 : PLift (Checked 25690112 3077102 q98) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok98 : Checked 25690112 3077102 q98 := certificate_ok98.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary99 : Fc 15414 25952256 = 3106670 := boundary boundary98 ok98

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q99 : List (ℕ × ℕ) := [(262144,3136112)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok99 : PLift (Checked 25952256 3106670 q99) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok99 : Checked 25952256 3106670 q99 := certificate_ok99.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary100 : Fc 15414 26214400 = 3136112 := boundary boundary99 ok99

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q100 : List (ℕ × ℕ) := [(262144,3165611)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok100 : PLift (Checked 26214400 3136112 q100) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok100 : Checked 26214400 3136112 q100 := certificate_ok100.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary101 : Fc 15414 26476544 = 3165611 := boundary boundary100 ok100

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q101 : List (ℕ × ℕ) := [(262144,3195077)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok101 : PLift (Checked 26476544 3165611 q101) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok101 : Checked 26476544 3165611 q101 := certificate_ok101.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary102 : Fc 15414 26738688 = 3195077 := boundary boundary101 ok101

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q102 : List (ℕ × ℕ) := [(262144,3224489)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok102 : PLift (Checked 26738688 3195077 q102) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok102 : Checked 26738688 3195077 q102 := certificate_ok102.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary103 : Fc 15414 27000832 = 3224489 := boundary boundary102 ok102

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q103 : List (ℕ × ℕ) := [(69956,3232347),(262144,3253802)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok103 : PLift (Checked 27000832 3224489 q103) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok103 : Checked 27000832 3224489 q103 := certificate_ok103.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary104 : Fc 15414 27262976 = 3253802 := boundary boundary103 ok103

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q104 : List (ℕ × ℕ) := [(262144,3283231)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok104 : PLift (Checked 27262976 3253802 q104) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok104 : Checked 27262976 3253802 q104 := certificate_ok104.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary105 : Fc 15414 27525120 = 3283231 := boundary boundary104 ok104

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q105 : List (ℕ × ℕ) := [(262144,3312607)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok105 : PLift (Checked 27525120 3283231 q105) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok105 : Checked 27525120 3283231 q105 := certificate_ok105.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary106 : Fc 15414 27787264 = 3312607 := boundary boundary105 ok105

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q106 : List (ℕ × ℕ) := [(262144,3342085)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok106 : PLift (Checked 27787264 3312607 q106) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok106 : Checked 27787264 3312607 q106 := certificate_ok106.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary107 : Fc 15414 28049408 = 3342085 := boundary boundary106 ok106

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q107 : List (ℕ × ℕ) := [(262144,3371443)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok107 : PLift (Checked 28049408 3342085 q107) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok107 : Checked 28049408 3342085 q107 := certificate_ok107.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary108 : Fc 15414 28311552 = 3371443 := boundary boundary107 ok107

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q108 : List (ℕ × ℕ) := [(262144,3400904)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok108 : PLift (Checked 28311552 3371443 q108) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok108 : Checked 28311552 3371443 q108 := certificate_ok108.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary109 : Fc 15414 28573696 = 3400904 := boundary boundary108 ok108

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q109 : List (ℕ × ℕ) := [(262144,3430279)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok109 : PLift (Checked 28573696 3400904 q109) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok109 : Checked 28573696 3400904 q109 := certificate_ok109.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary110 : Fc 15414 28835840 = 3430279 := boundary boundary109 ok109

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q110 : List (ℕ × ℕ) := [(262144,3459503)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok110 : PLift (Checked 28835840 3430279 q110) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok110 : Checked 28835840 3430279 q110 := certificate_ok110.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary111 : Fc 15414 29097984 = 3459503 := boundary boundary110 ok110

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q111 : List (ℕ × ℕ) := [(262144,3488854)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok111 : PLift (Checked 29097984 3459503 q111) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok111 : Checked 29097984 3459503 q111 := certificate_ok111.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary112 : Fc 15414 29360128 = 3488854 := boundary boundary111 ok111

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q112 : List (ℕ × ℕ) := [(262144,3518116)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok112 : PLift (Checked 29360128 3488854 q112) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok112 : Checked 29360128 3488854 q112 := certificate_ok112.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary113 : Fc 15414 29622272 = 3518116 := boundary boundary112 ok112

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q113 : List (ℕ × ℕ) := [(262144,3547387)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok113 : PLift (Checked 29622272 3518116 q113) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok113 : Checked 29622272 3518116 q113 := certificate_ok113.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary114 : Fc 15414 29884416 = 3547387 := boundary boundary113 ok113

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q114 : List (ℕ × ℕ) := [(262144,3576636)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok114 : PLift (Checked 29884416 3547387 q114) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok114 : Checked 29884416 3547387 q114 := certificate_ok114.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary115 : Fc 15414 30146560 = 3576636 := boundary boundary114 ok114

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q115 : List (ℕ × ℕ) := [(262144,3605991)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok115 : PLift (Checked 30146560 3576636 q115) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok115 : Checked 30146560 3576636 q115 := certificate_ok115.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary116 : Fc 15414 30408704 = 3605991 := boundary boundary115 ok115

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q116 : List (ℕ × ℕ) := [(163867,3624288),(262144,3635140)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok116 : PLift (Checked 30408704 3605991 q116) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok116 : Checked 30408704 3605991 q116 := certificate_ok116.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary117 : Fc 15414 30670848 = 3635140 := boundary boundary116 ok116

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q117 : List (ℕ × ℕ) := [(262144,3664333)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok117 : PLift (Checked 30670848 3635140 q117) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok117 : Checked 30670848 3635140 q117 := certificate_ok117.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary118 : Fc 15414 30932992 = 3664333 := boundary boundary117 ok117

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q118 : List (ℕ × ℕ) := [(262144,3693596)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok118 : PLift (Checked 30932992 3664333 q118) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok118 : Checked 30932992 3664333 q118 := certificate_ok118.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary119 : Fc 15414 31195136 = 3693596 := boundary boundary118 ok118

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q119 : List (ℕ × ℕ) := [(262144,3722778)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok119 : PLift (Checked 31195136 3693596 q119) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok119 : Checked 31195136 3693596 q119 := certificate_ok119.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary120 : Fc 15414 31457280 = 3722778 := boundary boundary119 ok119

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q120 : List (ℕ × ℕ) := [(262144,3751956)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok120 : PLift (Checked 31457280 3722778 q120) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok120 : Checked 31457280 3722778 q120 := certificate_ok120.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary121 : Fc 15414 31719424 = 3751956 := boundary boundary120 ok120

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q121 : List (ℕ × ℕ) := [(262144,3781240)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok121 : PLift (Checked 31719424 3751956 q121) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok121 : Checked 31719424 3751956 q121 := certificate_ok121.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary122 : Fc 15414 31981568 = 3781240 := boundary boundary121 ok121

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q122 : List (ℕ × ℕ) := [(262144,3810378)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok122 : PLift (Checked 31981568 3781240 q122) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok122 : Checked 31981568 3781240 q122 := certificate_ok122.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary123 : Fc 15414 32243712 = 3810378 := boundary boundary122 ok122

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q123 : List (ℕ × ℕ) := [(262144,3839395)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok123 : PLift (Checked 32243712 3810378 q123) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok123 : Checked 32243712 3810378 q123 := certificate_ok123.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary124 : Fc 15414 32505856 = 3839395 := boundary boundary123 ok123

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q124 : List (ℕ × ℕ) := [(262144,3868566)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok124 : PLift (Checked 32505856 3839395 q124) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok124 : Checked 32505856 3839395 q124 := certificate_ok124.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary125 : Fc 15414 32768000 = 3868566 := boundary boundary124 ok124

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q125 : List (ℕ × ℕ) := [(262144,3897709)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok125 : PLift (Checked 32768000 3868566 q125) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok125 : Checked 32768000 3868566 q125 := certificate_ok125.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary126 : Fc 15414 33030144 = 3897709 := boundary boundary125 ok125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q126 : List (ℕ × ℕ) := [(262144,3926898)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok126 : PLift (Checked 33030144 3897709 q126) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok126 : Checked 33030144 3897709 q126 := certificate_ok126.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary127 : Fc 15414 33292288 = 3926898 := boundary boundary126 ok126

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q127 : List (ℕ × ℕ) := [(262144,3956009)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok127 : PLift (Checked 33292288 3926898 q127) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok127 : Checked 33292288 3926898 q127 := certificate_ok127.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary128 : Fc 15414 33554432 = 3956009 := boundary boundary127 ok127

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q128 : List (ℕ × ℕ) := [(262144,3985142)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok128 : PLift (Checked 33554432 3956009 q128) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok128 : Checked 33554432 3956009 q128 := certificate_ok128.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary129 : Fc 15414 33816576 = 3985142 := boundary boundary128 ok128

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q129 : List (ℕ × ℕ) := [(262144,4014243)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok129 : PLift (Checked 33816576 3985142 q129) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok129 : Checked 33816576 3985142 q129 := certificate_ok129.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary130 : Fc 15414 34078720 = 4014243 := boundary boundary129 ok129

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q130 : List (ℕ × ℕ) := [(21320,4016599),(262144,4043261)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok130 : PLift (Checked 34078720 4014243 q130) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok130 : Checked 34078720 4014243 q130 := certificate_ok130.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary131 : Fc 15414 34340864 = 4043261 := boundary boundary130 ok130

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q131 : List (ℕ × ℕ) := [(262144,4072243)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok131 : PLift (Checked 34340864 4043261 q131) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok131 : Checked 34340864 4043261 q131 := certificate_ok131.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary132 : Fc 15414 34603008 = 4072243 := boundary boundary131 ok131

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q132 : List (ℕ × ℕ) := [(262144,4101402)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok132 : PLift (Checked 34603008 4072243 q132) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok132 : Checked 34603008 4072243 q132 := certificate_ok132.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary133 : Fc 15414 34865152 = 4101402 := boundary boundary132 ok132

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q133 : List (ℕ × ℕ) := [(262144,4130358)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok133 : PLift (Checked 34865152 4101402 q133) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok133 : Checked 34865152 4101402 q133 := certificate_ok133.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary134 : Fc 15414 35127296 = 4130358 := boundary boundary133 ok133

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q134 : List (ℕ × ℕ) := [(262144,4159348)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok134 : PLift (Checked 35127296 4130358 q134) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok134 : Checked 35127296 4130358 q134 := certificate_ok134.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary135 : Fc 15414 35389440 = 4159348 := boundary boundary134 ok134

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q135 : List (ℕ × ℕ) := [(262144,4188351)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok135 : PLift (Checked 35389440 4159348 q135) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok135 : Checked 35389440 4159348 q135 := certificate_ok135.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary136 : Fc 15414 35651584 = 4188351 := boundary boundary135 ok135

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q136 : List (ℕ × ℕ) := [(262144,4217349)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok136 : PLift (Checked 35651584 4188351 q136) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok136 : Checked 35651584 4188351 q136 := certificate_ok136.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary137 : Fc 15414 35913728 = 4217349 := boundary boundary136 ok136

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q137 : List (ℕ × ℕ) := [(262144,4246469)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok137 : PLift (Checked 35913728 4217349 q137) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok137 : Checked 35913728 4217349 q137 := certificate_ok137.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary138 : Fc 15414 36175872 = 4246469 := boundary boundary137 ok137

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q138 : List (ℕ × ℕ) := [(262144,4275386)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok138 : PLift (Checked 36175872 4246469 q138) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok138 : Checked 36175872 4246469 q138 := certificate_ok138.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary139 : Fc 15414 36438016 = 4275386 := boundary boundary138 ok138

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q139 : List (ℕ × ℕ) := [(262144,4304339)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok139 : PLift (Checked 36438016 4275386 q139) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok139 : Checked 36438016 4275386 q139 := certificate_ok139.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary140 : Fc 15414 36700160 = 4304339 := boundary boundary139 ok139

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q140 : List (ℕ × ℕ) := [(262144,4333311)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok140 : PLift (Checked 36700160 4304339 q140) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok140 : Checked 36700160 4304339 q140 := certificate_ok140.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary141 : Fc 15414 36962304 = 4333311 := boundary boundary140 ok140

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q141 : List (ℕ × ℕ) := [(262144,4362144)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok141 : PLift (Checked 36962304 4333311 q141) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok141 : Checked 36962304 4333311 q141 := certificate_ok141.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary142 : Fc 15414 37224448 = 4362144 := boundary boundary141 ok141

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q142 : List (ℕ × ℕ) := [(262144,4391040)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok142 : PLift (Checked 37224448 4362144 q142) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok142 : Checked 37224448 4362144 q142 := certificate_ok142.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary143 : Fc 15414 37486592 = 4391040 := boundary boundary142 ok142

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q143 : List (ℕ × ℕ) := [(144247,4406971),(262144,4420018)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok143 : PLift (Checked 37486592 4391040 q143) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok143 : Checked 37486592 4391040 q143 := certificate_ok143.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary144 : Fc 15414 37748736 = 4420018 := boundary boundary143 ok143

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q144 : List (ℕ × ℕ) := [(262144,4449022)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok144 : PLift (Checked 37748736 4420018 q144) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok144 : Checked 37748736 4420018 q144 := certificate_ok144.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary145 : Fc 15414 38010880 = 4449022 := boundary boundary144 ok144

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q145 : List (ℕ × ℕ) := [(262144,4477780)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok145 : PLift (Checked 38010880 4449022 q145) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok145 : Checked 38010880 4449022 q145 := certificate_ok145.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary146 : Fc 15414 38273024 = 4477780 := boundary boundary145 ok145

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q146 : List (ℕ × ℕ) := [(262144,4506605)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok146 : PLift (Checked 38273024 4477780 q146) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok146 : Checked 38273024 4477780 q146 := certificate_ok146.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary147 : Fc 15414 38535168 = 4506605 := boundary boundary146 ok146

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q147 : List (ℕ × ℕ) := [(262144,4535476)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok147 : PLift (Checked 38535168 4506605 q147) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok147 : Checked 38535168 4506605 q147 := certificate_ok147.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary148 : Fc 15414 38797312 = 4535476 := boundary boundary147 ok147

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q148 : List (ℕ × ℕ) := [(262144,4564307)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok148 : PLift (Checked 38797312 4535476 q148) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok148 : Checked 38797312 4535476 q148 := certificate_ok148.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary149 : Fc 15414 39059456 = 4564307 := boundary boundary148 ok148

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q149 : List (ℕ × ℕ) := [(262144,4593033)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok149 : PLift (Checked 39059456 4564307 q149) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok149 : Checked 39059456 4564307 q149 := certificate_ok149.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary150 : Fc 15414 39321600 = 4593033 := boundary boundary149 ok149

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q150 : List (ℕ × ℕ) := [(262144,4621885)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok150 : PLift (Checked 39321600 4593033 q150) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok150 : Checked 39321600 4593033 q150 := certificate_ok150.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary151 : Fc 15414 39583744 = 4621885 := boundary boundary150 ok150

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q151 : List (ℕ × ℕ) := [(262144,4650688)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok151 : PLift (Checked 39583744 4621885 q151) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok151 : Checked 39583744 4621885 q151 := certificate_ok151.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary152 : Fc 15414 39845888 = 4650688 := boundary boundary151 ok151

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q152 : List (ℕ × ℕ) := [(262144,4679394)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok152 : PLift (Checked 39845888 4650688 q152) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok152 : Checked 39845888 4650688 q152 := certificate_ok152.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary153 : Fc 15414 40108032 = 4679394 := boundary boundary152 ok152

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q153 : List (ℕ × ℕ) := [(262144,4708261)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok153 : PLift (Checked 40108032 4679394 q153) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok153 : Checked 40108032 4679394 q153 := certificate_ok153.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary154 : Fc 15414 40370176 = 4708261 := boundary boundary153 ok153

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q154 : List (ℕ × ℕ) := [(262144,4737278)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok154 : PLift (Checked 40370176 4708261 q154) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok154 : Checked 40370176 4708261 q154 := certificate_ok154.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary155 : Fc 15414 40632320 = 4737278 := boundary boundary154 ok154

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q155 : List (ℕ × ℕ) := [(262144,4766004)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok155 : PLift (Checked 40632320 4737278 q155) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok155 : Checked 40632320 4737278 q155 := certificate_ok155.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary156 : Fc 15414 40894464 = 4766004 := boundary boundary155 ok155

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q156 : List (ℕ × ℕ) := [(249723,4793373),(262144,4794725)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok156 : PLift (Checked 40894464 4766004 q156) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok156 : Checked 40894464 4766004 q156 := certificate_ok156.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary157 : Fc 15414 41156608 = 4794725 := boundary boundary156 ok156

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q157 : List (ℕ × ℕ) := [(262144,4823578)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok157 : PLift (Checked 41156608 4794725 q157) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok157 : Checked 41156608 4794725 q157 := certificate_ok157.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary158 : Fc 15414 41418752 = 4823578 := boundary boundary157 ok157

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q158 : List (ℕ × ℕ) := [(262144,4852230)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok158 : PLift (Checked 41418752 4823578 q158) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok158 : Checked 41418752 4823578 q158 := certificate_ok158.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary159 : Fc 15414 41680896 = 4852230 := boundary boundary158 ok158

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q159 : List (ℕ × ℕ) := [(262144,4881006)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok159 : PLift (Checked 41680896 4852230 q159) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok159 : Checked 41680896 4852230 q159 := certificate_ok159.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary160 : Fc 15414 41943040 = 4881006 := boundary boundary159 ok159

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q160 : List (ℕ × ℕ) := [(262144,4909669)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok160 : PLift (Checked 41943040 4881006 q160) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok160 : Checked 41943040 4881006 q160 := certificate_ok160.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary161 : Fc 15414 42205184 = 4909669 := boundary boundary160 ok160

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q161 : List (ℕ × ℕ) := [(262144,4938315)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok161 : PLift (Checked 42205184 4909669 q161) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok161 : Checked 42205184 4909669 q161 := certificate_ok161.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary162 : Fc 15414 42467328 = 4938315 := boundary boundary161 ok161

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q162 : List (ℕ × ℕ) := [(262144,4967063)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok162 : PLift (Checked 42467328 4938315 q162) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok162 : Checked 42467328 4938315 q162 := certificate_ok162.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary163 : Fc 15414 42729472 = 4967063 := boundary boundary162 ok162

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q163 : List (ℕ × ℕ) := [(262144,4995764)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok163 : PLift (Checked 42729472 4967063 q163) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok163 : Checked 42729472 4967063 q163 := certificate_ok163.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary164 : Fc 15414 42991616 = 4995764 := boundary boundary163 ok163

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q164 : List (ℕ × ℕ) := [(262144,5024443)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok164 : PLift (Checked 42991616 4995764 q164) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok164 : Checked 42991616 4995764 q164 := certificate_ok164.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary165 : Fc 15414 43253760 = 5024443 := boundary boundary164 ok164

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q165 : List (ℕ × ℕ) := [(262144,5053160)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok165 : PLift (Checked 43253760 5024443 q165) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok165 : Checked 43253760 5024443 q165 := certificate_ok165.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary166 : Fc 15414 43515904 = 5053160 := boundary boundary165 ok165

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q166 : List (ℕ × ℕ) := [(262144,5081769)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok166 : PLift (Checked 43515904 5053160 q166) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok166 : Checked 43515904 5053160 q166 := certificate_ok166.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary167 : Fc 15414 43778048 = 5081769 := boundary boundary166 ok166

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q167 : List (ℕ × ℕ) := [(262144,5110478)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok167 : PLift (Checked 43778048 5081769 q167) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok167 : Checked 43778048 5081769 q167 := certificate_ok167.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary168 : Fc 15414 44040192 = 5110478 := boundary boundary167 ok167

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q168 : List (ℕ × ℕ) := [(262144,5139058)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok168 : PLift (Checked 44040192 5110478 q168) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok168 : Checked 44040192 5110478 q168 := certificate_ok168.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary169 : Fc 15414 44302336 = 5139058 := boundary boundary168 ok168

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q169 : List (ℕ × ℕ) := [(262144,5167785)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok169 : PLift (Checked 44302336 5139058 q169) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok169 : Checked 44302336 5139058 q169 := certificate_ok169.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary170 : Fc 15414 44564480 = 5167785 := boundary boundary169 ok169

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q170 : List (ℕ × ℕ) := [(57325,5174093),(262144,5196332)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok170 : PLift (Checked 44564480 5167785 q170) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok170 : Checked 44564480 5167785 q170 := certificate_ok170.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary171 : Fc 15414 44826624 = 5196332 := boundary boundary170 ok170

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q171 : List (ℕ × ℕ) := [(262144,5224936)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok171 : PLift (Checked 44826624 5196332 q171) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok171 : Checked 44826624 5196332 q171 := certificate_ok171.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary172 : Fc 15414 45088768 = 5224936 := boundary boundary171 ok171

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q172 : List (ℕ × ℕ) := [(262144,5253571)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok172 : PLift (Checked 45088768 5224936 q172) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok172 : Checked 45088768 5224936 q172 := certificate_ok172.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary173 : Fc 15414 45350912 = 5253571 := boundary boundary172 ok172

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q173 : List (ℕ × ℕ) := [(262144,5282236)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok173 : PLift (Checked 45350912 5253571 q173) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok173 : Checked 45350912 5253571 q173 := certificate_ok173.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary174 : Fc 15414 45613056 = 5282236 := boundary boundary173 ok173

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q174 : List (ℕ × ℕ) := [(262144,5310881)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok174 : PLift (Checked 45613056 5282236 q174) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok174 : Checked 45613056 5282236 q174 := certificate_ok174.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary175 : Fc 15414 45875200 = 5310881 := boundary boundary174 ok174

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q175 : List (ℕ × ℕ) := [(262144,5339396)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok175 : PLift (Checked 45875200 5310881 q175) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok175 : Checked 45875200 5310881 q175 := certificate_ok175.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary176 : Fc 15414 46137344 = 5339396 := boundary boundary175 ok175

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q176 : List (ℕ × ℕ) := [(262144,5367982)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok176 : PLift (Checked 46137344 5339396 q176) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok176 : Checked 46137344 5339396 q176 := certificate_ok176.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary177 : Fc 15414 46399488 = 5367982 := boundary boundary176 ok176

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q177 : List (ℕ × ℕ) := [(262144,5396444)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok177 : PLift (Checked 46399488 5367982 q177) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok177 : Checked 46399488 5367982 q177 := certificate_ok177.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary178 : Fc 15414 46661632 = 5396444 := boundary boundary177 ok177

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q178 : List (ℕ × ℕ) := [(262144,5424987)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok178 : PLift (Checked 46661632 5396444 q178) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok178 : Checked 46661632 5396444 q178 := certificate_ok178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary179 : Fc 15414 46923776 = 5424987 := boundary boundary178 ok178

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q179 : List (ℕ × ℕ) := [(262144,5453579)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok179 : PLift (Checked 46923776 5424987 q179) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok179 : Checked 46923776 5424987 q179 := certificate_ok179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary180 : Fc 15414 47185920 = 5453579 := boundary boundary179 ok179

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q180 : List (ℕ × ℕ) := [(262144,5482236)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok180 : PLift (Checked 47185920 5453579 q180) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok180 : Checked 47185920 5453579 q180 := certificate_ok180.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary181 : Fc 15414 47448064 = 5482236 := boundary boundary180 ok180

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q181 : List (ℕ × ℕ) := [(262144,5510803)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok181 : PLift (Checked 47448064 5482236 q181) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok181 : Checked 47448064 5482236 q181 := certificate_ok181.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary182 : Fc 15414 47710208 = 5510803 := boundary boundary181 ok181

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q182 : List (ℕ × ℕ) := [(262144,5539353)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok182 : PLift (Checked 47710208 5510803 q182) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok182 : Checked 47710208 5510803 q182 := certificate_ok182.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary183 : Fc 15414 47972352 = 5539353 := boundary boundary182 ok182

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q183 : List (ℕ × ℕ) := [(75933,5547598),(262144,5567828)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok183 : PLift (Checked 47972352 5539353 q183) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok183 : Checked 47972352 5539353 q183 := certificate_ok183.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary184 : Fc 15414 48234496 = 5567828 := boundary boundary183 ok183

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q184 : List (ℕ × ℕ) := [(262144,5596381)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok184 : PLift (Checked 48234496 5567828 q184) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok184 : Checked 48234496 5567828 q184 := certificate_ok184.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary185 : Fc 15414 48496640 = 5596381 := boundary boundary184 ok184

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q185 : List (ℕ × ℕ) := [(262144,5624905)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok185 : PLift (Checked 48496640 5596381 q185) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok185 : Checked 48496640 5596381 q185 := certificate_ok185.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary186 : Fc 15414 48758784 = 5624905 := boundary boundary185 ok185

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q186 : List (ℕ × ℕ) := [(262144,5653420)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok186 : PLift (Checked 48758784 5624905 q186) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok186 : Checked 48758784 5624905 q186 := certificate_ok186.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary187 : Fc 15414 49020928 = 5653420 := boundary boundary186 ok186

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q187 : List (ℕ × ℕ) := [(262144,5681952)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok187 : PLift (Checked 49020928 5653420 q187) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok187 : Checked 49020928 5653420 q187 := certificate_ok187.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary188 : Fc 15414 49283072 = 5681952 := boundary boundary187 ok187

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q188 : List (ℕ × ℕ) := [(262144,5710325)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok188 : PLift (Checked 49283072 5681952 q188) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok188 : Checked 49283072 5681952 q188 := certificate_ok188.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary189 : Fc 15414 49545216 = 5710325 := boundary boundary188 ok188

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q189 : List (ℕ × ℕ) := [(262144,5738750)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok189 : PLift (Checked 49545216 5710325 q189) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok189 : Checked 49545216 5710325 q189 := certificate_ok189.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary190 : Fc 15414 49807360 = 5738750 := boundary boundary189 ok189

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q190 : List (ℕ × ℕ) := [(262144,5767225)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok190 : PLift (Checked 49807360 5738750 q190) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok190 : Checked 49807360 5738750 q190 := certificate_ok190.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary191 : Fc 15414 50069504 = 5767225 := boundary boundary190 ok190

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q191 : List (ℕ × ℕ) := [(262144,5795606)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok191 : PLift (Checked 50069504 5767225 q191) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok191 : Checked 50069504 5767225 q191 := certificate_ok191.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary192 : Fc 15414 50331648 = 5795606 := boundary boundary191 ok191

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q192 : List (ℕ × ℕ) := [(262144,5824053)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok192 : PLift (Checked 50331648 5795606 q192) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok192 : Checked 50331648 5795606 q192 := certificate_ok192.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary193 : Fc 15414 50593792 = 5824053 := boundary boundary192 ok192

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q193 : List (ℕ × ℕ) := [(262144,5852508)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok193 : PLift (Checked 50593792 5824053 q193) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok193 : Checked 50593792 5824053 q193 := certificate_ok193.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary194 : Fc 15414 50855936 = 5852508 := boundary boundary193 ok193

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q194 : List (ℕ × ℕ) := [(262144,5881007)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok194 : PLift (Checked 50855936 5852508 q194) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok194 : Checked 50855936 5852508 q194 := certificate_ok194.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary195 : Fc 15414 51118080 = 5881007 := boundary boundary194 ok194

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q195 : List (ℕ × ℕ) := [(262144,5909550)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok195 : PLift (Checked 51118080 5881007 q195) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok195 : Checked 51118080 5881007 q195 := certificate_ok195.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary196 : Fc 15414 51380224 = 5909550 := boundary boundary195 ok195

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q196 : List (ℕ × ℕ) := [(29606,5912712),(262144,5937891)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok196 : PLift (Checked 51380224 5909550 q196) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok196 : Checked 51380224 5909550 q196 := certificate_ok196.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary197 : Fc 15414 51642368 = 5937891 := boundary boundary196 ok196

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q197 : List (ℕ × ℕ) := [(262144,5966293)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok197 : PLift (Checked 51642368 5937891 q197) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok197 : Checked 51642368 5937891 q197 := certificate_ok197.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary198 : Fc 15414 51904512 = 5966293 := boundary boundary197 ok197

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q198 : List (ℕ × ℕ) := [(262144,5994843)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok198 : PLift (Checked 51904512 5966293 q198) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok198 : Checked 51904512 5966293 q198 := certificate_ok198.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary199 : Fc 15414 52166656 = 5994843 := boundary boundary198 ok198

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q199 : List (ℕ × ℕ) := [(262144,6023209)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok199 : PLift (Checked 52166656 5994843 q199) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok199 : Checked 52166656 5994843 q199 := certificate_ok199.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary200 : Fc 15414 52428800 = 6023209 := boundary boundary199 ok199

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q200 : List (ℕ × ℕ) := [(262144,6051596)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok200 : PLift (Checked 52428800 6023209 q200) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok200 : Checked 52428800 6023209 q200 := certificate_ok200.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary201 : Fc 15414 52690944 = 6051596 := boundary boundary200 ok200

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q201 : List (ℕ × ℕ) := [(262144,6079929)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok201 : PLift (Checked 52690944 6051596 q201) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok201 : Checked 52690944 6051596 q201 := certificate_ok201.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary202 : Fc 15414 52953088 = 6079929 := boundary boundary201 ok201

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q202 : List (ℕ × ℕ) := [(262144,6108232)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok202 : PLift (Checked 52953088 6079929 q202) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok202 : Checked 52953088 6079929 q202 := certificate_ok202.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary203 : Fc 15414 53215232 = 6108232 := boundary boundary202 ok202

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q203 : List (ℕ × ℕ) := [(262144,6136559)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok203 : PLift (Checked 53215232 6108232 q203) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok203 : Checked 53215232 6108232 q203 := certificate_ok203.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary204 : Fc 15414 53477376 = 6136559 := boundary boundary203 ok203

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q204 : List (ℕ × ℕ) := [(262144,6165050)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok204 : PLift (Checked 53477376 6136559 q204) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok204 : Checked 53477376 6136559 q204 := certificate_ok204.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary205 : Fc 15414 53739520 = 6165050 := boundary boundary204 ok204

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q205 : List (ℕ × ℕ) := [(262144,6193346)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok205 : PLift (Checked 53739520 6165050 q205) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok205 : Checked 53739520 6165050 q205 := certificate_ok205.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary206 : Fc 15414 54001664 = 6193346 := boundary boundary205 ok205

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q206 : List (ℕ × ℕ) := [(262144,6221897)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok206 : PLift (Checked 54001664 6193346 q206) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok206 : Checked 54001664 6193346 q206 := certificate_ok206.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary207 : Fc 15414 54263808 = 6221897 := boundary boundary206 ok206

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q207 : List (ℕ × ℕ) := [(262144,6250183)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok207 : PLift (Checked 54263808 6221897 q207) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok207 : Checked 54263808 6221897 q207 := certificate_ok207.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary208 : Fc 15414 54525952 = 6250183 := boundary boundary207 ok207

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q208 : List (ℕ × ℕ) := [(169904,6268530),(262144,6278593)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok208 : PLift (Checked 54525952 6250183 q208) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok208 : Checked 54525952 6250183 q208 := certificate_ok208.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary209 : Fc 15414 54788096 = 6278593 := boundary boundary208 ok208

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q209 : List (ℕ × ℕ) := [(262144,6307035)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok209 : PLift (Checked 54788096 6278593 q209) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok209 : Checked 54788096 6278593 q209 := certificate_ok209.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary210 : Fc 15414 55050240 = 6307035 := boundary boundary209 ok209

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q210 : List (ℕ × ℕ) := [(262144,6335121)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok210 : PLift (Checked 55050240 6307035 q210) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok210 : Checked 55050240 6307035 q210 := certificate_ok210.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary211 : Fc 15414 55312384 = 6335121 := boundary boundary210 ok210

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q211 : List (ℕ × ℕ) := [(262144,6363437)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok211 : PLift (Checked 55312384 6335121 q211) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok211 : Checked 55312384 6335121 q211 := certificate_ok211.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary212 : Fc 15414 55574528 = 6363437 := boundary boundary211 ok211

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q212 : List (ℕ × ℕ) := [(262144,6391596)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok212 : PLift (Checked 55574528 6363437 q212) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok212 : Checked 55574528 6363437 q212 := certificate_ok212.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary213 : Fc 15414 55836672 = 6391596 := boundary boundary212 ok212

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q213 : List (ℕ × ℕ) := [(262144,6420069)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok213 : PLift (Checked 55836672 6391596 q213) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok213 : Checked 55836672 6391596 q213 := certificate_ok213.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary214 : Fc 15414 56098816 = 6420069 := boundary boundary213 ok213

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q214 : List (ℕ × ℕ) := [(262144,6448254)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok214 : PLift (Checked 56098816 6420069 q214) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok214 : Checked 56098816 6420069 q214 := certificate_ok214.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary215 : Fc 15414 56360960 = 6448254 := boundary boundary214 ok214

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q215 : List (ℕ × ℕ) := [(262144,6476592)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok215 : PLift (Checked 56360960 6448254 q215) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok215 : Checked 56360960 6448254 q215 := certificate_ok215.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary216 : Fc 15414 56623104 = 6476592 := boundary boundary215 ok215

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q216 : List (ℕ × ℕ) := [(262144,6504727)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok216 : PLift (Checked 56623104 6476592 q216) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok216 : Checked 56623104 6476592 q216 := certificate_ok216.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary217 : Fc 15414 56885248 = 6504727 := boundary boundary216 ok216

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q217 : List (ℕ × ℕ) := [(262144,6532957)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok217 : PLift (Checked 56885248 6504727 q217) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok217 : Checked 56885248 6504727 q217 := certificate_ok217.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary218 : Fc 15414 57147392 = 6532957 := boundary boundary217 ok217

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q218 : List (ℕ × ℕ) := [(262144,6561111)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok218 : PLift (Checked 57147392 6532957 q218) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok218 : Checked 57147392 6532957 q218 := certificate_ok218.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary219 : Fc 15414 57409536 = 6561111 := boundary boundary218 ok218

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q219 : List (ℕ × ℕ) := [(262144,6589347)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok219 : PLift (Checked 57409536 6561111 q219) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok219 : Checked 57409536 6561111 q219 := certificate_ok219.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary220 : Fc 15414 57671680 = 6589347 := boundary boundary219 ok219

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q220 : List (ℕ × ℕ) := [(226538,6613740),(262144,6617551)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok220 : PLift (Checked 57671680 6589347 q220) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok220 : Checked 57671680 6589347 q220 := certificate_ok220.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary221 : Fc 15414 57933824 = 6617551 := boundary boundary220 ok220

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q221 : List (ℕ × ℕ) := [(262144,6645945)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok221 : PLift (Checked 57933824 6617551 q221) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok221 : Checked 57933824 6617551 q221 := certificate_ok221.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary222 : Fc 15414 58195968 = 6645945 := boundary boundary221 ok221

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q222 : List (ℕ × ℕ) := [(262144,6674113)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok222 : PLift (Checked 58195968 6645945 q222) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok222 : Checked 58195968 6645945 q222 := certificate_ok222.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary223 : Fc 15414 58458112 = 6674113 := boundary boundary222 ok222

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q223 : List (ℕ × ℕ) := [(262144,6702295)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok223 : PLift (Checked 58458112 6674113 q223) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok223 : Checked 58458112 6674113 q223 := certificate_ok223.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary224 : Fc 15414 58720256 = 6702295 := boundary boundary223 ok223

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q224 : List (ℕ × ℕ) := [(262144,6730563)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok224 : PLift (Checked 58720256 6702295 q224) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok224 : Checked 58720256 6702295 q224 := certificate_ok224.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary225 : Fc 15414 58982400 = 6730563 := boundary boundary224 ok224

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q225 : List (ℕ × ℕ) := [(262144,6758755)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok225 : PLift (Checked 58982400 6730563 q225) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok225 : Checked 58982400 6730563 q225 := certificate_ok225.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary226 : Fc 15414 59244544 = 6758755 := boundary boundary225 ok225

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q226 : List (ℕ × ℕ) := [(262144,6786833)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok226 : PLift (Checked 59244544 6758755 q226) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok226 : Checked 59244544 6758755 q226 := certificate_ok226.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary227 : Fc 15414 59506688 = 6786833 := boundary boundary226 ok226

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q227 : List (ℕ × ℕ) := [(262144,6814949)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok227 : PLift (Checked 59506688 6786833 q227) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok227 : Checked 59506688 6786833 q227 := certificate_ok227.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary228 : Fc 15414 59768832 = 6814949 := boundary boundary227 ok227

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q228 : List (ℕ × ℕ) := [(262144,6843240)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok228 : PLift (Checked 59768832 6814949 q228) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok228 : Checked 59768832 6814949 q228 := certificate_ok228.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary229 : Fc 15414 60030976 = 6843240 := boundary boundary228 ok228

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q229 : List (ℕ × ℕ) := [(262144,6871302)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok229 : PLift (Checked 60030976 6843240 q229) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok229 : Checked 60030976 6843240 q229 := certificate_ok229.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary230 : Fc 15414 60293120 = 6871302 := boundary boundary229 ok229

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q230 : List (ℕ × ℕ) := [(262144,6899499)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok230 : PLift (Checked 60293120 6871302 q230) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok230 : Checked 60293120 6871302 q230 := certificate_ok230.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary231 : Fc 15414 60555264 = 6899499 := boundary boundary230 ok230

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q231 : List (ℕ × ℕ) := [(262144,6927627)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok231 : PLift (Checked 60555264 6899499 q231) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok231 : Checked 60555264 6899499 q231 := certificate_ok231.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary232 : Fc 15414 60817408 = 6927627 := boundary boundary231 ok231

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q232 : List (ℕ × ℕ) := [(187700,6947792),(262144,6955784)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok232 : PLift (Checked 60817408 6927627 q232) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok232 : Checked 60817408 6927627 q232 := certificate_ok232.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary233 : Fc 15414 61079552 = 6955784 := boundary boundary232 ok232

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q233 : List (ℕ × ℕ) := [(262144,6983823)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok233 : PLift (Checked 61079552 6955784 q233) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok233 : Checked 61079552 6955784 q233 := certificate_ok233.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary234 : Fc 15414 61341696 = 6983823 := boundary boundary233 ok233

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q234 : List (ℕ × ℕ) := [(262144,7012007)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok234 : PLift (Checked 61341696 6983823 q234) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok234 : Checked 61341696 6983823 q234 := certificate_ok234.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary235 : Fc 15414 61603840 = 7012007 := boundary boundary234 ok234

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q235 : List (ℕ × ℕ) := [(262144,7040223)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok235 : PLift (Checked 61603840 7012007 q235) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok235 : Checked 61603840 7012007 q235 := certificate_ok235.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary236 : Fc 15414 61865984 = 7040223 := boundary boundary235 ok235

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q236 : List (ℕ × ℕ) := [(262144,7068430)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok236 : PLift (Checked 61865984 7040223 q236) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok236 : Checked 61865984 7040223 q236 := certificate_ok236.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary237 : Fc 15414 62128128 = 7068430 := boundary boundary236 ok236

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q237 : List (ℕ × ℕ) := [(262144,7096576)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok237 : PLift (Checked 62128128 7068430 q237) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok237 : Checked 62128128 7068430 q237 := certificate_ok237.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary238 : Fc 15414 62390272 = 7096576 := boundary boundary237 ok237

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q238 : List (ℕ × ℕ) := [(262144,7124694)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok238 : PLift (Checked 62390272 7096576 q238) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok238 : Checked 62390272 7096576 q238 := certificate_ok238.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary239 : Fc 15414 62652416 = 7124694 := boundary boundary238 ok238

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q239 : List (ℕ × ℕ) := [(262144,7152832)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok239 : PLift (Checked 62652416 7124694 q239) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok239 : Checked 62652416 7124694 q239 := certificate_ok239.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary240 : Fc 15414 62914560 = 7152832 := boundary boundary239 ok239

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q240 : List (ℕ × ℕ) := [(262144,7180983)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok240 : PLift (Checked 62914560 7152832 q240) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok240 : Checked 62914560 7152832 q240 := certificate_ok240.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary241 : Fc 15414 63176704 = 7180983 := boundary boundary240 ok240

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q241 : List (ℕ × ℕ) := [(262144,7209077)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok241 : PLift (Checked 63176704 7180983 q241) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok241 : Checked 63176704 7180983 q241 := certificate_ok241.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary242 : Fc 15414 63438848 = 7209077 := boundary boundary241 ok241

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q242 : List (ℕ × ℕ) := [(262144,7237141)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok242 : PLift (Checked 63438848 7209077 q242) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok242 : Checked 63438848 7209077 q242 := certificate_ok242.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary243 : Fc 15414 63700992 = 7237141 := boundary boundary242 ok242

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q243 : List (ℕ × ℕ) := [(262144,7265208)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok243 : PLift (Checked 63700992 7237141 q243) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok243 : Checked 63700992 7237141 q243 := certificate_ok243.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary244 : Fc 15414 63963136 = 7265208 := boundary boundary243 ok243

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q244 : List (ℕ × ℕ) := [(48440,7270483),(262144,7293293)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok244 : PLift (Checked 63963136 7265208 q244) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok244 : Checked 63963136 7265208 q244 := certificate_ok244.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary245 : Fc 15414 64225280 = 7293293 := boundary boundary244 ok244

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q245 : List (ℕ × ℕ) := [(262144,7321548)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok245 : PLift (Checked 64225280 7293293 q245) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok245 : Checked 64225280 7293293 q245 := certificate_ok245.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary246 : Fc 15414 64487424 = 7321548 := boundary boundary245 ok245

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q246 : List (ℕ × ℕ) := [(262144,7349676)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok246 : PLift (Checked 64487424 7321548 q246) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok246 : Checked 64487424 7321548 q246 := certificate_ok246.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary247 : Fc 15414 64749568 = 7349676 := boundary boundary246 ok246

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q247 : List (ℕ × ℕ) := [(262144,7377614)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok247 : PLift (Checked 64749568 7349676 q247) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok247 : Checked 64749568 7349676 q247 := certificate_ok247.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary248 : Fc 15414 65011712 = 7377614 := boundary boundary247 ok247

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q248 : List (ℕ × ℕ) := [(262144,7405568)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok248 : PLift (Checked 65011712 7377614 q248) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok248 : Checked 65011712 7377614 q248 := certificate_ok248.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary249 : Fc 15414 65273856 = 7405568 := boundary boundary248 ok248

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q249 : List (ℕ × ℕ) := [(262144,7433797)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok249 : PLift (Checked 65273856 7405568 q249) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok249 : Checked 65273856 7405568 q249 := certificate_ok249.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary250 : Fc 15414 65536000 = 7433797 := boundary boundary249 ok249

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q250 : List (ℕ × ℕ) := [(262144,7461794)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok250 : PLift (Checked 65536000 7433797 q250) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok250 : Checked 65536000 7433797 q250 := certificate_ok250.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary251 : Fc 15414 65798144 = 7461794 := boundary boundary250 ok250

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q251 : List (ℕ × ℕ) := [(262144,7489782)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok251 : PLift (Checked 65798144 7461794 q251) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok251 : Checked 65798144 7461794 q251 := certificate_ok251.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary252 : Fc 15414 66060288 = 7489782 := boundary boundary251 ok251

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q252 : List (ℕ × ℕ) := [(262144,7517808)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok252 : PLift (Checked 66060288 7489782 q252) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok252 : Checked 66060288 7489782 q252 := certificate_ok252.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary253 : Fc 15414 66322432 = 7517808 := boundary boundary252 ok252

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q253 : List (ℕ × ℕ) := [(262144,7545898)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok253 : PLift (Checked 66322432 7517808 q253) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok253 : Checked 66322432 7517808 q253 := certificate_ok253.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary254 : Fc 15414 66584576 = 7545898 := boundary boundary253 ok253

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q254 : List (ℕ × ℕ) := [(262144,7573785)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok254 : PLift (Checked 66584576 7545898 q254) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok254 : Checked 66584576 7545898 q254 := certificate_ok254.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary255 : Fc 15414 66846720 = 7573785 := boundary boundary254 ok254

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q255 : List (ℕ × ℕ) := [(69075,7581164),(262144,7601753)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok255 : PLift (Checked 66846720 7573785 q255) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok255 : Checked 66846720 7573785 q255 := certificate_ok255.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary256 : Fc 15414 67108864 = 7601753 := boundary boundary255 ok255

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q256 : List (ℕ × ℕ) := [(262144,7629827)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok256 : PLift (Checked 67108864 7601753 q256) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok256 : Checked 67108864 7601753 q256 := certificate_ok256.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary257 : Fc 15414 67371008 = 7629827 := boundary boundary256 ok256

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q257 : List (ℕ × ℕ) := [(262144,7657904)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok257 : PLift (Checked 67371008 7629827 q257) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok257 : Checked 67371008 7629827 q257 := certificate_ok257.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary258 : Fc 15414 67633152 = 7657904 := boundary boundary257 ok257

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q258 : List (ℕ × ℕ) := [(262144,7685774)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok258 : PLift (Checked 67633152 7657904 q258) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok258 : Checked 67633152 7657904 q258 := certificate_ok258.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary259 : Fc 15414 67895296 = 7685774 := boundary boundary258 ok258

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q259 : List (ℕ × ℕ) := [(262144,7713685)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok259 : PLift (Checked 67895296 7685774 q259) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok259 : Checked 67895296 7685774 q259 := certificate_ok259.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary260 : Fc 15414 68157440 = 7713685 := boundary boundary259 ok259

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q260 : List (ℕ × ℕ) := [(262144,7741843)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok260 : PLift (Checked 68157440 7713685 q260) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok260 : Checked 68157440 7713685 q260 := certificate_ok260.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary261 : Fc 15414 68419584 = 7741843 := boundary boundary260 ok260

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q261 : List (ℕ × ℕ) := [(262144,7769767)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok261 : PLift (Checked 68419584 7741843 q261) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok261 : Checked 68419584 7741843 q261 := certificate_ok261.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary262 : Fc 15414 68681728 = 7769767 := boundary boundary261 ok261

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q262 : List (ℕ × ℕ) := [(262144,7797742)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok262 : PLift (Checked 68681728 7769767 q262) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok262 : Checked 68681728 7769767 q262 := certificate_ok262.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary263 : Fc 15414 68943872 = 7797742 := boundary boundary262 ok262

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q263 : List (ℕ × ℕ) := [(262144,7825616)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok263 : PLift (Checked 68943872 7797742 q263) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok263 : Checked 68943872 7797742 q263 := certificate_ok263.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary264 : Fc 15414 69206016 = 7825616 := boundary boundary263 ok263

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q264 : List (ℕ × ℕ) := [(262144,7853586)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok264 : PLift (Checked 69206016 7825616 q264) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok264 : Checked 69206016 7825616 q264 := certificate_ok264.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary265 : Fc 15414 69468160 = 7853586 := boundary boundary264 ok264

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q265 : List (ℕ × ℕ) := [(243764,7879620),(262144,7881573)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok265 : PLift (Checked 69468160 7853586 q265) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok265 : Checked 69468160 7853586 q265 := certificate_ok265.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary266 : Fc 15414 69730304 = 7881573 := boundary boundary265 ok265

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q266 : List (ℕ × ℕ) := [(262144,7909603)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok266 : PLift (Checked 69730304 7881573 q266) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok266 : Checked 69730304 7881573 q266 := certificate_ok266.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary267 : Fc 15414 69992448 = 7909603 := boundary boundary266 ok266

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q267 : List (ℕ × ℕ) := [(262144,7937463)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok267 : PLift (Checked 69992448 7909603 q267) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok267 : Checked 69992448 7909603 q267 := certificate_ok267.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary268 : Fc 15414 70254592 = 7937463 := boundary boundary267 ok267

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q268 : List (ℕ × ℕ) := [(262144,7965284)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok268 : PLift (Checked 70254592 7937463 q268) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok268 : Checked 70254592 7937463 q268 := certificate_ok268.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary269 : Fc 15414 70516736 = 7965284 := boundary boundary268 ok268

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q269 : List (ℕ × ℕ) := [(262144,7993224)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok269 : PLift (Checked 70516736 7965284 q269) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok269 : Checked 70516736 7965284 q269 := certificate_ok269.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary270 : Fc 15414 70778880 = 7993224 := boundary boundary269 ok269

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q270 : List (ℕ × ℕ) := [(262144,8021250)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok270 : PLift (Checked 70778880 7993224 q270) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok270 : Checked 70778880 7993224 q270 := certificate_ok270.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary271 : Fc 15414 71041024 = 8021250 := boundary boundary270 ok270

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q271 : List (ℕ × ℕ) := [(262144,8049233)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok271 : PLift (Checked 71041024 8021250 q271) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok271 : Checked 71041024 8021250 q271 := certificate_ok271.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary272 : Fc 15414 71303168 = 8049233 := boundary boundary271 ok271

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q272 : List (ℕ × ℕ) := [(262144,8077243)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok272 : PLift (Checked 71303168 8049233 q272) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok272 : Checked 71303168 8049233 q272 := certificate_ok272.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary273 : Fc 15414 71565312 = 8077243 := boundary boundary272 ok272

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q273 : List (ℕ × ℕ) := [(262144,8105213)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok273 : PLift (Checked 71565312 8077243 q273) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok273 : Checked 71565312 8077243 q273 := certificate_ok273.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary274 : Fc 15414 71827456 = 8105213 := boundary boundary273 ok273

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q274 : List (ℕ × ℕ) := [(262144,8133166)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok274 : PLift (Checked 71827456 8105213 q274) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok274 : Checked 71827456 8105213 q274 := certificate_ok274.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary275 : Fc 15414 72089600 = 8133166 := boundary boundary274 ok274

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q275 : List (ℕ × ℕ) := [(262144,8161134)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok275 : PLift (Checked 72089600 8133166 q275) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok275 : Checked 72089600 8133166 q275 := certificate_ok275.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary276 : Fc 15414 72351744 = 8161134 := boundary boundary275 ok275

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q276 : List (ℕ × ℕ) := [(46284,8166003),(262144,8188826)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok276 : PLift (Checked 72351744 8161134 q276) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok276 : Checked 72351744 8161134 q276 := certificate_ok276.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary277 : Fc 15414 72613888 = 8188826 := boundary boundary276 ok276

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q277 : List (ℕ × ℕ) := [(262144,8216799)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok277 : PLift (Checked 72613888 8188826 q277) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok277 : Checked 72613888 8188826 q277 := certificate_ok277.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary278 : Fc 15414 72876032 = 8216799 := boundary boundary277 ok277

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q278 : List (ℕ × ℕ) := [(262144,8244762)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok278 : PLift (Checked 72876032 8216799 q278) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok278 : Checked 72876032 8216799 q278 := certificate_ok278.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary279 : Fc 15414 73138176 = 8244762 := boundary boundary278 ok278

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q279 : List (ℕ × ℕ) := [(262144,8272628)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok279 : PLift (Checked 73138176 8244762 q279) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok279 : Checked 73138176 8244762 q279 := certificate_ok279.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary280 : Fc 15414 73400320 = 8272628 := boundary boundary279 ok279

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q280 : List (ℕ × ℕ) := [(262144,8300530)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok280 : PLift (Checked 73400320 8272628 q280) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok280 : Checked 73400320 8272628 q280 := certificate_ok280.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary281 : Fc 15414 73662464 = 8300530 := boundary boundary280 ok280

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q281 : List (ℕ × ℕ) := [(262144,8328371)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok281 : PLift (Checked 73662464 8300530 q281) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok281 : Checked 73662464 8300530 q281 := certificate_ok281.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary282 : Fc 15414 73924608 = 8328371 := boundary boundary281 ok281

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q282 : List (ℕ × ℕ) := [(262144,8356240)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok282 : PLift (Checked 73924608 8328371 q282) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok282 : Checked 73924608 8328371 q282 := certificate_ok282.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary283 : Fc 15414 74186752 = 8356240 := boundary boundary282 ok282

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q283 : List (ℕ × ℕ) := [(262144,8384136)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok283 : PLift (Checked 74186752 8356240 q283) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok283 : Checked 74186752 8356240 q283 := certificate_ok283.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary284 : Fc 15414 74448896 = 8384136 := boundary boundary283 ok283

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q284 : List (ℕ × ℕ) := [(262144,8411923)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok284 : PLift (Checked 74448896 8384136 q284) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok284 : Checked 74448896 8384136 q284 := certificate_ok284.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary285 : Fc 15414 74711040 = 8411923 := boundary boundary284 ok284

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q285 : List (ℕ × ℕ) := [(262144,8439780)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok285 : PLift (Checked 74711040 8411923 q285) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok285 : Checked 74711040 8411923 q285 := certificate_ok285.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary286 : Fc 15414 74973184 = 8439780 := boundary boundary285 ok285

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q286 : List (ℕ × ℕ) := [(2291,8440044),(262144,8467567)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok286 : PLift (Checked 74973184 8439780 q286) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok286 : Checked 74973184 8439780 q286 := certificate_ok286.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary287 : Fc 15414 75235328 = 8467567 := boundary boundary286 ok286

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q287 : List (ℕ × ℕ) := [(262144,8495321)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok287 : PLift (Checked 75235328 8467567 q287) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok287 : Checked 75235328 8467567 q287 := certificate_ok287.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary288 : Fc 15414 75497472 = 8495321 := boundary boundary287 ok287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q288 : List (ℕ × ℕ) := [(262144,8523153)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok288 : PLift (Checked 75497472 8495321 q288) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok288 : Checked 75497472 8495321 q288 := certificate_ok288.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary289 : Fc 15414 75759616 = 8523153 := boundary boundary288 ok288

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q289 : List (ℕ × ℕ) := [(262144,8550935)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok289 : PLift (Checked 75759616 8523153 q289) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok289 : Checked 75759616 8523153 q289 := certificate_ok289.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary290 : Fc 15414 76021760 = 8550935 := boundary boundary289 ok289

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q290 : List (ℕ × ℕ) := [(262144,8578608)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok290 : PLift (Checked 76021760 8550935 q290) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok290 : Checked 76021760 8550935 q290 := certificate_ok290.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary291 : Fc 15414 76283904 = 8578608 := boundary boundary290 ok290

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q291 : List (ℕ × ℕ) := [(262144,8606577)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok291 : PLift (Checked 76283904 8578608 q291) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok291 : Checked 76283904 8578608 q291 := certificate_ok291.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary292 : Fc 15414 76546048 = 8606577 := boundary boundary291 ok291

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q292 : List (ℕ × ℕ) := [(262144,8634361)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok292 : PLift (Checked 76546048 8606577 q292) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok292 : Checked 76546048 8606577 q292 := certificate_ok292.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary293 : Fc 15414 76808192 = 8634361 := boundary boundary292 ok292

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q293 : List (ℕ × ℕ) := [(262144,8662181)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok293 : PLift (Checked 76808192 8634361 q293) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok293 : Checked 76808192 8634361 q293 := certificate_ok293.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary294 : Fc 15414 77070336 = 8662181 := boundary boundary293 ok293

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q294 : List (ℕ × ℕ) := [(262144,8690058)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok294 : PLift (Checked 77070336 8662181 q294) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok294 : Checked 77070336 8662181 q294 := certificate_ok294.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary295 : Fc 15414 77332480 = 8690058 := boundary boundary294 ok294

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q295 : List (ℕ × ℕ) := [(109364,8701594),(262144,8717824)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok295 : PLift (Checked 77332480 8690058 q295) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok295 : Checked 77332480 8690058 q295 := certificate_ok295.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary296 : Fc 15414 77594624 = 8717824 := boundary boundary295 ok295

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q296 : List (ℕ × ℕ) := [(262144,8745646)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok296 : PLift (Checked 77594624 8717824 q296) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok296 : Checked 77594624 8717824 q296 := certificate_ok296.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary297 : Fc 15414 77856768 = 8745646 := boundary boundary296 ok296

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q297 : List (ℕ × ℕ) := [(262144,8773451)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok297 : PLift (Checked 77856768 8745646 q297) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok297 : Checked 77856768 8745646 q297 := certificate_ok297.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary298 : Fc 15414 78118912 = 8773451 := boundary boundary297 ok297

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q298 : List (ℕ × ℕ) := [(262144,8801269)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok298 : PLift (Checked 78118912 8773451 q298) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok298 : Checked 78118912 8773451 q298 := certificate_ok298.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary299 : Fc 15414 78381056 = 8801269 := boundary boundary298 ok298

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q299 : List (ℕ × ℕ) := [(262144,8829049)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok299 : PLift (Checked 78381056 8801269 q299) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok299 : Checked 78381056 8801269 q299 := certificate_ok299.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary300 : Fc 15414 78643200 = 8829049 := boundary boundary299 ok299

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q300 : List (ℕ × ℕ) := [(262144,8856792)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok300 : PLift (Checked 78643200 8829049 q300) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok300 : Checked 78643200 8829049 q300 := certificate_ok300.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary301 : Fc 15414 78905344 = 8856792 := boundary boundary300 ok300

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q301 : List (ℕ × ℕ) := [(262144,8884558)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok301 : PLift (Checked 78905344 8856792 q301) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok301 : Checked 78905344 8856792 q301 := certificate_ok301.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary302 : Fc 15414 79167488 = 8884558 := boundary boundary301 ok301

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q302 : List (ℕ × ℕ) := [(262144,8912166)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok302 : PLift (Checked 79167488 8884558 q302) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok302 : Checked 79167488 8884558 q302 := certificate_ok302.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary303 : Fc 15414 79429632 = 8912166 := boundary boundary302 ok302

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q303 : List (ℕ × ℕ) := [(262144,8940000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok303 : PLift (Checked 79429632 8912166 q303) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok303 : Checked 79429632 8912166 q303 := certificate_ok303.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary304 : Fc 15414 79691776 = 8940000 := boundary boundary303 ok303

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q304 : List (ℕ × ℕ) := [(104018,8950989),(262144,8967770)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok304 : PLift (Checked 79691776 8940000 q304) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok304 : Checked 79691776 8940000 q304 := certificate_ok304.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary305 : Fc 15414 79953920 = 8967770 := boundary boundary304 ok304

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q305 : List (ℕ × ℕ) := [(262144,8995521)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok305 : PLift (Checked 79953920 8967770 q305) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok305 : Checked 79953920 8967770 q305 := certificate_ok305.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary306 : Fc 15414 80216064 = 8995521 := boundary boundary305 ok305

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q306 : List (ℕ × ℕ) := [(262144,9023432)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok306 : PLift (Checked 80216064 8995521 q306) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok306 : Checked 80216064 8995521 q306 := certificate_ok306.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary307 : Fc 15414 80478208 = 9023432 := boundary boundary306 ok306

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q307 : List (ℕ × ℕ) := [(262144,9051000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok307 : PLift (Checked 80478208 9023432 q307) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok307 : Checked 80478208 9023432 q307 := certificate_ok307.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary308 : Fc 15414 80740352 = 9051000 := boundary boundary307 ok307

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q308 : List (ℕ × ℕ) := [(262144,9078694)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok308 : PLift (Checked 80740352 9051000 q308) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok308 : Checked 80740352 9051000 q308 := certificate_ok308.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary309 : Fc 15414 81002496 = 9078694 := boundary boundary308 ok308

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q309 : List (ℕ × ℕ) := [(262144,9106421)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok309 : PLift (Checked 81002496 9078694 q309) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok309 : Checked 81002496 9078694 q309 := certificate_ok309.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary310 : Fc 15414 81264640 = 9106421 := boundary boundary309 ok309

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q310 : List (ℕ × ℕ) := [(262144,9134173)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok310 : PLift (Checked 81264640 9106421 q310) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok310 : Checked 81264640 9106421 q310 := certificate_ok310.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary311 : Fc 15414 81526784 = 9134173 := boundary boundary310 ok310

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q311 : List (ℕ × ℕ) := [(262144,9162031)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok311 : PLift (Checked 81526784 9134173 q311) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok311 : Checked 81526784 9134173 q311 := certificate_ok311.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary312 : Fc 15414 81788928 = 9162031 := boundary boundary311 ok311

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q312 : List (ℕ × ℕ) := [(251421,9188609),(262144,9189750)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok312 : PLift (Checked 81788928 9162031 q312) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok312 : Checked 81788928 9162031 q312 := certificate_ok312.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary313 : Fc 15414 82051072 = 9189750 := boundary boundary312 ok312

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q313 : List (ℕ × ℕ) := [(262144,9217471)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok313 : PLift (Checked 82051072 9189750 q313) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok313 : Checked 82051072 9189750 q313 := certificate_ok313.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary314 : Fc 15414 82313216 = 9217471 := boundary boundary313 ok313

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q314 : List (ℕ × ℕ) := [(262144,9245108)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok314 : PLift (Checked 82313216 9217471 q314) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok314 : Checked 82313216 9217471 q314 := certificate_ok314.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary315 : Fc 15414 82575360 = 9245108 := boundary boundary314 ok314

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q315 : List (ℕ × ℕ) := [(262144,9272656)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok315 : PLift (Checked 82575360 9245108 q315) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok315 : Checked 82575360 9245108 q315 := certificate_ok315.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary316 : Fc 15414 82837504 = 9272656 := boundary boundary315 ok315

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q316 : List (ℕ × ℕ) := [(262144,9300347)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok316 : PLift (Checked 82837504 9272656 q316) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok316 : Checked 82837504 9272656 q316 := certificate_ok316.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary317 : Fc 15414 83099648 = 9300347 := boundary boundary316 ok316

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q317 : List (ℕ × ℕ) := [(262144,9328169)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok317 : PLift (Checked 83099648 9300347 q317) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok317 : Checked 83099648 9300347 q317 := certificate_ok317.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary318 : Fc 15414 83361792 = 9328169 := boundary boundary317 ok317

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q318 : List (ℕ × ℕ) := [(262144,9355887)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok318 : PLift (Checked 83361792 9328169 q318) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok318 : Checked 83361792 9328169 q318 := certificate_ok318.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary319 : Fc 15414 83623936 = 9355887 := boundary boundary318 ok318

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q319 : List (ℕ × ℕ) := [(262144,9383600)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok319 : PLift (Checked 83623936 9355887 q319) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok319 : Checked 83623936 9355887 q319 := certificate_ok319.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary320 : Fc 15414 83886080 = 9383600 := boundary boundary319 ok319

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q320 : List (ℕ × ℕ) := [(262144,9411265)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok320 : PLift (Checked 83886080 9383600 q320) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok320 : Checked 83886080 9383600 q320 := certificate_ok320.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary321 : Fc 15414 84148224 = 9411265 := boundary boundary320 ok320

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q321 : List (ℕ × ℕ) := [(30705,9414524),(262144,9438931)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok321 : PLift (Checked 84148224 9411265 q321) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok321 : Checked 84148224 9411265 q321 := certificate_ok321.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary322 : Fc 15414 84410368 = 9438931 := boundary boundary321 ok321

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q322 : List (ℕ × ℕ) := [(262144,9466652)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok322 : PLift (Checked 84410368 9438931 q322) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok322 : Checked 84410368 9438931 q322 := certificate_ok322.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary323 : Fc 15414 84672512 = 9466652 := boundary boundary322 ok322

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q323 : List (ℕ × ℕ) := [(262144,9494421)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok323 : PLift (Checked 84672512 9466652 q323) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok323 : Checked 84672512 9466652 q323 := certificate_ok323.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary324 : Fc 15414 84934656 = 9494421 := boundary boundary323 ok323

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q324 : List (ℕ × ℕ) := [(262144,9522132)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok324 : PLift (Checked 84934656 9494421 q324) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok324 : Checked 84934656 9494421 q324 := certificate_ok324.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary325 : Fc 15414 85196800 = 9522132 := boundary boundary324 ok324

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q325 : List (ℕ × ℕ) := [(262144,9549692)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok325 : PLift (Checked 85196800 9522132 q325) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok325 : Checked 85196800 9522132 q325 := certificate_ok325.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary326 : Fc 15414 85458944 = 9549692 := boundary boundary325 ok325

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q326 : List (ℕ × ℕ) := [(262144,9577513)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok326 : PLift (Checked 85458944 9549692 q326) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok326 : Checked 85458944 9549692 q326 := certificate_ok326.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary327 : Fc 15414 85721088 = 9577513 := boundary boundary326 ok326

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q327 : List (ℕ × ℕ) := [(262144,9605143)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok327 : PLift (Checked 85721088 9577513 q327) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok327 : Checked 85721088 9577513 q327 := certificate_ok327.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary328 : Fc 15414 85983232 = 9605143 := boundary boundary327 ok327

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q328 : List (ℕ × ℕ) := [(228932,9629278),(262144,9632781)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok328 : PLift (Checked 85983232 9605143 q328) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok328 : Checked 85983232 9605143 q328 := certificate_ok328.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary329 : Fc 15414 86245376 = 9632781 := boundary boundary328 ok328

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q329 : List (ℕ × ℕ) := [(262144,9660403)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok329 : PLift (Checked 86245376 9632781 q329) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok329 : Checked 86245376 9632781 q329 := certificate_ok329.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary330 : Fc 15414 86507520 = 9660403 := boundary boundary329 ok329

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q330 : List (ℕ × ℕ) := [(262144,9688131)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok330 : PLift (Checked 86507520 9660403 q330) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok330 : Checked 86507520 9660403 q330 := certificate_ok330.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary331 : Fc 15414 86769664 = 9688131 := boundary boundary330 ok330

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q331 : List (ℕ × ℕ) := [(262144,9715773)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok331 : PLift (Checked 86769664 9688131 q331) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok331 : Checked 86769664 9688131 q331 := certificate_ok331.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary332 : Fc 15414 87031808 = 9715773 := boundary boundary331 ok331

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q332 : List (ℕ × ℕ) := [(262144,9743326)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok332 : PLift (Checked 87031808 9715773 q332) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok332 : Checked 87031808 9715773 q332 := certificate_ok332.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary333 : Fc 15414 87293952 = 9743326 := boundary boundary332 ok332

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q333 : List (ℕ × ℕ) := [(262144,9770880)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok333 : PLift (Checked 87293952 9743326 q333) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok333 : Checked 87293952 9743326 q333 := certificate_ok333.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary334 : Fc 15414 87556096 = 9770880 := boundary boundary333 ok333

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q334 : List (ℕ × ℕ) := [(262144,9798616)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok334 : PLift (Checked 87556096 9770880 q334) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok334 : Checked 87556096 9770880 q334 := certificate_ok334.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary335 : Fc 15414 87818240 = 9798616 := boundary boundary334 ok334

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q335 : List (ℕ × ℕ) := [(262144,9826229)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok335 : PLift (Checked 87818240 9798616 q335) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok335 : Checked 87818240 9798616 q335 := certificate_ok335.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary336 : Fc 15414 88080384 = 9826229 := boundary boundary335 ok335

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q336 : List (ℕ × ℕ) := [(64566,9833018),(262144,9853799)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok336 : PLift (Checked 88080384 9826229 q336) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok336 : Checked 88080384 9826229 q336 := certificate_ok336.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary337 : Fc 15414 88342528 = 9853799 := boundary boundary336 ok336

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q337 : List (ℕ × ℕ) := [(262144,9881557)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok337 : PLift (Checked 88342528 9853799 q337) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok337 : Checked 88342528 9853799 q337 := certificate_ok337.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary338 : Fc 15414 88604672 = 9881557 := boundary boundary337 ok337

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q338 : List (ℕ × ℕ) := [(262144,9909117)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok338 : PLift (Checked 88604672 9881557 q338) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok338 : Checked 88604672 9881557 q338 := certificate_ok338.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary339 : Fc 15414 88866816 = 9909117 := boundary boundary338 ok338

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q339 : List (ℕ × ℕ) := [(262144,9936883)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok339 : PLift (Checked 88866816 9909117 q339) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok339 : Checked 88866816 9909117 q339 := certificate_ok339.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary340 : Fc 15414 89128960 = 9936883 := boundary boundary339 ok339

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q340 : List (ℕ × ℕ) := [(262144,9964331)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok340 : PLift (Checked 89128960 9936883 q340) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok340 : Checked 89128960 9936883 q340 := certificate_ok340.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary341 : Fc 15414 89391104 = 9964331 := boundary boundary340 ok340

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q341 : List (ℕ × ℕ) := [(262144,9991936)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok341 : PLift (Checked 89391104 9964331 q341) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok341 : Checked 89391104 9964331 q341 := certificate_ok341.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary342 : Fc 15414 89653248 = 9991936 := boundary boundary341 ok341

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q342 : List (ℕ × ℕ) := [(262144,10019715)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok342 : PLift (Checked 89653248 9991936 q342) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok342 : Checked 89653248 9991936 q342 := certificate_ok342.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary343 : Fc 15414 89915392 = 10019715 := boundary boundary342 ok342

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q343 : List (ℕ × ℕ) := [(63218,10026300),(262144,10047237)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok343 : PLift (Checked 89915392 10019715 q343) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok343 : Checked 89915392 10019715 q343 := certificate_ok343.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary344 : Fc 15414 90177536 = 10047237 := boundary boundary343 ok343

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q344 : List (ℕ × ℕ) := [(262144,10074684)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok344 : PLift (Checked 90177536 10047237 q344) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok344 : Checked 90177536 10047237 q344 := certificate_ok344.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary345 : Fc 15414 90439680 = 10074684 := boundary boundary344 ok344

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q345 : List (ℕ × ℕ) := [(262144,10102174)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok345 : PLift (Checked 90439680 10074684 q345) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok345 : Checked 90439680 10074684 q345 := certificate_ok345.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary346 : Fc 15414 90701824 = 10102174 := boundary boundary345 ok345

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q346 : List (ℕ × ℕ) := [(262144,10129697)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok346 : PLift (Checked 90701824 10102174 q346) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok346 : Checked 90701824 10102174 q346 := certificate_ok346.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary347 : Fc 15414 90963968 = 10129697 := boundary boundary346 ok346

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q347 : List (ℕ × ℕ) := [(262144,10157142)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok347 : PLift (Checked 90963968 10129697 q347) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok347 : Checked 90963968 10129697 q347 := certificate_ok347.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary348 : Fc 15414 91226112 = 10157142 := boundary boundary347 ok347

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q348 : List (ℕ × ℕ) := [(262144,10184575)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok348 : PLift (Checked 91226112 10157142 q348) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok348 : Checked 91226112 10157142 q348 := certificate_ok348.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary349 : Fc 15414 91488256 = 10184575 := boundary boundary348 ok348

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q349 : List (ℕ × ℕ) := [(229892,10208744),(262144,10212139)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok349 : PLift (Checked 91488256 10184575 q349) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok349 : Checked 91488256 10184575 q349 := certificate_ok349.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary350 : Fc 15414 91750400 = 10212139 := boundary boundary349 ok349

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q350 : List (ℕ × ℕ) := [(262144,10239760)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok350 : PLift (Checked 91750400 10212139 q350) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok350 : Checked 91750400 10212139 q350 := certificate_ok350.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary351 : Fc 15414 92012544 = 10239760 := boundary boundary350 ok350

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q351 : List (ℕ × ℕ) := [(262144,10267411)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok351 : PLift (Checked 92012544 10239760 q351) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok351 : Checked 92012544 10239760 q351 := certificate_ok351.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary352 : Fc 15414 92274688 = 10267411 := boundary boundary351 ok351

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q352 : List (ℕ × ℕ) := [(262144,10294993)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok352 : PLift (Checked 92274688 10267411 q352) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok352 : Checked 92274688 10267411 q352 := certificate_ok352.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary353 : Fc 15414 92536832 = 10294993 := boundary boundary352 ok352

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q353 : List (ℕ × ℕ) := [(262144,10322622)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok353 : PLift (Checked 92536832 10294993 q353) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok353 : Checked 92536832 10294993 q353 := certificate_ok353.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary354 : Fc 15414 92798976 = 10322622 := boundary boundary353 ok353

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q354 : List (ℕ × ℕ) := [(262144,10350135)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok354 : PLift (Checked 92798976 10322622 q354) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok354 : Checked 92798976 10322622 q354 := certificate_ok354.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary355 : Fc 15414 93061120 = 10350135 := boundary boundary354 ok354

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q355 : List (ℕ × ℕ) := [(262144,10377689)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok355 : PLift (Checked 93061120 10350135 q355) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok355 : Checked 93061120 10350135 q355 := certificate_ok355.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary356 : Fc 15414 93323264 = 10377689 := boundary boundary355 ok355

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q356 : List (ℕ × ℕ) := [(36880,10381586),(262144,10405175)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok356 : PLift (Checked 93323264 10377689 q356) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok356 : Checked 93323264 10377689 q356 := certificate_ok356.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary357 : Fc 15414 93585408 = 10405175 := boundary boundary356 ok356

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q357 : List (ℕ × ℕ) := [(262144,10432714)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok357 : PLift (Checked 93585408 10405175 q357) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok357 : Checked 93585408 10405175 q357 := certificate_ok357.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary358 : Fc 15414 93847552 = 10432714 := boundary boundary357 ok357

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q358 : List (ℕ × ℕ) := [(262144,10460262)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok358 : PLift (Checked 93847552 10432714 q358) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok358 : Checked 93847552 10432714 q358 := certificate_ok358.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary359 : Fc 15414 94109696 = 10460262 := boundary boundary358 ok358

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q359 : List (ℕ × ℕ) := [(262144,10487680)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok359 : PLift (Checked 94109696 10460262 q359) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok359 : Checked 94109696 10460262 q359 := certificate_ok359.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary360 : Fc 15414 94371840 = 10487680 := boundary boundary359 ok359

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q360 : List (ℕ × ℕ) := [(262144,10515270)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok360 : PLift (Checked 94371840 10487680 q360) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok360 : Checked 94371840 10487680 q360 := certificate_ok360.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary361 : Fc 15414 94633984 = 10515270 := boundary boundary360 ok360

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q361 : List (ℕ × ℕ) := [(262144,10542708)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok361 : PLift (Checked 94633984 10515270 q361) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok361 : Checked 94633984 10515270 q361 := certificate_ok361.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary362 : Fc 15414 94896128 = 10542708 := boundary boundary361 ok361

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q362 : List (ℕ × ℕ) := [(19594,10544766),(262144,10570291)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok362 : PLift (Checked 94896128 10542708 q362) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok362 : Checked 94896128 10542708 q362 := certificate_ok362.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary363 : Fc 15414 95158272 = 10570291 := boundary boundary362 ok362

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q363 : List (ℕ × ℕ) := [(262144,10597719)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok363 : PLift (Checked 95158272 10570291 q363) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok363 : Checked 95158272 10570291 q363 := certificate_ok363.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary364 : Fc 15414 95420416 = 10597719 := boundary boundary363 ok363

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q364 : List (ℕ × ℕ) := [(262144,10625109)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok364 : PLift (Checked 95420416 10597719 q364) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok364 : Checked 95420416 10597719 q364 := certificate_ok364.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary365 : Fc 15414 95682560 = 10625109 := boundary boundary364 ok364

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q365 : List (ℕ × ℕ) := [(262144,10652430)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok365 : PLift (Checked 95682560 10625109 q365) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok365 : Checked 95682560 10625109 q365 := certificate_ok365.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary366 : Fc 15414 95944704 = 10652430 := boundary boundary365 ok365

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q366 : List (ℕ × ℕ) := [(262144,10679956)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok366 : PLift (Checked 95944704 10652430 q366) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok366 : Checked 95944704 10652430 q366 := certificate_ok366.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary367 : Fc 15414 96206848 = 10679956 := boundary boundary366 ok366

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q367 : List (ℕ × ℕ) := [(177494,10698607),(262144,10707475)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok367 : PLift (Checked 96206848 10679956 q367) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok367 : Checked 96206848 10679956 q367 := certificate_ok367.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary368 : Fc 15414 96468992 = 10707475 := boundary boundary367 ok367

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q368 : List (ℕ × ℕ) := [(262144,10734886)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok368 : PLift (Checked 96468992 10707475 q368) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok368 : Checked 96468992 10707475 q368 := certificate_ok368.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary369 : Fc 15414 96731136 = 10734886 := boundary boundary368 ok368

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q369 : List (ℕ × ℕ) := [(262144,10762538)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok369 : PLift (Checked 96731136 10734886 q369) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok369 : Checked 96731136 10734886 q369 := certificate_ok369.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary370 : Fc 15414 96993280 = 10762538 := boundary boundary369 ok369

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q370 : List (ℕ × ℕ) := [(262144,10790051)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok370 : PLift (Checked 96993280 10762538 q370) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok370 : Checked 96993280 10762538 q370 := certificate_ok370.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary371 : Fc 15414 97255424 = 10790051 := boundary boundary370 ok370

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q371 : List (ℕ × ℕ) := [(262144,10817626)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok371 : PLift (Checked 97255424 10790051 q371) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok371 : Checked 97255424 10790051 q371 := certificate_ok371.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary372 : Fc 15414 97517568 = 10817626 := boundary boundary371 ok371

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q372 : List (ℕ × ℕ) := [(251343,10843841),(262144,10845004)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok372 : PLift (Checked 97517568 10817626 q372) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok372 : Checked 97517568 10817626 q372 := certificate_ok372.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary373 : Fc 15414 97779712 = 10845004 := boundary boundary372 ok372

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q373 : List (ℕ × ℕ) := [(262144,10872486)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok373 : PLift (Checked 97779712 10845004 q373) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok373 : Checked 97779712 10845004 q373 := certificate_ok373.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary374 : Fc 15414 98041856 = 10872486 := boundary boundary373 ok373

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q374 : List (ℕ × ℕ) := [(262144,10899791)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok374 : PLift (Checked 98041856 10872486 q374) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok374 : Checked 98041856 10872486 q374 := certificate_ok374.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary375 : Fc 15414 98304000 = 10899791 := boundary boundary374 ok374

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q375 : List (ℕ × ℕ) := [(262144,10927201)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok375 : PLift (Checked 98304000 10899791 q375) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok375 : Checked 98304000 10899791 q375 := certificate_ok375.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary376 : Fc 15414 98566144 = 10927201 := boundary boundary375 ok375

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q376 : List (ℕ × ℕ) := [(262144,10954547)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok376 : PLift (Checked 98566144 10927201 q376) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok376 : Checked 98566144 10927201 q376 := certificate_ok376.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary377 : Fc 15414 98828288 = 10954547 := boundary boundary376 ok376

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q377 : List (ℕ × ℕ) := [(247729,10980364),(262144,10981835)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok377 : PLift (Checked 98828288 10954547 q377) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok377 : Checked 98828288 10954547 q377 := certificate_ok377.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary378 : Fc 15414 99090432 = 10981835 := boundary boundary377 ok377

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q378 : List (ℕ × ℕ) := [(262144,11009435)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok378 : PLift (Checked 99090432 10981835 q378) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok378 : Checked 99090432 10981835 q378 := certificate_ok378.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary379 : Fc 15414 99352576 = 11009435 := boundary boundary378 ok378

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q379 : List (ℕ × ℕ) := [(262144,11036755)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok379 : PLift (Checked 99352576 11009435 q379) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok379 : Checked 99352576 11009435 q379 := certificate_ok379.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary380 : Fc 15414 99614720 = 11036755 := boundary boundary379 ok379

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q380 : List (ℕ × ℕ) := [(262144,11064207)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok380 : PLift (Checked 99614720 11036755 q380) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok380 : Checked 99614720 11036755 q380 := certificate_ok380.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary381 : Fc 15414 99876864 = 11064207 := boundary boundary380 ok380

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q381 : List (ℕ × ℕ) := [(262144,11091821)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok381 : PLift (Checked 99876864 11064207 q381) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok381 : Checked 99876864 11064207 q381 := certificate_ok381.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary382 : Fc 15414 100139008 = 11091821 := boundary boundary381 ok381

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q382 : List (ℕ × ℕ) := [(165716,11109091),(262144,11119165)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok382 : PLift (Checked 100139008 11091821 q382) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok382 : Checked 100139008 11091821 q382 := certificate_ok382.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary383 : Fc 15414 100401152 = 11119165 := boundary boundary382 ok382

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q383 : List (ℕ × ℕ) := [(262144,11146580)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok383 : PLift (Checked 100401152 11119165 q383) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok383 : Checked 100401152 11119165 q383 := certificate_ok383.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary384 : Fc 15414 100663296 = 11146580 := boundary boundary383 ok383

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q384 : List (ℕ × ℕ) := [(262144,11173992)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok384 : PLift (Checked 100663296 11146580 q384) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok384 : Checked 100663296 11146580 q384 := certificate_ok384.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary385 : Fc 15414 100925440 = 11173992 := boundary boundary384 ok384

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q385 : List (ℕ × ℕ) := [(262144,11201433)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok385 : PLift (Checked 100925440 11173992 q385) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok385 : Checked 100925440 11173992 q385 := certificate_ok385.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary386 : Fc 15414 101187584 = 11201433 := boundary boundary385 ok385

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q386 : List (ℕ × ℕ) := [(262144,11228789)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok386 : PLift (Checked 101187584 11201433 q386) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok386 : Checked 101187584 11201433 q386 := certificate_ok386.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary387 : Fc 15414 101449728 = 11228789 := boundary boundary386 ok386

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q387 : List (ℕ × ℕ) := [(13539,11230164),(262144,11256255)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok387 : PLift (Checked 101449728 11228789 q387) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok387 : Checked 101449728 11228789 q387 := certificate_ok387.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary388 : Fc 15414 101711872 = 11256255 := boundary boundary387 ok387

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q388 : List (ℕ × ℕ) := [(262144,11283644)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok388 : PLift (Checked 101711872 11256255 q388) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok388 : Checked 101711872 11256255 q388 := certificate_ok388.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary389 : Fc 15414 101974016 = 11283644 := boundary boundary388 ok388

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q389 : List (ℕ × ℕ) := [(262144,11311016)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok389 : PLift (Checked 101974016 11283644 q389) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok389 : Checked 101974016 11283644 q389 := certificate_ok389.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary390 : Fc 15414 102236160 = 11311016 := boundary boundary389 ok389

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q390 : List (ℕ × ℕ) := [(262144,11338480)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok390 : PLift (Checked 102236160 11311016 q390) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok390 : Checked 102236160 11311016 q390 := certificate_ok390.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary391 : Fc 15414 102498304 = 11338480 := boundary boundary390 ok390

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q391 : List (ℕ × ℕ) := [(54620,11344167),(262144,11365852)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok391 : PLift (Checked 102498304 11338480 q391) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok391 : Checked 102498304 11338480 q391 := certificate_ok391.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary392 : Fc 15414 102760448 = 11365852 := boundary boundary391 ok391

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q392 : List (ℕ × ℕ) := [(262144,11393188)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok392 : PLift (Checked 102760448 11365852 q392) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok392 : Checked 102760448 11365852 q392 := certificate_ok392.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary393 : Fc 15414 103022592 = 11393188 := boundary boundary392 ok392

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q393 : List (ℕ × ℕ) := [(262144,11420587)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok393 : PLift (Checked 103022592 11393188 q393) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok393 : Checked 103022592 11393188 q393 := certificate_ok393.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary394 : Fc 15414 103284736 = 11420587 := boundary boundary393 ok393

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q394 : List (ℕ × ℕ) := [(262144,11447989)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok394 : PLift (Checked 103284736 11420587 q394) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok394 : Checked 103284736 11420587 q394 := certificate_ok394.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary395 : Fc 15414 103546880 = 11447989 := boundary boundary394 ok394

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q395 : List (ℕ × ℕ) := [(32071,11451328),(262144,11475438)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok395 : PLift (Checked 103546880 11447989 q395) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok395 : Checked 103546880 11447989 q395 := certificate_ok395.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary396 : Fc 15414 103809024 = 11475438 := boundary boundary395 ok395

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q396 : List (ℕ × ℕ) := [(262144,11502794)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok396 : PLift (Checked 103809024 11475438 q396) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok396 : Checked 103809024 11475438 q396 := certificate_ok396.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary397 : Fc 15414 104071168 = 11502794 := boundary boundary396 ok396

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q397 : List (ℕ × ℕ) := [(262144,11530087)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok397 : PLift (Checked 104071168 11502794 q397) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok397 : Checked 104071168 11502794 q397 := certificate_ok397.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary398 : Fc 15414 104333312 = 11530087 := boundary boundary397 ok397

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q398 : List (ℕ × ℕ) := [(210088,11551958),(262144,11557423)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok398 : PLift (Checked 104333312 11530087 q398) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok398 : Checked 104333312 11530087 q398 := certificate_ok398.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary399 : Fc 15414 104595456 = 11557423 := boundary boundary398 ok398

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q399 : List (ℕ × ℕ) := [(262144,11584958)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok399 : PLift (Checked 104595456 11557423 q399) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok399 : Checked 104595456 11557423 q399 := certificate_ok399.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary400 : Fc 15414 104857600 = 11584958 := boundary boundary399 ok399

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q400 : List (ℕ × ℕ) := [(262144,11612285)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok400 : PLift (Checked 104857600 11584958 q400) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok400 : Checked 104857600 11584958 q400 := certificate_ok400.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary401 : Fc 15414 105119744 = 11612285 := boundary boundary400 ok400

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q401 : List (ℕ × ℕ) := [(262144,11639543)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok401 : PLift (Checked 105119744 11612285 q401) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok401 : Checked 105119744 11612285 q401 := certificate_ok401.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary402 : Fc 15414 105381888 = 11639543 := boundary boundary401 ok401

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q402 : List (ℕ × ℕ) := [(67182,11646555),(262144,11666905)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok402 : PLift (Checked 105381888 11639543 q402) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok402 : Checked 105381888 11639543 q402 := certificate_ok402.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary403 : Fc 15414 105644032 = 11666905 := boundary boundary402 ok402

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q403 : List (ℕ × ℕ) := [(262144,11694302)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok403 : PLift (Checked 105644032 11666905 q403) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok403 : Checked 105644032 11666905 q403 := certificate_ok403.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary404 : Fc 15414 105906176 = 11694302 := boundary boundary403 ok403

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q404 : List (ℕ × ℕ) := [(262144,11721606)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok404 : PLift (Checked 105906176 11694302 q404) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok404 : Checked 105906176 11694302 q404 := certificate_ok404.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary405 : Fc 15414 106168320 = 11721606 := boundary boundary404 ok404

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q405 : List (ℕ × ℕ) := [(132123,11735372),(262144,11748855)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok405 : PLift (Checked 106168320 11721606 q405) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok405 : Checked 106168320 11721606 q405 := certificate_ok405.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary406 : Fc 15414 106430464 = 11748855 := boundary boundary405 ok405

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q406 : List (ℕ × ℕ) := [(262144,11776288)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok406 : PLift (Checked 106430464 11748855 q406) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok406 : Checked 106430464 11748855 q406 := certificate_ok406.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary407 : Fc 15414 106692608 = 11776288 := boundary boundary406 ok406

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q407 : List (ℕ × ℕ) := [(262144,11803472)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok407 : PLift (Checked 106692608 11776288 q407) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok407 : Checked 106692608 11776288 q407 := certificate_ok407.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary408 : Fc 15414 106954752 = 11803472 := boundary boundary407 ok407

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q408 : List (ℕ × ℕ) := [(145044,11818619),(262144,11830776)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok408 : PLift (Checked 106954752 11803472 q408) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok408 : Checked 106954752 11803472 q408 := certificate_ok408.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary409 : Fc 15414 107216896 = 11830776 := boundary boundary408 ok408

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q409 : List (ℕ × ℕ) := [(262144,11858283)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok409 : PLift (Checked 107216896 11830776 q409) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok409 : Checked 107216896 11830776 q409 := certificate_ok409.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary410 : Fc 15414 107479040 = 11858283 := boundary boundary409 ok409

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q410 : List (ℕ × ℕ) := [(262144,11885643)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok410 : PLift (Checked 107479040 11858283 q410) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok410 : Checked 107479040 11858283 q410 := certificate_ok410.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary411 : Fc 15414 107741184 = 11885643 := boundary boundary410 ok410

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q411 : List (ℕ × ℕ) := [(107835,11896875),(262144,11912934)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok411 : PLift (Checked 107741184 11885643 q411) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok411 : Checked 107741184 11885643 q411 := certificate_ok411.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary412 : Fc 15414 108003328 = 11912934 := boundary boundary411 ok411

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q412 : List (ℕ × ℕ) := [(262144,11940277)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok412 : PLift (Checked 108003328 11912934 q412) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok412 : Checked 108003328 11912934 q412 := certificate_ok412.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary413 : Fc 15414 108265472 = 11940277 := boundary boundary412 ok412

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q413 : List (ℕ × ℕ) := [(262144,11967466)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok413 : PLift (Checked 108265472 11940277 q413) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok413 : Checked 108265472 11940277 q413 := certificate_ok413.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary414 : Fc 15414 108527616 = 11967466 := boundary boundary413 ok413

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q414 : List (ℕ × ℕ) := [(25707,11970128),(262144,11994821)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok414 : PLift (Checked 108527616 11967466 q414) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok414 : Checked 108527616 11967466 q414 := certificate_ok414.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary415 : Fc 15414 108789760 = 11994821 := boundary boundary414 ok414

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q415 : List (ℕ × ℕ) := [(262144,12022090)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok415 : PLift (Checked 108789760 11994821 q415) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok415 : Checked 108789760 11994821 q415 := certificate_ok415.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary416 : Fc 15414 109051904 = 12022090 := boundary boundary415 ok415

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q416 : List (ℕ × ℕ) := [(160696,12038811),(262144,12049351)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok416 : PLift (Checked 109051904 12022090 q416) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok416 : Checked 109051904 12022090 q416 := certificate_ok416.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary417 : Fc 15414 109314048 = 12049351 := boundary boundary416 ok416

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q417 : List (ℕ × ℕ) := [(262144,12076679)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok417 : PLift (Checked 109314048 12049351 q417) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok417 : Checked 109314048 12049351 q417 := certificate_ok417.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary418 : Fc 15414 109576192 = 12076679 := boundary boundary417 ok417

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q418 : List (ℕ × ℕ) := [(254555,12103139),(262144,12103959)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok418 : PLift (Checked 109576192 12076679 q418) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok418 : Checked 109576192 12076679 q418 := certificate_ok418.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary419 : Fc 15414 109838336 = 12103959 := boundary boundary418 ok418

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q419 : List (ℕ × ℕ) := [(262144,12131199)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok419 : PLift (Checked 109838336 12103959 q419) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok419 : Checked 109838336 12103959 q419 := certificate_ok419.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary420 : Fc 15414 110100480 = 12131199 := boundary boundary419 ok419

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q420 : List (ℕ × ℕ) := [(262144,12158425)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok420 : PLift (Checked 110100480 12131199 q420) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok420 : Checked 110100480 12131199 q420 := certificate_ok420.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary421 : Fc 15414 110362624 = 12158425 := boundary boundary420 ok420

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q421 : List (ℕ × ℕ) := [(47075,12163240),(262144,12185724)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok421 : PLift (Checked 110362624 12158425 q421) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok421 : Checked 110362624 12158425 q421 := certificate_ok421.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary422 : Fc 15414 110624768 = 12185724 := boundary boundary421 ok421

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q422 : List (ℕ × ℕ) := [(262144,12212991)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok422 : PLift (Checked 110624768 12185724 q422) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok422 : Checked 110624768 12185724 q422 := certificate_ok422.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary423 : Fc 15414 110886912 = 12212991 := boundary boundary422 ok422

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q423 : List (ℕ × ℕ) := [(63696,12219612),(262144,12240391)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok423 : PLift (Checked 110886912 12212991 q423) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok423 : Checked 110886912 12212991 q423 := certificate_ok423.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary424 : Fc 15414 111149056 = 12240391 := boundary boundary423 ok423

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q424 : List (ℕ × ℕ) := [(262144,12267637)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok424 : PLift (Checked 111149056 12240391 q424) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok424 : Checked 111149056 12240391 q424 := certificate_ok424.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary425 : Fc 15414 111411200 = 12267637 := boundary boundary424 ok424

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q425 : List (ℕ × ℕ) := [(46756,12272476),(262144,12295031)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok425 : PLift (Checked 111411200 12267637 q425) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok425 : Checked 111411200 12267637 q425 := certificate_ok425.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary426 : Fc 15414 111673344 = 12295031 := boundary boundary425 ok425

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q426 : List (ℕ × ℕ) := [(260388,12322150),(262144,12322330)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok426 : PLift (Checked 111673344 12295031 q426) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok426 : Checked 111673344 12295031 q426 := certificate_ok426.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary427 : Fc 15414 111935488 = 12322330 := boundary boundary426 ok426

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q427 : List (ℕ × ℕ) := [(262144,12349694)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok427 : PLift (Checked 111935488 12322330 q427) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok427 : Checked 111935488 12322330 q427 := certificate_ok427.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary428 : Fc 15414 112197632 = 12349694 := boundary boundary427 ok427

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q428 : List (ℕ × ℕ) := [(183166,12368652),(262144,12376837)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok428 : PLift (Checked 112197632 12349694 q428) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok428 : Checked 112197632 12349694 q428 := certificate_ok428.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary429 : Fc 15414 112459776 = 12376837 := boundary boundary428 ok428

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q429 : List (ℕ × ℕ) := [(262144,12404043)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok429 : PLift (Checked 112459776 12376837 q429) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok429 : Checked 112459776 12376837 q429 := certificate_ok429.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary430 : Fc 15414 112721920 = 12404043 := boundary boundary429 ok429

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q430 : List (ℕ × ℕ) := [(77396,12412059),(262144,12431291)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok430 : PLift (Checked 112721920 12404043 q430) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok430 : Checked 112721920 12404043 q430 := certificate_ok430.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary431 : Fc 15414 112984064 = 12431291 := boundary boundary430 ok430

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q431 : List (ℕ × ℕ) := [(205915,12452714),(262144,12458577)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok431 : PLift (Checked 112984064 12431291 q431) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok431 : Checked 112984064 12431291 q431 := certificate_ok431.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary432 : Fc 15414 113246208 = 12458577 := boundary boundary431 ok431

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q432 : List (ℕ × ℕ) := [(262144,12485831)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok432 : PLift (Checked 113246208 12458577 q432) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok432 : Checked 113246208 12458577 q432 := certificate_ok432.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary433 : Fc 15414 113508352 = 12485831 := boundary boundary432 ok432

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q433 : List (ℕ × ℕ) := [(47522,12490801),(262144,12513088)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok433 : PLift (Checked 113508352 12485831 q433) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok433 : Checked 113508352 12485831 q433 := certificate_ok433.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary434 : Fc 15414 113770496 = 12513088 := boundary boundary433 ok433

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q434 : List (ℕ × ℕ) := [(128161,12526293),(262144,12540114)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok434 : PLift (Checked 113770496 12513088 q434) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok434 : Checked 113770496 12513088 q434 := certificate_ok434.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary435 : Fc 15414 114032640 = 12540114 := boundary boundary434 ok434

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q435 : List (ℕ × ℕ) := [(185445,12559475),(262144,12567431)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok435 : PLift (Checked 114032640 12540114 q435) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok435 : Checked 114032640 12540114 q435 := certificate_ok435.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary436 : Fc 15414 114294784 = 12567431 := boundary boundary435 ok435

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q436 : List (ℕ × ℕ) := [(221939,12590611),(262144,12594768)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok436 : PLift (Checked 114294784 12567431 q436) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok436 : Checked 114294784 12567431 q436 := certificate_ok436.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary437 : Fc 15414 114556928 = 12594768 := boundary boundary436 ok436

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q437 : List (ℕ × ℕ) := [(240019,12619606),(262144,12621857)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok437 : PLift (Checked 114556928 12594768 q437) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok437 : Checked 114556928 12594768 q437 := certificate_ok437.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary438 : Fc 15414 114819072 = 12621857 := boundary boundary437 ok437

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q438 : List (ℕ × ℕ) := [(238830,12646815),(262144,12649194)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok438 : PLift (Checked 114819072 12621857 q438) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok438 : Checked 114819072 12621857 q438 := certificate_ok438.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary439 : Fc 15414 115081216 = 12649194 := boundary boundary438 ok438

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q439 : List (ℕ × ℕ) := [(221567,12672245),(262144,12676506)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok439 : PLift (Checked 115081216 12649194 q439) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok439 : Checked 115081216 12649194 q439 := certificate_ok439.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary440 : Fc 15414 115343360 = 12676506 := boundary boundary439 ok439

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q440 : List (ℕ × ℕ) := [(188293,12696072),(262144,12703739)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok440 : PLift (Checked 115343360 12676506 q440) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok440 : Checked 115343360 12676506 q440 := certificate_ok440.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary441 : Fc 15414 115605504 = 12703739 := boundary boundary440 ok440

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q441 : List (ℕ × ℕ) := [(140592,12718427),(262144,12731022)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok441 : PLift (Checked 115605504 12703739 q441) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok441 : Checked 115605504 12703739 q441 := certificate_ok441.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary442 : Fc 15414 115867648 = 12731022 := boundary boundary441 ok441

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q442 : List (ℕ × ℕ) := [(79643,12739271),(262144,12758183)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok442 : PLift (Checked 115867648 12731022 q442) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok442 : Checked 115867648 12731022 q442 := certificate_ok442.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary443 : Fc 15414 116129792 = 12758183 := boundary boundary442 ok442

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q443 : List (ℕ × ℕ) := [(5095,12758717),(180109,12776807),(262144,12785364)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok443 : PLift (Checked 116129792 12758183 q443) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok443 : Checked 116129792 12758183 q443 := certificate_ok443.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary444 : Fc 15414 116391936 = 12785364 := boundary boundary443 ok443

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q444 : List (ℕ × ℕ) := [(80775,12793799),(233703,12809551),(262144,12812453)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok444 : PLift (Checked 116391936 12785364 q444) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok444 : Checked 116391936 12785364 q444 := certificate_ok444.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary445 : Fc 15414 116654080 = 12812453 := boundary boundary444 ok444

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q445 : List (ℕ × ℕ) := [(113327,12824187),(245051,12837849),(262144,12839571)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok445 : PLift (Checked 116654080 12812453 q445) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok445 : Checked 116654080 12812453 q445 := certificate_ok445.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary446 : Fc 15414 116916224 = 12839571 := boundary boundary445 ok445

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q446 : List (ℕ × ℕ) := [(105865,12850493),(219661,12862340),(262144,12866705)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok446 : PLift (Checked 116916224 12839571 q446) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok446 : Checked 116916224 12839571 q446 := certificate_ok446.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary447 : Fc 15414 117178368 = 12866705 := boundary boundary446 ok446

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q447 : List (ℕ × ℕ) := [(64140,12873358),(163302,12883647),(255903,12893430),(262144,12894055)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok447 : PLift (Checked 117178368 12866705 q447) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok447 : Checked 117178368 12866705 q447 := certificate_ok447.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary448 : Fc 15414 117440512 = 12894055 := boundary boundary447 ok447

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q448 : List (ℕ × ℕ) := [(81806,12902546),(163850,12911043),(240323,12919070),(262144,12921334)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok448 : PLift (Checked 117440512 12894055 q448) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok448 : Checked 117440512 12894055 q448 := certificate_ok448.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary449 : Fc 15414 117702656 = 12921334 := boundary boundary448 ok448

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q449 : List (ℕ × ℕ) := [(50422,12926528),(117544,12933539),(180643,12940004),(238828,12946026),(262144,12948441)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok449 : PLift (Checked 117702656 12921334 q449) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok449 : Checked 117702656 12921334 q449 := certificate_ok449.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary450 : Fc 15414 117964800 = 12948441 := boundary boundary449 ok449

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q450 : List (ℕ × ℕ) := [(30882,12951642),(81426,12956916),(128892,12961896),(173712,12966539),(215499,12970885),(254613,12974904),(262144,12975658)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok450 : PLift (Checked 117964800 12948441 q450) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok450 : Checked 117964800 12948441 q450 := certificate_ok450.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary451 : Fc 15414 118226944 = 12975658 := boundary boundary450 ok450

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q451 : List (ℕ × ℕ) := [(28640,12978611),(62003,12982132),(93692,12985424),(123320,12988460),(150644,12991284),(176060,12993944),(200000,12996463),(222671,12998809),(243785,13001013),(262144,13002981)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok451 : PLift (Checked 118226944 12975658 q451) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok451 : Checked 118226944 12975658 q451 := certificate_ok451.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary452 : Fc 15414 118489088 = 13002981 := boundary boundary451 ok451

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q452 : List (ℕ × ℕ) := [(1477,13003127),(20503,13005086),(38134,13006937),(54793,13008642),(70138,13010223),(84367,13011725),(97885,13013128),(110512,13014449),(122401,13015693),(133597,13016872),(144208,13017951),(153919,13018954),(162946,13019885),(171325,13020751),(179119,13021559),(186391,13022325),(193285,13023056),(199864,13023697),(205633,13024304),(211096,13024880),(216280,13025439),(221311,13025953),(225937,13026429),(230221,13026882),(234298,13027286),(237934,13027654),(241246,13028001),(244369,13028317),(247213,13028616),(249904,13028895),(252415,13029138),(254602,13029374),(256726,13029610),(258850,13029827),(260803,13030019),(262144,13030162)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok452 : PLift (Checked 118489088 13002981 q452) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok452 : Checked 118489088 13002981 q452 := certificate_ok452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary453 : Fc 15414 118751232 = 13030162 := boundary boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q453 : List (ℕ × ℕ) := [(387,13030200),(2016,13030369),(3537,13030534),(5022,13030684),(6372,13030835),(7731,13030982),(9054,13031126),(10350,13031260),(11556,13031379),(12627,13031489),(13617,13031593),(14553,13031698),(15498,13031796),(16380,13031894),(17262,13031985),(18081,13032071),(18855,13032162),(19674,13032250),(20466,13032336),(21240,13032417),(21969,13032484),(22572,13032554),(23202,13032620),(23796,13032682),(24354,13032743),(24903,13032799),(25407,13032857),(25929,13032911),(26415,13032957),(26829,13032999),(27207,13033026),(27450,13033051),(27675,13033081),(27945,13033103),(28143,13033119),(28287,13033133),(28413,13033147),(28539,13033159),(28647,13033169),(28737,13033175),(28791,13033179),(28827,13033182),(28854,13033187),(28899,13033190),(28926,13033193),(28953,13033197),(28989,13033200),(29016,13033202),(29034,13033204),(29052,13033206),(29070,13033209),(29097,13033213),(29133,13033215),(29151,13033217),(29169,13033220),(29196,13033223),(29223,13033229),(29277,13033232),(29304,13033236),(29340,13033241),(29385,13033250),(29466,13033260),(29556,13033271),(29655,13033282),(29754,13033289),(29817,13033296),(29880,13033304),(29952,13033314),(30042,13033325),(30141,13033338),(30258,13033352),(30384,13033363),(30483,13033381),(30645,13033403),(30843,13033420),(30996,13033435),(31131,13033453),(31293,13033471),(31455,13033487),(31599,13033508),(31788,13033532),(32004,13033563),(32283,13033589),(32517,13033613),(32733,13033630),(32886,13033645),(33021,13033657),(33129,13033673),(33273,13033683),(33363,13033698),(33498,13033717),(33669,13033732),(33804,13033746),(33930,13033766),(34110,13033783),(34263,13033796),(34380,13033807),(34479,13033814),(34542,13033816),(262144,13057515)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok453 : PLift (Checked 118751232 13030162 q453) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok453 : Checked 118751232 13030162 q453 := certificate_ok453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_1 : Nat.primeCounting' 2930497 = 212158 := point 154528 210358 boundary5 ok5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_2 : Nat.primeCounting' 6749341 = 460670 := point 228942 458870 boundary12 ok12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_3 : Nat.primeCounting' 11222557 = 740257 := point 106254 738457 boundary21 ok21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_4 : Nat.primeCounting' 16255123 = 1046462 := point 1097 1044662 boundary31 ok31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_5 : Nat.primeCounting' 21766813 = 1375413 := point 135502 1373613 boundary41 ok41

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_6 : Nat.primeCounting' 27687931 = 1723214 := point 212477 1721414 boundary52 ok52

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_7 : Nat.primeCounting' 33948349 = 2086431 := point 196958 2084631 boundary64 ok64

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_8 : Nat.primeCounting' 40486255 = 2461462 := point 58039 2459662 boundary77 ok77

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_9 : Nat.primeCounting' 47236813 = 2845060 := point 25446 2843260 boundary90 ok90

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_10 : Nat.primeCounting' 54141577 = 3234147 := point 69956 3232347 boundary103 ok103

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_11 : Nat.primeCounting' 61145143 = 3626088 := point 163867 3624288 boundary116 ok116

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_12 : Nat.primeCounting' 68200081 = 4018399 := point 21320 4016599 boundary130 ok130

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_13 : Nat.primeCounting' 75261679 = 4408771 := point 144247 4406971 boundary143 ok143

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_14 : Nat.primeCounting' 82288375 = 4795173 := point 249723 4793373 boundary156 ok156

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_15 : Nat.primeCounting' 89243611 = 5175893 := point 57325 5174093 boundary170 ok170

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_16 : Nat.primeCounting' 96096571 = 5549398 := point 75933 5547598 boundary183 ok183

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_17 : Nat.primeCounting' 102819661 = 5914512 := point 29606 5912712 boundary196 ok196

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_18 : Nat.primeCounting' 109391713 = 6270330 := point 169904 6268530 boundary208 ok208

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_19 : Nat.primeCounting' 115796437 = 6615540 := point 226538 6613740 boundary220 ok220

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_20 : Nat.primeCounting' 122010217 = 6949592 := point 187700 6947792 boundary232 ok232

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_21 : Nat.primeCounting' 128023153 = 7272283 := point 48440 7270483 boundary244 ok244

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_22 : Nat.primeCounting' 133831591 = 7582964 := point 69075 7581164 boundary255 ok255

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_23 : Nat.primeCounting' 139423849 = 7881420 := point 243764 7879620 boundary265 ok265

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_24 : Nat.primeCounting' 144796057 = 8167803 := point 46284 8166003 boundary276 ok276

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_25 : Nat.primeCounting' 149950951 = 8441844 := point 2291 8440044 boundary286 ok286

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_26 : Nat.primeCounting' 154883689 = 8703394 := point 109364 8701594 boundary295 ok295

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_27 : Nat.primeCounting' 159591589 = 8952789 := point 104018 8950989 boundary304 ok304

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_28 : Nat.primeCounting' 164080699 = 9190409 := point 251421 9188609 boundary312 ok312

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_29 : Nat.primeCounting' 168357859 = 9416324 := point 30705 9414524 boundary321 ok321

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_30 : Nat.primeCounting' 172424329 = 9631078 := point 228932 9629278 boundary328 ok328

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_31 : Nat.primeCounting' 176289901 = 9834818 := point 64566 9833018 boundary336 ok336

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_32 : Nat.primeCounting' 179957221 = 10028100 := point 63218 10026300 boundary343 ok343

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_33 : Nat.primeCounting' 183436297 = 10210544 := point 229892 10208744 boundary349 ok349

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_34 : Nat.primeCounting' 186720289 = 10383386 := point 36880 10381586 boundary356 ok356

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_35 : Nat.primeCounting' 189831445 = 10546566 := point 19594 10544766 boundary362 ok362

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_36 : Nat.primeCounting' 192768685 = 10700407 := point 177494 10698607 boundary367 ok367

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_37 : Nat.primeCounting' 195537823 = 10845641 := point 251343 10843841 boundary372 ok372

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_38 : Nat.primeCounting' 198152035 = 10982164 := point 247729 10980364 boundary377 ok377

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_39 : Nat.primeCounting' 200609449 = 11110891 := point 165716 11109091 boundary382 ok382

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_40 : Nat.primeCounting' 202926535 = 11231964 := point 13539 11230164 boundary387 ok387

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_41 : Nat.primeCounting' 205105849 = 11345967 := point 54620 11344167 boundary391 ok391

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_42 : Nat.primeCounting' 207157903 = 11453128 := point 32071 11451328 boundary395 ok395

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_43 : Nat.primeCounting' 209086801 = 11553758 := point 210088 11551958 boundary398 ok398

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_44 : Nat.primeCounting' 210898141 = 11648355 := point 67182 11646555 boundary402 ok402

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_45 : Nat.primeCounting' 212600887 = 11737172 := point 132123 11735372 boundary405 ok405

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_46 : Nat.primeCounting' 214199593 = 11820419 := point 145044 11818619 boundary408 ok408

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_47 : Nat.primeCounting' 215698039 = 11898675 := point 107835 11896875 boundary411 ok411

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_48 : Nat.primeCounting' 217106647 = 11971928 := point 25707 11970128 boundary414 ok414

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_49 : Nat.primeCounting' 218425201 = 12040611 := point 160696 12038811 boundary416 ok416

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_50 : Nat.primeCounting' 219661495 = 12104939 := point 254555 12103139 boundary418 ok418

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_51 : Nat.primeCounting' 220819399 = 12165040 := point 47075 12163240 boundary421 ok421

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_52 : Nat.primeCounting' 221901217 = 12221412 := point 63696 12219612 boundary423 ok423

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_53 : Nat.primeCounting' 222915913 = 12274276 := point 46756 12272476 boundary425 ok425

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_54 : Nat.primeCounting' 223867465 = 12323950 := point 260388 12322150 boundary426 ok426

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_55 : Nat.primeCounting' 224761597 = 12370452 := point 183166 12368652 boundary428 ok428

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_56 : Nat.primeCounting' 225598633 = 12413859 := point 77396 12412059 boundary430 ok430

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_57 : Nat.primeCounting' 226379959 = 12454514 := point 205915 12452714 boundary431 ok431

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_58 : Nat.primeCounting' 227111749 = 12492601 := point 47522 12490801 boundary433 ok433

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_59 : Nat.primeCounting' 227797315 = 12528093 := point 128161 12526293 boundary434 ok434

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_60 : Nat.primeCounting' 228436171 = 12561275 := point 185445 12559475 boundary435 ok435

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_61 : Nat.primeCounting' 229033447 = 12592411 := point 221939 12590611 boundary436 ok436

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_62 : Nat.primeCounting' 229593895 = 12621406 := point 240019 12619606 boundary437 ok437

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_63 : Nat.primeCounting' 230115805 = 12648615 := point 238830 12646815 boundary438 ok438

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_64 : Nat.primeCounting' 230605567 = 12674045 := point 221567 12672245 boundary439 ok439

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_65 : Nat.primeCounting' 231063307 = 12697872 := point 188293 12696072 boundary440 ok440

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_66 : Nat.primeCounting' 231492193 = 12720227 := point 140592 12718427 boundary441 ok441

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_67 : Nat.primeCounting' 231894583 = 12741071 := point 79643 12739271 boundary442 ok442

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_68 : Nat.primeCounting' 232269775 = 12760517 := point 5095 12758717 boundary443 ok443

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_69 : Nat.primeCounting' 232619803 = 12778607 := point 180109 12776807 boundary443 ok443

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_70 : Nat.primeCounting' 232945423 = 12795599 := point 80775 12793799 boundary444 ok444

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_71 : Nat.primeCounting' 233251279 = 12811351 := point 233703 12809551 boundary444 ok444

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_72 : Nat.primeCounting' 233534815 = 12825987 := point 113327 12824187 boundary445 ok445

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_73 : Nat.primeCounting' 233798263 = 12839649 := point 245051 12837849 boundary445 ok445

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_74 : Nat.primeCounting' 234044179 = 12852293 := point 105865 12850493 boundary446 ok446

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_75 : Nat.primeCounting' 234271771 = 12864140 := point 219661 12862340 boundary446 ok446

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_76 : Nat.primeCounting' 234485017 = 12875158 := point 64140 12873358 boundary447 ok447

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_77 : Nat.primeCounting' 234683341 = 12885447 := point 163302 12883647 boundary447 ok447

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_78 : Nat.primeCounting' 234868543 = 12895230 := point 255903 12893430 boundary447 ok447

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_79 : Nat.primeCounting' 235044637 = 12904346 := point 81806 12902546 boundary448 ok448

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_80 : Nat.primeCounting' 235208725 = 12912843 := point 163850 12911043 boundary448 ok448

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_81 : Nat.primeCounting' 235361671 = 12920870 := point 240323 12919070 boundary448 ok448

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_82 : Nat.primeCounting' 235506157 = 12928328 := point 50422 12926528 boundary449 ok449

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_83 : Nat.primeCounting' 235640401 = 12935339 := point 117544 12933539 boundary449 ok449

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_84 : Nat.primeCounting' 235766599 = 12941804 := point 180643 12940004 boundary449 ok449

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_85 : Nat.primeCounting' 235882969 = 12947826 := point 238828 12946026 boundary449 ok449

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_86 : Nat.primeCounting' 235991365 = 12953442 := point 30882 12951642 boundary450 ok450

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_87 : Nat.primeCounting' 236092453 = 12958716 := point 81426 12956916 boundary450 ok450

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_88 : Nat.primeCounting' 236187385 = 12963696 := point 128892 12961896 boundary450 ok450

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_89 : Nat.primeCounting' 236277025 = 12968339 := point 173712 12966539 boundary450 ok450

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_90 : Nat.primeCounting' 236360599 = 12972685 := point 215499 12970885 boundary450 ok450

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_91 : Nat.primeCounting' 236438827 = 12976704 := point 254613 12974904 boundary450 ok450

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_92 : Nat.primeCounting' 236511169 = 12980411 := point 28640 12978611 boundary451 ok451

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_93 : Nat.primeCounting' 236577895 = 12983932 := point 62003 12982132 boundary451 ok451

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_94 : Nat.primeCounting' 236641273 = 12987224 := point 93692 12985424 boundary451 ok451

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_95 : Nat.primeCounting' 236700529 = 12990260 := point 123320 12988460 boundary451 ok451

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_96 : Nat.primeCounting' 236755177 = 12993084 := point 150644 12991284 boundary451 ok451

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_97 : Nat.primeCounting' 236806009 = 12995744 := point 176060 12993944 boundary451 ok451

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_98 : Nat.primeCounting' 236853889 = 12998263 := point 200000 12996463 boundary451 ok451

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_99 : Nat.primeCounting' 236899231 = 13000609 := point 222671 12998809 boundary451 ok451

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_100 : Nat.primeCounting' 236941459 = 13002813 := point 243785 13001013 boundary451 ok451

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_101 : Nat.primeCounting' 236981131 = 13004927 := point 1477 13003127 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_102 : Nat.primeCounting' 237019183 = 13006886 := point 20503 13005086 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_103 : Nat.primeCounting' 237054445 = 13008737 := point 38134 13006937 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_104 : Nat.primeCounting' 237087763 = 13010442 := point 54793 13008642 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_105 : Nat.primeCounting' 237118453 = 13012023 := point 70138 13010223 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_106 : Nat.primeCounting' 237146911 = 13013525 := point 84367 13011725 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_107 : Nat.primeCounting' 237173947 = 13014928 := point 97885 13013128 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_108 : Nat.primeCounting' 237199201 = 13016249 := point 110512 13014449 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_109 : Nat.primeCounting' 237222979 = 13017493 := point 122401 13015693 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_110 : Nat.primeCounting' 237245371 = 13018672 := point 133597 13016872 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_111 : Nat.primeCounting' 237266593 = 13019751 := point 144208 13017951 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_112 : Nat.primeCounting' 237286015 = 13020754 := point 153919 13018954 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_113 : Nat.primeCounting' 237304069 = 13021685 := point 162946 13019885 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_114 : Nat.primeCounting' 237320827 = 13022551 := point 171325 13020751 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_115 : Nat.primeCounting' 237336415 = 13023359 := point 179119 13021559 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_116 : Nat.primeCounting' 237350959 = 13024125 := point 186391 13022325 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_117 : Nat.primeCounting' 237364747 = 13024856 := point 193285 13023056 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_118 : Nat.primeCounting' 237377905 = 13025497 := point 199864 13023697 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_119 : Nat.primeCounting' 237389443 = 13026104 := point 205633 13024304 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_120 : Nat.primeCounting' 237400369 = 13026680 := point 211096 13024880 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_121 : Nat.primeCounting' 237410737 = 13027239 := point 216280 13025439 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_122 : Nat.primeCounting' 237420799 = 13027753 := point 221311 13025953 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_123 : Nat.primeCounting' 237430051 = 13028229 := point 225937 13026429 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_124 : Nat.primeCounting' 237438619 = 13028682 := point 230221 13026882 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_125 : Nat.primeCounting' 237446773 = 13029086 := point 234298 13027286 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_126 : Nat.primeCounting' 237454045 = 13029454 := point 237934 13027654 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_127 : Nat.primeCounting' 237460669 = 13029801 := point 241246 13028001 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_128 : Nat.primeCounting' 237466915 = 13030117 := point 244369 13028317 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_129 : Nat.primeCounting' 237472603 = 13030416 := point 247213 13028616 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_130 : Nat.primeCounting' 237477985 = 13030695 := point 249904 13028895 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_131 : Nat.primeCounting' 237483007 = 13030938 := point 252415 13029138 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_132 : Nat.primeCounting' 237487381 = 13031174 := point 254602 13029374 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_133 : Nat.primeCounting' 237491629 = 13031410 := point 256726 13029610 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_134 : Nat.primeCounting' 237495877 = 13031627 := point 258850 13029827 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_135 : Nat.primeCounting' 237499783 = 13031819 := point 260803 13030019 boundary452 ok452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_136 : Nat.primeCounting' 237503239 = 13032000 := point 387 13030200 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_137 : Nat.primeCounting' 237506497 = 13032169 := point 2016 13030369 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_138 : Nat.primeCounting' 237509539 = 13032334 := point 3537 13030534 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_139 : Nat.primeCounting' 237512509 = 13032484 := point 5022 13030684 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_140 : Nat.primeCounting' 237515209 = 13032635 := point 6372 13030835 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_141 : Nat.primeCounting' 237517927 = 13032782 := point 7731 13030982 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_142 : Nat.primeCounting' 237520573 = 13032926 := point 9054 13031126 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_143 : Nat.primeCounting' 237523165 = 13033060 := point 10350 13031260 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_144 : Nat.primeCounting' 237525577 = 13033179 := point 11556 13031379 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_145 : Nat.primeCounting' 237527719 = 13033289 := point 12627 13031489 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_146 : Nat.primeCounting' 237529699 = 13033393 := point 13617 13031593 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_147 : Nat.primeCounting' 237531571 = 13033498 := point 14553 13031698 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_148 : Nat.primeCounting' 237533461 = 13033596 := point 15498 13031796 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_149 : Nat.primeCounting' 237535225 = 13033694 := point 16380 13031894 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_150 : Nat.primeCounting' 237536989 = 13033785 := point 17262 13031985 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_151 : Nat.primeCounting' 237538627 = 13033871 := point 18081 13032071 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_152 : Nat.primeCounting' 237540175 = 13033962 := point 18855 13032162 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_153 : Nat.primeCounting' 237541813 = 13034050 := point 19674 13032250 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_154 : Nat.primeCounting' 237543397 = 13034136 := point 20466 13032336 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_155 : Nat.primeCounting' 237544945 = 13034217 := point 21240 13032417 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_156 : Nat.primeCounting' 237546403 = 13034284 := point 21969 13032484 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_157 : Nat.primeCounting' 237547609 = 13034354 := point 22572 13032554 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_158 : Nat.primeCounting' 237548869 = 13034420 := point 23202 13032620 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_159 : Nat.primeCounting' 237550057 = 13034482 := point 23796 13032682 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_160 : Nat.primeCounting' 237551173 = 13034543 := point 24354 13032743 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_161 : Nat.primeCounting' 237552271 = 13034599 := point 24903 13032799 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_162 : Nat.primeCounting' 237553279 = 13034657 := point 25407 13032857 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_163 : Nat.primeCounting' 237554323 = 13034711 := point 25929 13032911 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_164 : Nat.primeCounting' 237555295 = 13034757 := point 26415 13032957 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_165 : Nat.primeCounting' 237556123 = 13034799 := point 26829 13032999 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_166 : Nat.primeCounting' 237556879 = 13034826 := point 27207 13033026 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_167 : Nat.primeCounting' 237557365 = 13034851 := point 27450 13033051 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_168 : Nat.primeCounting' 237557815 = 13034881 := point 27675 13033081 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_169 : Nat.primeCounting' 237558355 = 13034903 := point 27945 13033103 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_170 : Nat.primeCounting' 237558751 = 13034919 := point 28143 13033119 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_171 : Nat.primeCounting' 237559039 = 13034933 := point 28287 13033133 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_172 : Nat.primeCounting' 237559291 = 13034947 := point 28413 13033147 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_173 : Nat.primeCounting' 237559543 = 13034959 := point 28539 13033159 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_174 : Nat.primeCounting' 237559759 = 13034969 := point 28647 13033169 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_175 : Nat.primeCounting' 237559939 = 13034975 := point 28737 13033175 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_176 : Nat.primeCounting' 237560047 = 13034979 := point 28791 13033179 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_177 : Nat.primeCounting' 237560119 = 13034982 := point 28827 13033182 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_178 : Nat.primeCounting' 237560173 = 13034987 := point 28854 13033187 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_179 : Nat.primeCounting' 237560263 = 13034990 := point 28899 13033190 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_180 : Nat.primeCounting' 237560317 = 13034993 := point 28926 13033193 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_181 : Nat.primeCounting' 237560371 = 13034997 := point 28953 13033197 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_182 : Nat.primeCounting' 237560443 = 13035000 := point 28989 13033200 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_183 : Nat.primeCounting' 237560497 = 13035002 := point 29016 13033202 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_184 : Nat.primeCounting' 237560533 = 13035004 := point 29034 13033204 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_185 : Nat.primeCounting' 237560569 = 13035006 := point 29052 13033206 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_186 : Nat.primeCounting' 237560605 = 13035009 := point 29070 13033209 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_187 : Nat.primeCounting' 237560659 = 13035013 := point 29097 13033213 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_188 : Nat.primeCounting' 237560731 = 13035015 := point 29133 13033215 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_189 : Nat.primeCounting' 237560767 = 13035017 := point 29151 13033217 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_190 : Nat.primeCounting' 237560803 = 13035020 := point 29169 13033220 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_191 : Nat.primeCounting' 237560857 = 13035023 := point 29196 13033223 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_192 : Nat.primeCounting' 237560911 = 13035029 := point 29223 13033229 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_193 : Nat.primeCounting' 237561019 = 13035032 := point 29277 13033232 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_194 : Nat.primeCounting' 237561073 = 13035036 := point 29304 13033236 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_195 : Nat.primeCounting' 237561145 = 13035041 := point 29340 13033241 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_196 : Nat.primeCounting' 237561235 = 13035050 := point 29385 13033250 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_197 : Nat.primeCounting' 237561397 = 13035060 := point 29466 13033260 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_198 : Nat.primeCounting' 237561577 = 13035071 := point 29556 13033271 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_199 : Nat.primeCounting' 237561775 = 13035082 := point 29655 13033282 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_200 : Nat.primeCounting' 237561973 = 13035089 := point 29754 13033289 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_201 : Nat.primeCounting' 237562099 = 13035096 := point 29817 13033296 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_202 : Nat.primeCounting' 237562225 = 13035104 := point 29880 13033304 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_203 : Nat.primeCounting' 237562369 = 13035114 := point 29952 13033314 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_204 : Nat.primeCounting' 237562549 = 13035125 := point 30042 13033325 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_205 : Nat.primeCounting' 237562747 = 13035138 := point 30141 13033338 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_206 : Nat.primeCounting' 237562981 = 13035152 := point 30258 13033352 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_207 : Nat.primeCounting' 237563233 = 13035163 := point 30384 13033363 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_208 : Nat.primeCounting' 237563431 = 13035181 := point 30483 13033381 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_209 : Nat.primeCounting' 237563755 = 13035203 := point 30645 13033403 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_210 : Nat.primeCounting' 237564151 = 13035220 := point 30843 13033420 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_211 : Nat.primeCounting' 237564457 = 13035235 := point 30996 13033435 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_212 : Nat.primeCounting' 237564727 = 13035253 := point 31131 13033453 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_213 : Nat.primeCounting' 237565051 = 13035271 := point 31293 13033471 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_214 : Nat.primeCounting' 237565375 = 13035287 := point 31455 13033487 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_215 : Nat.primeCounting' 237565663 = 13035308 := point 31599 13033508 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_216 : Nat.primeCounting' 237566041 = 13035332 := point 31788 13033532 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_217 : Nat.primeCounting' 237566473 = 13035363 := point 32004 13033563 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_218 : Nat.primeCounting' 237567031 = 13035389 := point 32283 13033589 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_219 : Nat.primeCounting' 237567499 = 13035413 := point 32517 13033613 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_220 : Nat.primeCounting' 237567931 = 13035430 := point 32733 13033630 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_221 : Nat.primeCounting' 237568237 = 13035445 := point 32886 13033645 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_222 : Nat.primeCounting' 237568507 = 13035457 := point 33021 13033657 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_223 : Nat.primeCounting' 237568723 = 13035473 := point 33129 13033673 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_224 : Nat.primeCounting' 237569011 = 13035483 := point 33273 13033683 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_225 : Nat.primeCounting' 237569191 = 13035498 := point 33363 13033698 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_226 : Nat.primeCounting' 237569461 = 13035517 := point 33498 13033717 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_227 : Nat.primeCounting' 237569803 = 13035532 := point 33669 13033732 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_228 : Nat.primeCounting' 237570073 = 13035546 := point 33804 13033746 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_229 : Nat.primeCounting' 237570325 = 13035566 := point 33930 13033766 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_230 : Nat.primeCounting' 237570685 = 13035583 := point 34110 13033783 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_231 : Nat.primeCounting' 237570991 = 13035596 := point 34263 13033796 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_232 : Nat.primeCounting' 237571225 = 13035607 := point 34380 13033807 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_233 : Nat.primeCounting' 237571423 = 13035614 := point 34479 13033814 boundary453 ok453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank18_234 : Nat.primeCounting' 237571549 = 13035616 := point 34542 13033816 boundary453 ok453

end W854.Slope18Ranks

namespace W854.Slope18Trajectory
open W854.Forward W854.Slope18Ranks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def values18 : List ℕ := [212159,460671,740258,1046463,1375414,1723215,2086432,2461463,2845061,3234148,3626089,4018400,4408772,4795174,5175894,5549399,5914513,6270331,6615541,6949593,7272284,7582965,7881421,8167804,8441845,8703395,8952790,9190410,9416325,9631079,9834819,10028101,10210545,10383387,10546567,10700408,10845642,10982165,11110892,11231965,11345968,11453129,11553759,11648356,11737173,11820420,11898676,11971929,12040612,12104940,12165041,12221413,12274277,12323951,12370453,12413860,12454515,12492602,12528094,12561276,12592412,12621407,12648616,12674046,12697873,12720228,12741072,12760518,12778608,12795600,12811352,12825988,12839650,12852294,12864141,12875159,12885448,12895231,12904347,12912844,12920871,12928329,12935340,12941805,12947827,12953443,12958717,12963697,12968340,12972686,12976705,12980412,12983933,12987225,12990261,12993085,12995745,12998264,13000610,13002814,13004928,13006887,13008738,13010443,13012024,13013526,13014929,13016250,13017494,13018673,13019752,13020755,13021686,13022552,13023360,13024126,13024857,13025498,13026105,13026681,13027240,13027754,13028230,13028683,13029087,13029455,13029802,13030118,13030417,13030696,13030939,13031175,13031411,13031628,13031820,13032001,13032170,13032335,13032485,13032636,13032783,13032927,13033061,13033180,13033290,13033394,13033499,13033597,13033695,13033786,13033872,13033963,13034051,13034137,13034218,13034285,13034355,13034421,13034483,13034544,13034600,13034658,13034712,13034758,13034800,13034827,13034852,13034882,13034904,13034920,13034934,13034948,13034960,13034970,13034976,13034980,13034983,13034988,13034991,13034994,13034998,13035001,13035003,13035005,13035007,13035010,13035014,13035016,13035018,13035021,13035024,13035030,13035033,13035037,13035042,13035051,13035061,13035072,13035083,13035090,13035097,13035105,13035115,13035126,13035139,13035153,13035164,13035182,13035204,13035221,13035236,13035254,13035272,13035288,13035309,13035333,13035364,13035390,13035414,13035431,13035446,13035458,13035474,13035484,13035499,13035518,13035533,13035547,13035567,13035584,13035597,13035608,13035615,13035617]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ranks18 : List (ℕ × ℕ) := [(2930497,212158),(6749341,460670),(11222557,740257),(16255123,1046462),(21766813,1375413),(27687931,1723214),(33948349,2086431),(40486255,2461462),(47236813,2845060),(54141577,3234147),(61145143,3626088),(68200081,4018399),(75261679,4408771),(82288375,4795173),(89243611,5175893),(96096571,5549398),(102819661,5914512),(109391713,6270330),(115796437,6615540),(122010217,6949592),(128023153,7272283),(133831591,7582964),(139423849,7881420),(144796057,8167803),(149950951,8441844),(154883689,8703394),(159591589,8952789),(164080699,9190409),(168357859,9416324),(172424329,9631078),(176289901,9834818),(179957221,10028100),(183436297,10210544),(186720289,10383386),(189831445,10546566),(192768685,10700407),(195537823,10845641),(198152035,10982164),(200609449,11110891),(202926535,11231964),(205105849,11345967),(207157903,11453128),(209086801,11553758),(210898141,11648355),(212600887,11737172),(214199593,11820419),(215698039,11898675),(217106647,11971928),(218425201,12040611),(219661495,12104939),(220819399,12165040),(221901217,12221412),(222915913,12274276),(223867465,12323950),(224761597,12370452),(225598633,12413859),(226379959,12454514),(227111749,12492601),(227797315,12528093),(228436171,12561275),(229033447,12592411),(229593895,12621406),(230115805,12648615),(230605567,12674045),(231063307,12697872),(231492193,12720227),(231894583,12741071),(232269775,12760517),(232619803,12778607),(232945423,12795599),(233251279,12811351),(233534815,12825987),(233798263,12839649),(234044179,12852293),(234271771,12864140),(234485017,12875158),(234683341,12885447),(234868543,12895230),(235044637,12904346),(235208725,12912843),(235361671,12920870),(235506157,12928328),(235640401,12935339),(235766599,12941804),(235882969,12947826),(235991365,12953442),(236092453,12958716),(236187385,12963696),(236277025,12968339),(236360599,12972685),(236438827,12976704),(236511169,12980411),(236577895,12983932),(236641273,12987224),(236700529,12990260),(236755177,12993084),(236806009,12995744),(236853889,12998263),(236899231,13000609),(236941459,13002813),(236981131,13004927),(237019183,13006886),(237054445,13008737),(237087763,13010442),(237118453,13012023),(237146911,13013525),(237173947,13014928),(237199201,13016249),(237222979,13017493),(237245371,13018672),(237266593,13019751),(237286015,13020754),(237304069,13021685),(237320827,13022551),(237336415,13023359),(237350959,13024125),(237364747,13024856),(237377905,13025497),(237389443,13026104),(237400369,13026680),(237410737,13027239),(237420799,13027753),(237430051,13028229),(237438619,13028682),(237446773,13029086),(237454045,13029454),(237460669,13029801),(237466915,13030117),(237472603,13030416),(237477985,13030695),(237483007,13030938),(237487381,13031174),(237491629,13031410),(237495877,13031627),(237499783,13031819),(237503239,13032000),(237506497,13032169),(237509539,13032334),(237512509,13032484),(237515209,13032635),(237517927,13032782),(237520573,13032926),(237523165,13033060),(237525577,13033179),(237527719,13033289),(237529699,13033393),(237531571,13033498),(237533461,13033596),(237535225,13033694),(237536989,13033785),(237538627,13033871),(237540175,13033962),(237541813,13034050),(237543397,13034136),(237544945,13034217),(237546403,13034284),(237547609,13034354),(237548869,13034420),(237550057,13034482),(237551173,13034543),(237552271,13034599),(237553279,13034657),(237554323,13034711),(237555295,13034757),(237556123,13034799),(237556879,13034826),(237557365,13034851),(237557815,13034881),(237558355,13034903),(237558751,13034919),(237559039,13034933),(237559291,13034947),(237559543,13034959),(237559759,13034969),(237559939,13034975),(237560047,13034979),(237560119,13034982),(237560173,13034987),(237560263,13034990),(237560317,13034993),(237560371,13034997),(237560443,13035000),(237560497,13035002),(237560533,13035004),(237560569,13035006),(237560605,13035009),(237560659,13035013),(237560731,13035015),(237560767,13035017),(237560803,13035020),(237560857,13035023),(237560911,13035029),(237561019,13035032),(237561073,13035036),(237561145,13035041),(237561235,13035050),(237561397,13035060),(237561577,13035071),(237561775,13035082),(237561973,13035089),(237562099,13035096),(237562225,13035104),(237562369,13035114),(237562549,13035125),(237562747,13035138),(237562981,13035152),(237563233,13035163),(237563431,13035181),(237563755,13035203),(237564151,13035220),(237564457,13035235),(237564727,13035253),(237565051,13035271),(237565375,13035287),(237565663,13035308),(237566041,13035332),(237566473,13035363),(237567031,13035389),(237567499,13035413),(237567931,13035430),(237568237,13035445),(237568507,13035457),(237568723,13035473),(237569011,13035483),(237569191,13035498),(237569461,13035517),(237569803,13035532),(237570073,13035546),(237570325,13035566),(237570685,13035583),(237570991,13035596),(237571225,13035607),(237571423,13035614),(237571549,13035616)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked18 : AllRanks ranks18 :=
  ⟨rank18_1.ge, rank18_2.ge, rank18_3.ge, rank18_4.ge, rank18_5.ge, rank18_6.ge, rank18_7.ge, rank18_8.ge, rank18_9.ge, rank18_10.ge, rank18_11.ge, rank18_12.ge, rank18_13.ge, rank18_14.ge, rank18_15.ge, rank18_16.ge, rank18_17.ge, rank18_18.ge, rank18_19.ge, rank18_20.ge, rank18_21.ge, rank18_22.ge, rank18_23.ge, rank18_24.ge, rank18_25.ge, rank18_26.ge, rank18_27.ge, rank18_28.ge, rank18_29.ge, rank18_30.ge, rank18_31.ge, rank18_32.ge, rank18_33.ge, rank18_34.ge, rank18_35.ge, rank18_36.ge, rank18_37.ge, rank18_38.ge, rank18_39.ge, rank18_40.ge, rank18_41.ge, rank18_42.ge, rank18_43.ge, rank18_44.ge, rank18_45.ge, rank18_46.ge, rank18_47.ge, rank18_48.ge, rank18_49.ge, rank18_50.ge, rank18_51.ge, rank18_52.ge, rank18_53.ge, rank18_54.ge, rank18_55.ge, rank18_56.ge, rank18_57.ge, rank18_58.ge, rank18_59.ge, rank18_60.ge, rank18_61.ge, rank18_62.ge, rank18_63.ge, rank18_64.ge, rank18_65.ge, rank18_66.ge, rank18_67.ge, rank18_68.ge, rank18_69.ge, rank18_70.ge, rank18_71.ge, rank18_72.ge, rank18_73.ge, rank18_74.ge, rank18_75.ge, rank18_76.ge, rank18_77.ge, rank18_78.ge, rank18_79.ge, rank18_80.ge, rank18_81.ge, rank18_82.ge, rank18_83.ge, rank18_84.ge, rank18_85.ge, rank18_86.ge, rank18_87.ge, rank18_88.ge, rank18_89.ge, rank18_90.ge, rank18_91.ge, rank18_92.ge, rank18_93.ge, rank18_94.ge, rank18_95.ge, rank18_96.ge, rank18_97.ge, rank18_98.ge, rank18_99.ge, rank18_100.ge, rank18_101.ge, rank18_102.ge, rank18_103.ge, rank18_104.ge, rank18_105.ge, rank18_106.ge, rank18_107.ge, rank18_108.ge, rank18_109.ge, rank18_110.ge, rank18_111.ge, rank18_112.ge, rank18_113.ge, rank18_114.ge, rank18_115.ge, rank18_116.ge, rank18_117.ge, rank18_118.ge, rank18_119.ge, rank18_120.ge, rank18_121.ge, rank18_122.ge, rank18_123.ge, rank18_124.ge, rank18_125.ge, rank18_126.ge, rank18_127.ge, rank18_128.ge, rank18_129.ge, rank18_130.ge, rank18_131.ge, rank18_132.ge, rank18_133.ge, rank18_134.ge, rank18_135.ge, rank18_136.ge, rank18_137.ge, rank18_138.ge, rank18_139.ge, rank18_140.ge, rank18_141.ge, rank18_142.ge, rank18_143.ge, rank18_144.ge, rank18_145.ge, rank18_146.ge, rank18_147.ge, rank18_148.ge, rank18_149.ge, rank18_150.ge, rank18_151.ge, rank18_152.ge, rank18_153.ge, rank18_154.ge, rank18_155.ge, rank18_156.ge, rank18_157.ge, rank18_158.ge, rank18_159.ge, rank18_160.ge, rank18_161.ge, rank18_162.ge, rank18_163.ge, rank18_164.ge, rank18_165.ge, rank18_166.ge, rank18_167.ge, rank18_168.ge, rank18_169.ge, rank18_170.ge, rank18_171.ge, rank18_172.ge, rank18_173.ge, rank18_174.ge, rank18_175.ge, rank18_176.ge, rank18_177.ge, rank18_178.ge, rank18_179.ge, rank18_180.ge, rank18_181.ge, rank18_182.ge, rank18_183.ge, rank18_184.ge, rank18_185.ge, rank18_186.ge, rank18_187.ge, rank18_188.ge, rank18_189.ge, rank18_190.ge, rank18_191.ge, rank18_192.ge, rank18_193.ge, rank18_194.ge, rank18_195.ge, rank18_196.ge, rank18_197.ge, rank18_198.ge, rank18_199.ge, rank18_200.ge, rank18_201.ge, rank18_202.ge, rank18_203.ge, rank18_204.ge, rank18_205.ge, rank18_206.ge, rank18_207.ge, rank18_208.ge, rank18_209.ge, rank18_210.ge, rank18_211.ge, rank18_212.ge, rank18_213.ge, rank18_214.ge, rank18_215.ge, rank18_216.ge, rank18_217.ge, rank18_218.ge, rank18_219.ge, rank18_220.ge, rank18_221.ge, rank18_222.ge, rank18_223.ge, rank18_224.ge, rank18_225.ge, rank18_226.ge, rank18_227.ge, rank18_228.ge, rank18_229.ge, rank18_230.ge, rank18_231.ge, rank18_232.ge, rank18_233.ge, rank18_234.ge, trivial⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slope18 : 13035617 ≤ (step 18)^[850] 1 :=
  certifiedRanks values18 ranks18 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (allRanks_sound checked18)

end W854.Slope18Trajectory

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R2_H2_R1.H2 :=
  W854.Slope18Trajectory.slope18
