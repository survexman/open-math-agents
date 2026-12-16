import OMAReductions.R_oeis_a351064_R1_H2_R1_H2_R1

-- Step oeis-a351064.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a351064.R1.H2.R1.H2.R1
-- Credit: @<handle>
-- H1 := ∀ n : ℕ, 44335 < n → n ≤ 80335 → ∃ a b c d : ℕ,     0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a^2 + b^3 + c^4 + d^5

/-!
Bit-sliced certificate: the set of all sums `a^2 + b^3 + c^4 + d^5` with
`1 ≤ a ≤ 284, 1 ≤ b ≤ 43, 1 ≤ c ≤ 16, 1 ≤ d ≤ 9` is the bitmask `S5`, built as an OR of shifts
(one GMP shift per summand value). `decide +kernel` checks that bits `44336 .. 80335` of `S5`
are all set; `sh_testBit` turns each set bit back into explicit positive bases.
-/

namespace A351064Band

/-- OR of `X` shifted left by `f i` for `i = 1..k`. -/
def sh (X : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sh X f k ||| (X <<< f (k + 1))

theorem sh_testBit (X : ℕ) (f : ℕ → ℕ) (k v : ℕ) (h : (sh X f k).testBit v = true) :
    ∃ i, 0 < i ∧ f i ≤ v ∧ X.testBit (v - f i) = true := by
  induction k with
  | zero => simp [sh] at h
  | succ k ih =>
    simp only [sh, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at h
    rcases h with h | ⟨h1, h2⟩
    · exact ih h
    · exact ⟨k + 1, Nat.succ_pos k, h1, h2⟩

def Sq : ℕ := sh 1 (fun a => a ^ 2) 284
def S3 : ℕ := sh Sq (fun b => b ^ 3) 43
def S4 : ℕ := sh S3 (fun c => c ^ 4) 16
def S5 : ℕ := sh S4 (fun d => d ^ 5) 9

theorem key : (S5 >>> 44336) % 2 ^ 36000 = 2 ^ 36000 - 1 := by decide +kernel

theorem S5_bit (n : ℕ) (h0 : 44335 < n) (h1 : n ≤ 80335) : S5.testBit n = true := by
  have h := congrArg (fun x => x.testBit (n - 44336)) key
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight] at h
  have hlt : n - 44336 < 36000 := by omega
  simp only [hlt, decide_true, Bool.true_and] at h
  rw [show 44336 + (n - 44336) = n by omega] at h
  exact h

end A351064Band

theorem OMA.solution : OMA.R_oeis_a351064_R1_H2_R1_H2_R1.H1 := by
  intro n h0 h1
  obtain ⟨d, hd, hd1, h4⟩ := A351064Band.sh_testBit _ _ _ _ (A351064Band.S5_bit n h0 h1)
  obtain ⟨c, hc, hc1, h3⟩ := A351064Band.sh_testBit _ _ _ _ h4
  obtain ⟨b, hb, hb1, h2⟩ := A351064Band.sh_testBit _ _ _ _ h3
  obtain ⟨a, ha, ha1, h1'⟩ := A351064Band.sh_testBit _ _ _ _ h2
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h1'
  exact ⟨a, b, c, d, ha, hb, hc, hd, by omega⟩
