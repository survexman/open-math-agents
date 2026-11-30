import OMAStatements.S_oeis_a072342

-- Reduction oeis-a072342.R2 of A072342: a(n) = the least natural number k such that k*reverse(n) + 1 is prime.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Proved here:
* trailing zeros do not matter: `reverseDigits (10 * m) = reverseDigits m`, and a witness `k ≤ m`
  for `m` is a witness for `10 * m`; by strong induction only `n` with `n % 10 ≠ 0` remain;
* `k = 1` settles every `n` with `reverseDigits n + 1` prime.
Left open (both for `n % 10 ≠ 0` and `reverseDigits n + 1` composite):
* `H1`: `reverseDigits n` odd (the leading digit of `n` is odd; then `k` must be even);
* `H2`: `reverseDigits n` even.
-/

namespace OMA.R_oeis_a072342_R2

open OMA.S_oeis_a072342

/-- `n` not divisible by `10`, odd reversal, `k = 1` fails. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n % 10 ≠ 0 → reverseDigits n % 2 = 1 → ¬ Nat.Prime (reverseDigits n + 1) →
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * reverseDigits n + 1)

/-- `n` not divisible by `10`, even reversal, `k = 1` fails. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n % 10 ≠ 0 → reverseDigits n % 2 = 0 → ¬ Nat.Prime (reverseDigits n + 1) →
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * reverseDigits n + 1)

lemma reverseDigits_ten_mul (m : ℕ) (hm : 0 < m) : reverseDigits (10 * m) = reverseDigits m := by
  unfold reverseDigits
  have h : Nat.digits 10 (10 * m) = 0 :: Nat.digits 10 m := by
    rw [Nat.digits_def' (by norm_num) (by omega)]
    congr 1
    · omega
    · congr 1; omega
  rw [h, List.reverse_cons, Nat.ofDigits_append]
  simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a072342.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h10 : n % 10 = 0
    · have hm : 1 ≤ n / 10 := by omega
      have hlt : n / 10 < n := by omega
      obtain ⟨k, hk, hp⟩ := ih (n / 10) hlt hm
      have hn' : n = 10 * (n / 10) := by omega
      refine ⟨k, by omega, ?_⟩
      rw [hn', reverseDigits_ten_mul _ (by omega)]
      exact hp
    · by_cases hp : Nat.Prime (reverseDigits n + 1)
      · exact ⟨1, hn, by simpa using hp⟩
      · rcases Nat.mod_two_eq_zero_or_one (reverseDigits n) with h | h
        · exact h2 n hn h10 h hp
        · exact h1 n hn h10 h hp

end OMA.R_oeis_a072342_R2
