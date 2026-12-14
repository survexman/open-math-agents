import OMAReductions.R_oeis_a070993_R1

-- Step oeis-a070993.R1.H1: hypothesis H1 of reduction oeis-a070993.R1
-- Credit: @survexman
-- H1 := ∀ n i : ℕ, T^[i] n = n + 1 →   let b := ((Finset.range i).filter fun j => T^[j] n % 2 ≠ 0).card   let B := 3 ^ b   let C := 2 ^ b   let E := 2 ^ ((Finset.range i).filter fun j => T^[j] n % 2 = 0).card   B * (n + 1) ≤ E * (n + 1) + C ∧   C * E * (n + 3) ≤ C * B * n + 2 * E * B ∧   C * n ≤ 2 * B ^ 2

namespace OMA.Sol_a070993_H1
open OMA.S_oeis_a070993


open Finset in
theorem cardSucc (p : ℕ → Prop) [DecidablePred p] (i : ℕ) :
    ((range (i+1)).filter p).card = ((range i).filter p).card + if p i then 1 else 0 := by
  rw [card_filter, card_filter, sum_range_succ]

theorem inv (n : ℕ) : ∀ i : ℕ,
    let x := T^[i] n
    let b := ((Finset.range i).filter fun j => T^[j] n % 2 ≠ 0).card
    let e := ((Finset.range i).filter fun j => T^[j] n % 2 = 0).card
    b ≤ e + 1 ∧ (x % 2 = 1 → b ≤ e) ∧ 3^b*(n+1) ≤ 2^e*x + 2^b ∧ 3^b*n ≤ 2^e*x ∧
    2^b*2^e*x + 2*2^e*2^b ≤ 2^b*3^b*n + 2*2^e*3^b ∧
    (x % 2 = 1 → 2^b*2^e*x + 2^e*2^b ≤ 2^b*3^b*n + 2^e*3^b) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    simp only at ih ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    rw [cardSucc, cardSucc, Function.iterate_succ_apply']
    set x := T^[i] n
    set b := ((Finset.range i).filter fun j => T^[j] n % 2 ≠ 0).card
    set e := ((Finset.range i).filter fun j => T^[j] n % 2 = 0).card
    have hP : 2^b ≤ 3^b := Nat.pow_le_pow_left (by norm_num) b
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · have hT : T x = x / 2 := by simp [T, hx]
      have hx2 : x = 2 * (x/2) := by omega
      simp only [hx, ne_eq, not_true_eq_false, if_false, if_true, add_zero, hT, pow_succ]
      refine ⟨by omega, fun _ => by omega, ?_, ?_, ?_, ?_⟩ <;>
        rw [hx2] at h3 h4 h5 <;> clear_value x b e <;>
        generalize x / 2 = y at * <;> generalize 2^b = P at * <;>
        generalize 3^b = Q at * <;> generalize 2^e = R at *
      · nlinarith
      · nlinarith
      · nlinarith [Nat.mul_le_mul_left R hP]
      · intro _; nlinarith [Nat.mul_le_mul_left R hP]
    · have hT : T x = 3 * x + 1 := by simp [T, hx]
      have h6 := h6 hx
      have h2 := h2 hx
      have hbe : 2^b ≤ 2^e := Nat.pow_le_pow_right (by norm_num) h2
      simp only [hx, ne_eq, one_ne_zero, not_false_eq_true, if_false, if_true, add_zero, hT, pow_succ]
      refine ⟨by omega, fun h => by omega, ?_, ?_, ?_, ?_⟩ <;> clear_value x b e <;>
        generalize 2^b = P at * <;>
        generalize 3^b = Q at * <;> generalize 2^e = R at *
      · nlinarith
      · nlinarith
      · nlinarith
      · intro h; omega

theorem gapBound (P Q R n : ℕ) (hP1 : 1 ≤ P) (hPQ : P ≤ Q) (hQ : 3 ≤ Q) (ne : R ≠ Q)
    (lo : Q*(n+1) ≤ R*(n+1)+P) (hi : P*R*(n+1) + 2*R*P ≤ P*Q*n+2*R*Q) : P*n ≤ 2*Q^2 := by
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · have : n + 1 ≤ P := by nlinarith
    nlinarith
  · obtain ⟨d, rfl⟩ : ∃ d, R = Q + 1 + d := ⟨R - Q - 1, by omega⟩
    by_contra hc
    have hm : 2*Q^2+1 ≤ P*n := by omega
    nlinarith [Nat.mul_le_mul_right (1+d) hm, Nat.mul_le_mul_left d (Nat.mul_le_mul_left Q hQ)]

theorem final (n i : ℕ) (hi : T^[i] n = n + 1) :
    let b := ((Finset.range i).filter fun j => T^[j] n % 2 ≠ 0).card
    let B := 3 ^ b
    let C := 2 ^ b
    let E := 2 ^ ((Finset.range i).filter fun j => T^[j] n % 2 = 0).card
    B * (n + 1) ≤ E * (n + 1) + C ∧
    C * E * (n + 3) ≤ C * B * n + 2 * E * B ∧
    C * n ≤ 2 * B ^ 2 := by
  have h := inv n i
  simp only at h ⊢
  rw [hi] at h
  set b := ((Finset.range i).filter fun j => T^[j] n % 2 ≠ 0).card
  set e := ((Finset.range i).filter fun j => T^[j] n % 2 = 0).card
  obtain ⟨-, -, h3, -, h5, -⟩ := h
  have hP : 2^b ≤ 3^b := Nat.pow_le_pow_left (by norm_num) b
  have hP1 : 1 ≤ 2^b := Nat.one_le_two_pow
  have hR1 : 1 ≤ 2^e := Nat.one_le_two_pow
  refine ⟨h3, by nlinarith, ?_⟩
  rcases Nat.eq_zero_or_pos b with hb | hb
  · exfalso
    rw [hb] at h5
    simp at h5
    nlinarith
  have hQ : 3 ≤ 3^b := by
    calc 3 = 3^1 := by norm_num
      _ ≤ 3^b := Nat.pow_le_pow_right (by norm_num) hb
  have hQodd : 3^b % 2 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have ne : 2^e ≠ 3^b := by
    intro heq
    rcases Nat.eq_zero_or_pos e with he | he
    · rw [he] at heq; omega
    · have : 2^e % 2 = 0 := by
        rw [show e = (e - 1) + 1 by omega, pow_succ]; omega
      omega
  exact gapBound _ _ _ n hP1 hP hQ ne h3 (by nlinarith)

end OMA.Sol_a070993_H1

theorem OMA.solution : OMA.R_oeis_a070993_R1.H1 := by
  intro n i hi
  exact OMA.Sol_a070993_H1.final n i hi
