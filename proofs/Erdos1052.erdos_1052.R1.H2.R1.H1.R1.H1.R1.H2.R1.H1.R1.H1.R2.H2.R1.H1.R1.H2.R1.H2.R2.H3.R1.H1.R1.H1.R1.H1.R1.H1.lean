import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @survexman
-- 13 and 41 are excluded because 7 ∣ r + 1 would force 7 ∈ T; 29 is excluded by the
-- abundancy bound ∏ (1 + 1/r) < 3^8 / 2^12.

namespace Erdos1052Prefix43

open Finset

theorem no_seven {p : ℕ} {T : Finset ℕ}
    (allowed : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (balance : (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r))
    {x : ℕ} (hx : x ∈ T) (h7 : 7 ∣ x + 1) : False := by
  have p7 : Nat.Prime 7 := by norm_num
  have h1 : 7 ∣ (2^p+1)*(∏ r ∈ T,(r+1)) :=
    Dvd.dvd.mul_left (h7.trans (Finset.dvd_prod_of_mem (fun r => r + 1) hx)) _
  rw [balance] at h1
  rcases (Nat.Prime.dvd_mul p7).1 h1 with h | h
  · rcases (Nat.Prime.dvd_mul p7).1 h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq p7 Nat.prime_two).1 (p7.dvd_of_dvd_pow h)
      omega
    · have h9 : 7 ∣ 9 := p7.dvd_of_dvd_pow h
      omega
  · obtain ⟨r, hr, hdr⟩ := (Prime.dvd_finsetProd_iff p7.prime _).1 h
    have hr' := allowed r hr
    have : 7 = r := (Nat.prime_dvd_prime_iff_eq p7 hr'.1).1 hdr
    subst this
    exact hr'.2.2 (by simp)

theorem no_29 {p : ℕ} {T : Finset ℕ}
    (allowed : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (balance : (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r))
    (hp : 12 ≤ p)
    (m5 : 5 ∈ T) (m11 : 11 ∈ T) (m19 : 19 ∈ T) (m23 : 23 ∈ T) (m29 : 29 ∈ T)
    (m31 : 31 ∈ T) (m37 : 37 ∈ T) (m43 : 43 ∈ T) : False := by
  set S : Finset ℕ := {5,11,19,23,29,31,37,43} with hSdef
  have hS : S ⊆ T := by
    intro x hx
    simp only [hSdef, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have e1 := Finset.prod_sdiff hS (f := fun r => r+1)
  have e2 := Finset.prod_sdiff hS (f := fun r => r)
  have hA : ∏ r ∈ S, (r+1) = 6*12*20*24*30*32*38*44 := by
    simp [hSdef]
  have hB : ∏ r ∈ S, r = 5*11*19*23*29*31*37*43 := by
    simp [hSdef]
  have hle : ∏ r ∈ T \ S, r ≤ ∏ r ∈ T \ S, (r+1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
  have hpos : 0 < ∏ r ∈ T \ S, r :=
    Finset.prod_pos (fun r hr => (allowed r (Finset.mem_sdiff.1 hr).1).1.pos)
  rw [← e1, ← e2, hA, hB] at balance
  set B' := ∏ r ∈ T \ S, r
  set A' := ∏ r ∈ T \ S, (r+1)
  set X := 2^(p-3*4)
  have hX : 0 < X := by positivity
  have h2p : 2^p = X * 4096 := by
    rw [show (4096:ℕ) = 2^12 by norm_num, ← pow_add]
    congr 1
    omega
  have key : X * B' * (4096 * (6*12*20*24*30*32*38*44)) ≤
      X * B' * (6561 * (5*11*19*23*29*31*37*43)) := by
    calc X * B' * (4096 * (6*12*20*24*30*32*38*44))
        = 2^p * (B' * (6*12*20*24*30*32*38*44)) := by rw [h2p]; ring
      _ ≤ (2^p+1) * (A' * (6*12*20*24*30*32*38*44)) := by
          apply Nat.mul_le_mul (Nat.le_succ _)
          exact Nat.mul_le_mul_right _ hle
      _ = X * 9^4 * (B' * (5*11*19*23*29*31*37*43)) := balance
      _ = X * B' * (6561 * (5*11*19*23*29*31*37*43)) := by ring
  have := Nat.le_of_mul_le_mul_left key (Nat.mul_pos hX hpos)
  norm_num at this

end Erdos1052Prefix43

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro p prime high residue far T allowed balance m5 m11 m19 m23 m31 m37 m43
  have hp : 12 ≤ p := by omega
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hle⟩
    obtain ⟨hpr, h3, hex⟩ := allowed x hx
    have n7 : ¬ 7 ∣ x + 1 := fun h => Erdos1052Prefix43.no_seven allowed balance hx h
    have n29 : x ≠ 29 := by
      rintro rfl
      exact Erdos1052Prefix43.no_29 allowed balance hp m5 m11 m19 m23 hx m31 m37 m43
    simp only [Finset.mem_insert, Finset.mem_singleton] at hex
    interval_cases x <;> first | omega | (norm_num at hpr)
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact ⟨by assumption, by norm_num⟩
