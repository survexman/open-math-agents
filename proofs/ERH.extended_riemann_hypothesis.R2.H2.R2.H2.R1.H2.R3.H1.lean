import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1_H2_R3
import Mathlib

-- Step ERH.extended_riemann_hypothesis.R2.H2.R2.H2.R1.H2.R3.H1: hypothesis H1 of reduction ERH.extended_riemann_hypothesis.R2.H2.R2.H2.R1.H2.R3
-- Credit: @survexman
-- H1 := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q = 1 ∨ χ.IsPrimitive) →     ∀ R : ℕ, 3 ≤ R → ∀ z : ℂ, ‖z‖ < 1 / 2 →       HasSum (fun j : ℕ =>         ((∑' n : ℕ, (ArithmeticFunction.moebius (n+1) : ℂ) * χ ((n+1 : ℕ) : ZMod q) *           (Real.log (n+1 : ℝ) : ℂ) ^ j / (n+1 : ℂ) ^ R) / (j.factorial : ℂ)) * z ^ j)         (χ.LFunction (R - z))⁻¹

open ArithmeticFunction in
theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1_H2_R3.H1 := by
  unfold OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1_H2_R3.H1
  intro q _ χ _ R hR z hz
  set a : ℕ → ℂ := fun n => (ArithmeticFunction.moebius (n+1) : ℂ) * χ ((n+1 : ℕ) : ZMod q)
  have ha : ∀ n, ‖a n‖ ≤ 1 := by
    intro n
    simp only [a, norm_mul]
    have h1 : ‖(ArithmeticFunction.moebius (n+1) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast abs_moebius_le_one
    have h2 := χ.norm_le_one ((n+1 : ℕ) : ZMod q)
    nlinarith [norm_nonneg (χ ((n+1 : ℕ) : ZMod q)), norm_nonneg (ArithmeticFunction.moebius (n+1) : ℂ)]
  set ℓ : ℕ → ℝ := fun n => Real.log (n+1 : ℝ)
  have hℓ : ∀ n, 0 ≤ ℓ n := fun n => Real.log_nonneg (by simp)
  -- the double family, indexed (n, j)
  set G : ℕ × ℕ → ℂ := fun p => a p.1 * (ℓ p.1 : ℂ) ^ p.2 / (p.1+1 : ℂ) ^ R / (p.2.factorial : ℂ) * z ^ p.2
  set N : ℕ × ℕ → ℝ := fun p => (ℓ p.1 * ‖z‖) ^ p.2 / (p.2.factorial : ℝ) / ((p.1 : ℝ)+1) ^ R
  have hN0 : ∀ p, 0 ≤ N p := fun p => by
    simp only [N]; have := hℓ p.1; positivity
  have hGN : ∀ p, ‖G p‖ ≤ N p := by
    intro p
    simp only [G, N, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hℓ p.1)]
    have : ‖((p.1 : ℂ) + 1)‖ = (p.1 : ℝ) + 1 := by
      rw [show ((p.1 : ℂ) + 1) = ((p.1 + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]; push_cast; ring
    rw [this, mul_pow]
    calc _ ≤ 1 * ℓ p.1 ^ p.2 / ((p.1:ℝ)+1) ^ R / (p.2.factorial : ℝ) * ‖z‖ ^ p.2 := by
          gcongr
          · exact pow_nonneg (hℓ _) _
          · exact ha _
      _ = _ := by ring
  have hz1 : ‖z‖ ≤ 1 := by linarith
  have hR3 : (3:ℕ) ≤ R := hR
  have hNs : Summable N := by
    rw [summable_prod_of_nonneg (fun p => hN0 p)]
    refine ⟨fun n => ?_, ?_⟩
    · simp only [N]
      exact (Real.summable_pow_div_factorial _).div_const _
    · have hval : ∀ n, ∑' j, N (n, j) = Real.exp (ℓ n * ‖z‖) / ((n:ℝ)+1) ^ R := by
        intro n
        simp only [N]
        rw [tsum_div_const, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      simp_rw [hval]
      have hs2 : Summable (fun n : ℕ => 1 / ((n:ℝ)+1) ^ 2) := by
        have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
        simpa using this
      refine Summable.of_nonneg_of_le (fun n => by have := hℓ n; positivity) (fun n => ?_) hs2
      have hn1 : (1:ℝ) ≤ (n:ℝ)+1 := by have := n.cast_nonneg (α := ℝ); linarith
      have he : Real.exp (ℓ n * ‖z‖) ≤ (n:ℝ)+1 := by
        calc Real.exp (ℓ n * ‖z‖) ≤ Real.exp (ℓ n) := by
              apply Real.exp_le_exp.mpr; nlinarith [hℓ n, norm_nonneg z]
          _ = (n:ℝ)+1 := by simp only [ℓ]; rw [Real.exp_log (by positivity)]
      have hpow : ((n:ℝ)+1) ^ 3 ≤ ((n:ℝ)+1) ^ R := pow_le_pow_right₀ hn1 hR3
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc Real.exp (ℓ n * ‖z‖) * ((n:ℝ)+1) ^ 2 ≤ ((n:ℝ)+1) * ((n:ℝ)+1) ^ 2 := by
            gcongr
        _ = 1 * ((n:ℝ)+1) ^ 3 := by ring
        _ ≤ 1 * ((n:ℝ)+1) ^ R := by gcongr
  have hGs : Summable G := Summable.of_norm_bounded hNs hGN
  set T := ∑' p, G p with hTdef
  have hT : HasSum G T := hGs.hasSum
  -- fibres over n
  set s : ℂ := (R:ℂ) - z with hsdef
  have hsre : 1 < s.re := by
    have := Complex.re_le_norm z
    simp only [hsdef, Complex.sub_re, Complex.natCast_re]
    have : (3:ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have hfib : ∀ n, HasSum (fun j => G (n, j))
      (LSeries.term ((fun m : ℕ => χ (m : ZMod q)) * (fun m : ℕ => (ArithmeticFunction.moebius m : ℂ))) s (n+1)) := by
    intro n
    have he := NormedSpace.expSeries_div_hasSum_exp ((ℓ n : ℂ) * z)
    have h2 := he.mul_left (a n / ((n:ℂ)+1) ^ R)
    have hfun : (fun j => G (n, j)) = fun i => a n / ((n:ℂ)+1) ^ R * ((ℓ n * z) ^ i / (i.factorial : ℂ)) := by
      funext j
      simp only [G]
      rw [mul_pow]
      ring
    have hv : LSeries.term ((fun m : ℕ => χ (m : ZMod q)) * (fun m : ℕ => (ArithmeticFunction.moebius m : ℂ))) s (n+1)
        = a n / ((n:ℂ)+1) ^ R * NormedSpace.exp ((ℓ n : ℂ) * z) := by
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
      rw [← Complex.exp_eq_exp_ℂ]
      have hx : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      rw [hsdef, Complex.cpow_sub _ _ hx, Complex.cpow_natCast,
        Complex.cpow_def_of_ne_zero hx]
      have hlog : Complex.log ((n+1 : ℕ) : ℂ) = (ℓ n : ℂ) := by
        simp only [ℓ]
        rw [Complex.ofReal_log (by positivity)]
        push_cast; ring_nf
      rw [hlog]
      simp only [a, Pi.mul_apply]
      push_cast
      field_simp
    rw [hfun, hv]
    exact h2
  have hL : HasSum (LSeries.term ((fun m : ℕ => χ (m : ZMod q)) * (fun m : ℕ => (ArithmeticFunction.moebius m : ℂ))) s) T := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, LSeries.term_zero, sub_zero]
    exact hT.prod_fiberwise hfib
  have hLval : T = (χ.LFunction s)⁻¹ := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hsre]
    have h1 := DirichletCharacter.LSeries.mul_mu_eq_one χ hsre
    rw [← eq_inv_of_mul_eq_one_right h1]
    exact hL.tsum_eq.symm
  rw [← hLval]
  have hT' : HasSum (G ∘ (Equiv.prodComm ℕ ℕ)) T := (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hT
  have hGs' : Summable (G ∘ (Equiv.prodComm ℕ ℕ)) := hT'.summable
  convert hT'.prod_fiberwise (fun j => (hGs'.prod_factor j).hasSum) using 1
  funext j
  simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, G]
  rw [tsum_mul_right, tsum_div_const]

