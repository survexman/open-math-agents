import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R3_H2_R6
import Mathlib.NumberTheory.LSeries.Positivity
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Taylor inversion at a real center `A ≥ 3`.

`W(z) = (z-1) ζ_K(z)` is analytic on `Re z > 1` (ideal-counting abscissa bound, as in
the merged leaf ERH.extended_riemann_hypothesis.R1.H2.R3.H1), and `ζ_K(A) > 0` since its
Dirichlet coefficients are nonnegative with first coefficient one. Hence `W⁻¹` is analytic
at `A`, `W * W⁻¹ = 1` near `A`, and the Leibniz rule turns the Cauchy product of Taylor
coefficients into `(W * W⁻¹)^{(n)}(A)/n! = δ_{n0}`.
-/

-- Credit: @Survex
namespace OMA.TaylorInversionR6

open Complex Filter NumberField PowerSeries
open scoped NumberField Topology ComplexOrder

noncomputable abbrev coeffK (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

theorem coeff_mean (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (coeffK K k : ℝ)) / n) atTop
      (𝓝 (dedekindZeta_residue K)) := by
  refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum, coeffK]
  congr
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

theorem summable (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (coeffK K n : ℂ)) s := by
  have h := LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := fun n => (coeffK K n : ℝ))
    (r := 1) (Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using coeff_mean K))
    (fun n => Nat.cast_nonneg _) zero_le_one hs
  simpa only [ofReal_natCast] using h

theorem abscissa_le_one (K : Type*) [Field K] [NumberField K] :
    LSeries.abscissaOfAbsConv (fun n => (coeffK K n : ℂ)) ≤ (1 : ℝ) :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun x hx => summable K (s := x) hx)

theorem analytic (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    AnalyticAt ℂ (dedekindZeta K) s :=
  LSeries_analyticOnNhd _ s ((abscissa_le_one K).trans_lt (EReal.coe_lt_coe_iff.mpr hs))

theorem coeff_one (K : Type*) [Field K] [NumberField K] : coeffK K 1 = 1 := by
  simp [coeffK, Ideal.absNorm_eq_one_iff]

theorem zeta_pos (K : Type*) [Field K] [NumberField K] {x : ℝ} (hx : 1 < x) :
    0 < dedekindZeta K x := by
  apply LSeries.positive
  · intro n
    exact Nat.cast_nonneg _
  · change (0 : ℂ) < (coeffK K 1 : ℂ)
    rw [coeff_one]
    norm_num
  · exact (abscissa_le_one K).trans_lt (EReal.coe_lt_coe_iff.mpr hx)

/-- Taylor coefficients of `f` and `f⁻¹` at a point of analyticity with `f A ≠ 0`
multiply to one. -/
theorem taylor_inv {f : ℂ → ℂ} {A : ℂ} (hf : AnalyticAt ℂ f A) (h0 : f A ≠ 0) :
    PowerSeries.mk (fun i => iteratedDeriv i f A / i.factorial) *
      PowerSeries.mk (fun i => iteratedDeriv i (fun z => (f z)⁻¹) A / i.factorial) = 1 := by
  have hg : AnalyticAt ℂ (fun z => (f z)⁻¹) A := hf.inv h0
  have hloc : (f * fun z => (f z)⁻¹) =ᶠ[𝓝 A] fun _ => (1 : ℂ) := by
    filter_upwards [hf.continuousAt.eventually_ne h0] with z hz
    simp [hz]
  ext n
  rw [coeff_mul, PowerSeries.coeff_one]
  have hL := iteratedDeriv_mul (n := n) hf.contDiffAt hg.contDiffAt
  rw [hloc.iteratedDeriv_eq n, iteratedDeriv_const] at hL
  have key : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (fun p : ℕ × ℕ =>
      iteratedDeriv p.1 f A / p.1.factorial *
        (iteratedDeriv p.2 (fun z => (f z)⁻¹) A / p.2.factorial)) p
      =(∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * iteratedDeriv i f A *
          iteratedDeriv (n - i) (fun z => (f z)⁻¹) A) / n.factorial := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hc : (n.choose i : ℂ) = n.factorial / (i.factorial * (n - i).factorial) := by
      rw [Nat.choose_eq_factorial_div_factorial hin, Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hin)
        (by positivity)]
      push_cast; ring
    rw [hc]
    have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
    have h2 : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
    have h3 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp
  simp only [coeff_mk]
  rw [key, ← hL]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [hn.ne']

end OMA.TaylorInversionR6

open scoped ComplexOrder in
theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R3_H2_R6.H1 := by
  intro K _ _ m
  intro A W
  have hx : (1 : ℝ) < 2 + (2 : ℝ) ^ m := by
    have := pow_pos (by norm_num : (0 : ℝ) < 2) m; linarith
  have hre : A.re = 2 + (2 : ℝ) ^ m := Complex.ofReal_re _
  apply OMA.TaylorInversionR6.taylor_inv
  · exact (analyticAt_id.sub analyticAt_const).mul
      (OMA.TaylorInversionR6.analytic K (by rw [hre]; exact hx))
  · apply mul_ne_zero
    · intro h
      have := congrArg Complex.re (sub_eq_zero.mp h)
      rw [hre, Complex.one_re] at this
      linarith
    · exact (OMA.TaylorInversionR6.zeta_pos K hx).ne'
