import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H2_R1_H2_R3
import Mathlib

/-!
# The q-expansion on the imaginary ray

Port of the private lemma `q_axis` of the merged step
`WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R2.H4.R1.H2.R1.H1`
(credit @MBimrose): shift Mathlib's `ModularForm.hasSum_qExpansion` by one,
using that the constant coefficient of a cusp form vanishes.
-/

open Filter MeasureTheory Set UpperHalfPlane
open scoped Topology

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H2_R1_H2_R3.H2 := by
  intro N _ f c hc t ht
  let Γ := (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
  have hper : (1:ℝ) ∈ Γ.strictPeriods := by
    change (1:ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples _
  let _ : Fact (IsCusp OnePoint.infty Γ) :=
    ⟨Γ.isCusp_of_mem_strictPeriods zero_lt_one hper⟩
  let τ := ofComplex (Complex.I * ((c*t : ℝ) : ℂ))
  have hs := ModularForm.hasSum_qExpansion f zero_lt_one hper τ
  have hz := CuspFormClass.qExpansion_coeff_zero f zero_lt_one hper
  have hshift := (hasSum_nat_add_iff' 1).mpr hs
  rw [Finset.sum_range_one,hz,zero_mul,sub_zero] at hshift
  refine hshift.congr_fun ?_
  intro n
  simp [τ,Function.Periodic.qParam, ofComplex_apply_eq_ite, mul_pos hc ht,
    ← Complex.exp_nat_mul,Complex.ofReal_exp]
  grind [Complex.I_sq]
