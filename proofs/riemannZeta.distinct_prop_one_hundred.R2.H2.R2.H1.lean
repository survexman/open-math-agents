import OMAReductions.R_riemannZeta_distinct_prop_one_hundred_R2_H2_R2
import Mathlib

open ZetaZeros Metric

lemma nontrivialZeros_finite_aux (a b : ℝ) : (nontrivialZeros riemannZeta a b).Finite := by
  let R : ℝ := max |a| |b| + 2
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).finite_riemannZeta_zeros.subset
    fun z hz => ?_
  refine ⟨?_, hz.1⟩
  rw [mem_closedBall, dist_zero_right]
  have hre : |z.re| ≤ 1 := abs_le.mpr ⟨by linarith [hz.2.1], hz.2.2.1.le⟩
  have him : |z.im| ≤ max |a| |b| := abs_le.mpr
    ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hz.2.2.2.1],
     by linarith [le_abs_self b, le_max_right |a| |b|, hz.2.2.2.2]⟩
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ R := by linarith

theorem OMA.solution : OMA.R_riemannZeta_distinct_prop_one_hundred_R2_H2_R2.H1 := by
  intro T _
  unfold Ns Nd
  exact Set.ncard_le_ncard (Set.sep_subset _ _) (nontrivialZeros_finite_aux T (2 * T))
