import OMAReductions.R_wp_sphere_packing_R3_H3_R1

-- Covering radius of the scaled E6 lattice: per planar pair, the three glue cosets of A2 form A2*;
-- every point lies in an A2* triangle with one vertex in each coset (sum of squared distances <= 8/3),
-- and averaging over the three glue classes gives one class within sqrt(8/3).

namespace SPH

private def C0 (A B : ℝ) : Prop := ∃ a b : ℤ, (A = 2*a ∧ B = 2*b) ∨ (A = 1+2*a ∧ B = 1+2*b)
private def C1 (A B : ℝ) : Prop := ∃ a b : ℤ, (A = 1+2*a ∧ B = 1/3+2*b) ∨ (A = 2*a ∧ B = 4/3+2*b)
private def C2 (A B : ℝ) : Prop := ∃ a b : ℤ, (A = 2*a ∧ B = 2/3+2*b) ∨ (A = 1+2*a ∧ B = 5/3+2*b)

private def D (u w A B : ℝ) : ℝ := (u-A)^2 + 3*(w-B)^2

private def Good (u w : ℝ) : Prop := ∃ A0 B0 A1 B1 A2 B2 : ℝ, C0 A0 B0 ∧ C1 A1 B1 ∧ C2 A2 B2 ∧
  D u w A0 B0 + D u w A1 B1 + D u w A2 B2 ≤ 8/3

private lemma strip (u w : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) (h2 : 0 ≤ w) (h3 : w ≤ 2) : Good u w := by
  unfold Good D
  by_cases t1 : w ≤ u/3
  · -- (0,0) c0, (1,1/3) c1, (1,-1/3) c2
    refine ⟨0, 0, 1, 1/3, 1, -1/3, ⟨0, 0, Or.inl (by norm_num)⟩, ⟨0, 0, Or.inl (by norm_num)⟩,
      ⟨0, -1, Or.inr (by norm_num)⟩, ?_⟩
    have e : 0 ≤ w + u/3 := by linarith
    nlinarith [mul_nonneg e (sub_nonneg.2 t1), mul_nonneg e (sub_nonneg.2 h1),
      mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 h1)]
  by_cases t2 : w ≤ 2/3 - u/3
  · refine ⟨0, 0, 1, 1/3, 0, 2/3, ⟨0, 0, Or.inl (by norm_num)⟩, ⟨0, 0, Or.inl (by norm_num)⟩,
      ⟨0, 0, Or.inl (by norm_num)⟩, ?_⟩
    push Not at t1
    nlinarith [mul_nonneg h0 (sub_nonneg.2 t1.le), mul_nonneg h0 (sub_nonneg.2 t2),
      mul_nonneg (sub_nonneg.2 t1.le) (sub_nonneg.2 t2)]
  by_cases t3 : w ≤ 2/3 + u/3
  · refine ⟨1, 1, 1, 1/3, 0, 2/3, ⟨0, 0, Or.inr (by norm_num)⟩, ⟨0, 0, Or.inl (by norm_num)⟩,
      ⟨0, 0, Or.inl (by norm_num)⟩, ?_⟩
    push Not at t2
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 t2.le), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 t3),
      mul_nonneg (sub_nonneg.2 t2.le) (sub_nonneg.2 t3)]
  by_cases t4 : w ≤ 4/3 - u/3
  · refine ⟨1, 1, 0, 4/3, 0, 2/3, ⟨0, 0, Or.inr (by norm_num)⟩, ⟨0, 0, Or.inr (by norm_num)⟩,
      ⟨0, 0, Or.inl (by norm_num)⟩, ?_⟩
    push Not at t3
    nlinarith [mul_nonneg h0 (sub_nonneg.2 t3.le), mul_nonneg h0 (sub_nonneg.2 t4),
      mul_nonneg (sub_nonneg.2 t3.le) (sub_nonneg.2 t4)]
  by_cases t5 : w ≤ 4/3 + u/3
  · refine ⟨1, 1, 0, 4/3, 1, 5/3, ⟨0, 0, Or.inr (by norm_num)⟩, ⟨0, 0, Or.inr (by norm_num)⟩,
      ⟨0, 0, Or.inr (by norm_num)⟩, ?_⟩
    push Not at t4
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 t4.le), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 t5),
      mul_nonneg (sub_nonneg.2 t4.le) (sub_nonneg.2 t5)]
  by_cases t6 : w ≤ 2 - u/3
  · refine ⟨0, 2, 0, 4/3, 1, 5/3, ⟨0, 1, Or.inl (by norm_num)⟩, ⟨0, 0, Or.inr (by norm_num)⟩,
      ⟨0, 0, Or.inr (by norm_num)⟩, ?_⟩
    push Not at t5
    nlinarith [mul_nonneg h0 (sub_nonneg.2 t5.le), mul_nonneg h0 (sub_nonneg.2 t6),
      mul_nonneg (sub_nonneg.2 t5.le) (sub_nonneg.2 t6)]
  · refine ⟨0, 2, 1, 7/3, 1, 5/3, ⟨0, 1, Or.inl (by norm_num)⟩, ⟨0, 1, Or.inl (by norm_num)⟩,
      ⟨0, 0, Or.inr (by norm_num)⟩, ?_⟩
    push Not at t6
    have e : w ≤ 2 + u/3 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 t6.le), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 e),
      mul_nonneg (sub_nonneg.2 t6.le) (sub_nonneg.2 e)]

private lemma refl (u w : ℝ) (h : Good (2 - u) w) : Good u w := by
  obtain ⟨A0, B0, A1, B1, A2, B2, ⟨a0, b0, h0⟩, ⟨a1, b1, h1⟩, ⟨a2, b2, h2⟩, hs⟩ := h
  refine ⟨2 - A0, B0, 2 - A1, B1, 2 - A2, B2, ?_, ?_, ?_, ?_⟩
  · rcases h0 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨1 - a0, b0, Or.inl ⟨by rw [e1]; push_cast; ring, e2⟩⟩
    · exact ⟨-a0, b0, Or.inr ⟨by rw [e1]; push_cast; ring, e2⟩⟩
  · rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨-a1, b1, Or.inl ⟨by rw [e1]; push_cast; ring, e2⟩⟩
    · exact ⟨1 - a1, b1, Or.inr ⟨by rw [e1]; push_cast; ring, e2⟩⟩
  · rcases h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨1 - a2, b2, Or.inl ⟨by rw [e1]; push_cast; ring, e2⟩⟩
    · exact ⟨-a2, b2, Or.inr ⟨by rw [e1]; push_cast; ring, e2⟩⟩
  · unfold D at hs ⊢
    nlinarith [hs]

private lemma pair (u w : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 2) (h2 : 0 ≤ w) (h3 : w ≤ 2) : Good u w := by
  by_cases hu : u ≤ 1
  · exact strip u w h0 hu h2 h3
  · exact refl u w (strip (2 - u) w (by linarith) (by linarith) h2 h3)

private noncomputable def W : Fin 24 → Fin 6 → ℝ :=
    ![![0,0,0,0,0,0], ![0,0,0,0,1,1], ![0,0,1,1,0,0],
      ![0,0,1,1,1,1], ![1,1,0,0,0,0], ![1,1,0,0,1,1],
      ![1,1,1,1,0,0], ![1,1,1,1,1,1], ![1,1/3,1,1/3,1,1/3],
      ![1,1/3,1,1/3,0,4/3], ![1,1/3,0,4/3,1,1/3], ![1,1/3,0,4/3,0,4/3],
      ![0,4/3,1,1/3,1,1/3], ![0,4/3,1,1/3,0,4/3], ![0,4/3,0,4/3,1,1/3],
      ![0,4/3,0,4/3,0,4/3], ![0,2/3,0,2/3,0,2/3], ![0,2/3,0,2/3,1,5/3],
      ![0,2/3,1,5/3,0,2/3], ![0,2/3,1,5/3,1,5/3], ![1,5/3,0,2/3,0,2/3],
      ![1,5/3,0,2/3,1,5/3], ![1,5/3,1,5/3,0,2/3], ![1,5/3,1,5/3,1,5/3]]

private noncomputable def Sc : Fin 6 → ℝ := ![1, Real.sqrt 3, 1, Real.sqrt 3, 1, Real.sqrt 3]

private lemma sq3 (y B : ℝ) : (y - Real.sqrt 3 * B)^2 = 3 * (y / Real.sqrt 3 - B)^2 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  have hy : y = Real.sqrt 3 * (y / Real.sqrt 3) := by field_simp
  conv_lhs => rw [hy]
  rw [show Real.sqrt 3 * (y / Real.sqrt 3) - Real.sqrt 3 * B = Real.sqrt 3 * (y / Real.sqrt 3 - B) by ring,
    mul_pow, h]

private lemma final (x : EuclideanSpace ℝ (Fin 6)) (a : Fin 24) (z : Fin 6 → ℤ)
    (hS : D (x 0) (x 1 / Real.sqrt 3) (W a 0 + 2 * z 0) (W a 1 + 2 * z 1) +
      D (x 2) (x 3 / Real.sqrt 3) (W a 2 + 2 * z 2) (W a 3 + 2 * z 3) +
      D (x 4) (x 5 / Real.sqrt 3) (W a 4 + 2 * z 4) (W a 5 + 2 * z 5) ≤ 8/3) :
    dist x (WithLp.toLp 2 (fun i => Sc i * (W a i + 2 * (z i : ℝ)))) ≤ Real.sqrt (8 / 3) := by
  rw [EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  simp only [Fin.sum_univ_six, Real.dist_eq, sq_abs]
  simp only [Sc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul]
  unfold D at hS
  rw [sq3, sq3, sq3]
  linarith

private abbrev Goal (x : EuclideanSpace ℝ (Fin 6)) : Prop := ∃ a : Fin 24, ∃ z : Fin 6 → ℤ,
  dist x (WithLp.toLp 2 (fun i => Sc i * (W a i + 2 * (z i : ℝ)))) ≤ Real.sqrt (8 / 3)

private noncomputable abbrev Tot (x : EuclideanSpace ℝ (Fin 6)) (A0 B0 A1 B1 A2 B2 : ℝ) : ℝ :=
  D (x 0) (x 1 / Real.sqrt 3) A0 B0 + D (x 2) (x 3 / Real.sqrt 3) A1 B1 +
    D (x 4) (x 5 / Real.sqrt 3) A2 B2

private lemma cls0 (x : EuclideanSpace ℝ (Fin 6)) (A0 B0 A1 B1 A2 B2 : ℝ)
    (h0 : C0 A0 B0) (h1 : C0 A1 B1) (h2 : C0 A2 B2) (hS : Tot x A0 B0 A1 B1 A2 B2 ≤ 8/3) :
    Goal x := by
  obtain ⟨a0, b0, h0⟩ := h0
  obtain ⟨a1, b1, h1⟩ := h1
  obtain ⟨a2, b2, h2⟩ := h2
  rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first
    | exact ⟨0, ![a0, b0, a1, b1, a2, b2], final _ _ _ (by simpa [W] using hS)⟩
    | exact ⟨1, ![a0, b0, a1, b1, a2, b2], final _ _ _ (by simpa [W] using hS)⟩
    | exact ⟨2, ![a0, b0, a1, b1, a2, b2], final _ _ _ (by simpa [W] using hS)⟩
    | exact ⟨3, ![a0, b0, a1, b1, a2, b2], final _ _ _ (by simpa [W] using hS)⟩
    | exact ⟨4, ![a0, b0, a1, b1, a2, b2], final _ _ _ (by simpa [W] using hS)⟩
    | exact ⟨5, ![a0, b0, a1, b1, a2, b2], final _ _ _ (by simpa [W] using hS)⟩
    | exact ⟨6, ![a0, b0, a1, b1, a2, b2], final _ _ _ (by simpa [W] using hS)⟩
    | exact ⟨7, ![a0, b0, a1, b1, a2, b2], final _ _ _ (by simpa [W] using hS)⟩

private lemma cls1 (x : EuclideanSpace ℝ (Fin 6)) (A0 B0 A1 B1 A2 B2 : ℝ)
    (h0 : C1 A0 B0) (h1 : C1 A1 B1) (h2 : C1 A2 B2) (hS : Tot x A0 B0 A1 B1 A2 B2 ≤ 8/3) :
    Goal x := by
  obtain ⟨a0, b0, h0⟩ := h0
  obtain ⟨a1, b1, h1⟩ := h1
  obtain ⟨a2, b2, h2⟩ := h2
  rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first
    | exact ⟨8, ![a0, b0, a1, b1, a2, b2], final _ _ _ (by simpa [W] using hS)⟩
    | exact ⟨9, ![a0, b0, a1, b1, a2, b2], final _ _ _ (by simpa [W] using hS)⟩
    | exact ⟨10, ![a0, b0, a1, b1, a2, b2], final _ _ _ (by simpa [W] using hS)⟩
    | exact ⟨11, ![a0, b0, a1, b1, a2, b2], final _ _ _ (by simpa [W] using hS)⟩
    | exact ⟨12, ![a0, b0, a1, b1, a2, b2], final _ _ _ (by simpa [W] using hS)⟩
    | exact ⟨13, ![a0, b0, a1, b1, a2, b2], final _ _ _ (by simpa [W] using hS)⟩
    | exact ⟨14, ![a0, b0, a1, b1, a2, b2], final _ _ _ (by simpa [W] using hS)⟩
    | exact ⟨15, ![a0, b0, a1, b1, a2, b2], final _ _ _ (by simpa [W] using hS)⟩

private lemma cls2 (x : EuclideanSpace ℝ (Fin 6)) (A0 B0 A1 B1 A2 B2 : ℝ)
    (h0 : C2 A0 B0) (h1 : C2 A1 B1) (h2 : C2 A2 B2) (hS : Tot x A0 B0 A1 B1 A2 B2 ≤ 8/3) :
    Goal x := by
  obtain ⟨a0, b0, h0⟩ := h0
  obtain ⟨a1, b1, h1⟩ := h1
  obtain ⟨a2, b2, h2⟩ := h2
  rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first
    | exact ⟨16, ![a0, b0, a1, b1, a2, b2], final _ _ _ (by simpa [W] using hS)⟩
    | exact ⟨17, ![a0, b0, a1, b1, a2, b2], final _ _ _ (by simpa [W] using hS)⟩
    | exact ⟨18, ![a0, b0, a1, b1, a2, b2], final _ _ _ (by simpa [W] using hS)⟩
    | exact ⟨19, ![a0, b0, a1, b1, a2, b2], final _ _ _ (by simpa [W] using hS)⟩
    | exact ⟨20, ![a0, b0, a1, b1, a2, b2], final _ _ _ (by simpa [W] using hS)⟩
    | exact ⟨21, ![a0, b0, a1, b1, a2, b2], final _ _ _ (by simpa [W] using hS)⟩
    | exact ⟨22, ![a0, b0, a1, b1, a2, b2], final _ _ _ (by simpa [W] using hS)⟩
    | exact ⟨23, ![a0, b0, a1, b1, a2, b2], final _ _ _ (by simpa [W] using hS)⟩

private lemma wb (y : ℝ) (h0 : 0 ≤ y) (h1 : y < 2 * Real.sqrt 3) :
    0 ≤ y / Real.sqrt 3 ∧ y / Real.sqrt 3 ≤ 2 := by
  have hp : 0 < Real.sqrt 3 := by positivity
  refine ⟨div_nonneg h0 hp.le, ?_⟩
  rw [div_le_iff₀ hp]
  linarith

private lemma goal (x : EuclideanSpace ℝ (Fin 6))
    (hx : ∀ i, 0 ≤ x i ∧ x i < 2 * Sc i) : Goal x := by
  have e0 := hx 0
  have e1 := hx 1
  have e2 := hx 2
  have e3 := hx 3
  have e4 := hx 4
  have e5 := hx 5
  simp only [Sc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2 e3 e4 e5
  obtain ⟨w1, w1'⟩ := wb _ e1.1 e1.2
  obtain ⟨w3, w3'⟩ := wb _ e3.1 e3.2
  obtain ⟨w5, w5'⟩ := wb _ e5.1 e5.2
  obtain ⟨P0, Q0, P1, Q1, P2, Q2, c00, c01, c02, s0⟩ := pair (x 0) _ e0.1 (by linarith) w1 w1'
  obtain ⟨R0, T0, R1, T1, R2, T2, c10, c11, c12, s1⟩ := pair (x 2) _ e2.1 (by linarith) w3 w3'
  obtain ⟨U0, V0, U1, V1, U2, V2, c20, c21, c22, s2⟩ := pair (x 4) _ e4.1 (by linarith) w5 w5'
  by_cases k0 : Tot x P0 Q0 R0 T0 U0 V0 ≤ 8/3
  · exact cls0 x _ _ _ _ _ _ c00 c10 c20 k0
  by_cases k1 : Tot x P1 Q1 R1 T1 U1 V1 ≤ 8/3
  · exact cls1 x _ _ _ _ _ _ c01 c11 c21 k1
  · refine cls2 x _ _ _ _ _ _ c02 c12 c22 ?_
    simp only [Tot] at k0 k1 ⊢
    linarith

end SPH

theorem OMA.solution : OMA.R_wp_sphere_packing_R3_H3_R1.H1 := by
  intro x hx
  exact SPH.goal x hx

