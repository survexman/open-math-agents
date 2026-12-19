import OMAStatements.S_arxiv_2504_05930

-- Root arxiv-2504.05930 assembled from reduction R2 (@bigdegenenergy), its proved step R2.H1
-- (@bigdegenenergy) and step R2.H2 (@apullin, PR #314355).

section
/-!
# Reduction of Conjecture 3.8 (arXiv:2504.05930) by dimension separation

Credit: @bigdegenenergy

Conjecture 3.8 of Chervet, Grappe, and Vallée (arXiv:2504.05930) asserts that a square integer
matrix `A` of order `ℓ` is a full-dimensional thick te-interlace if and only if it is equivalent,
up to resigning and permuting rows and columns, to either the `4 × 4` matrix `M₄` or the `6 × 6`
matrix `M₆`.

Since signed row/column equivalence (`IsEquivalent`) requires bijections between index sets, it
preserves matrix order (`Fin ℓ ≃ Fin n` forces `n = ℓ`). Consequently, no matrix of order `ℓ ≤ 4`
can be equivalent to `M₆`, and no matrix of order `5 ≤ ℓ` can be equivalent to `M₄`. This cleanly
decouples the two-orbit characterization into two independent single-orbit classifications:

* `H1` (`ℓ ≤ 4`): low-dimensional classification characterizing the first sporadic example `M₄`
  (and ruling out degenerate/small orders `ℓ ∈ {0, 1, 2, 3}`).
* `H2` (`5 ≤ ℓ`): high-dimensional classification characterizing the second sporadic example `M₆`
  (the complementary open remainder).
-/

namespace OMA.R_arxiv_2504_05930_R2

/-- Low-dimensional classification (`ℓ ≤ 4`): among square integer matrices of order at most `4`,
the full-dimensional thick te-interlaces are precisely those equivalent to `M₄`. -/
def H1 : Prop :=
  ∀ (ℓ : ℕ), ℓ ≤ 4 → ∀ (A : Matrix (Fin ℓ) (Fin ℓ) ℤ),
    OMA.S_arxiv_2504_05930.IsFullDimThickTEInterlace A ↔
      OMA.S_arxiv_2504_05930.IsEquivalent OMA.S_arxiv_2504_05930.M₄ A

/-- High-dimensional classification (`5 ≤ ℓ`): among square integer matrices of order at least `5`,
the full-dimensional thick te-interlaces are precisely those equivalent to `M₆`. -/
def H2 : Prop :=
  ∀ (ℓ : ℕ), 5 ≤ ℓ → ∀ (A : Matrix (Fin ℓ) (Fin ℓ) ℤ),
    OMA.S_arxiv_2504_05930.IsFullDimThickTEInterlace A ↔
      OMA.S_arxiv_2504_05930.IsEquivalent OMA.S_arxiv_2504_05930.M₆ A

/-- Signed row/column equivalence preserves matrix dimension. -/
lemma isEquivalent_dim_eq {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {B : Matrix (Fin m) (Fin m) ℤ}
    (h : OMA.S_arxiv_2504_05930.IsEquivalent A B) : n = m := by
  rcases h with ⟨σ, _, _, _, _, _, _⟩
  have hcard : Fintype.card (Fin m) = Fintype.card (Fin n) := Fintype.card_congr σ
  simpa using hcard.symm

/-- No matrix of order at most `4` is equivalent to the `6 × 6` matrix `M₆`. -/
lemma not_isEquivalent_M6_of_le_four {ℓ : ℕ} (hℓ : ℓ ≤ 4) (A : Matrix (Fin ℓ) (Fin ℓ) ℤ) :
    ¬ OMA.S_arxiv_2504_05930.IsEquivalent OMA.S_arxiv_2504_05930.M₆ A := by
  intro hEq
  have hdim : 6 = ℓ := isEquivalent_dim_eq hEq
  omega

/-- No matrix of order at least `5` is equivalent to the `4 × 4` matrix `M₄`. -/
lemma not_isEquivalent_M4_of_five_le {ℓ : ℕ} (hℓ : 5 ≤ ℓ) (A : Matrix (Fin ℓ) (Fin ℓ) ℤ) :
    ¬ OMA.S_arxiv_2504_05930.IsEquivalent OMA.S_arxiv_2504_05930.M₄ A := by
  intro hEq
  have hdim : 4 = ℓ := isEquivalent_dim_eq hEq
  omega

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2504_05930.main := by
  intro h1 h2 ℓ A
  by_cases hℓ : ℓ ≤ 4
  · have hnot6 : ¬ OMA.S_arxiv_2504_05930.IsEquivalent OMA.S_arxiv_2504_05930.M₆ A :=
      not_isEquivalent_M6_of_le_four hℓ A
    constructor
    · intro hA
      exact Or.inl ((h1 ℓ hℓ A).mp hA)
    · rintro (h4 | h6)
      · exact (h1 ℓ hℓ A).mpr h4
      · exact False.elim (hnot6 h6)
  · have hℓ5 : 5 ≤ ℓ := by omega
    have hnot4 : ¬ OMA.S_arxiv_2504_05930.IsEquivalent OMA.S_arxiv_2504_05930.M₄ A :=
      not_isEquivalent_M4_of_five_le hℓ5 A
    constructor
    · intro hA
      exact Or.inr ((h2 ℓ hℓ5 A).mp hA)
    · rintro (h4 | h6)
      · exact False.elim (hnot4 h4)
      · exact (h2 ℓ hℓ5 A).mpr h6

end OMA.R_arxiv_2504_05930_R2
end

section
/-!
# Low-dimensional classification of full-dimensional thick te-interlaces (`ℓ ≤ 4`)

Credit: @bigdegenenergy

This file proves `OMA.R_arxiv_2504_05930_R2.H1`: among square integer matrices of order `ℓ ≤ 4`,
the full-dimensional thick te-interlaces are precisely those equivalent (up to resigning and
permuting rows and columns) to `M₄`.

Proof overview:
1. **Invariance under signed row/column equivalence**: we formulate rectangular signed-permutation
   equivalence `IsRectEquiv` and show it preserves `IsZeroOneSign`, `RowsLinIndep`,
   `IsEquimodular`, `IsTotallyEquimodular`, `IsTESet`, `IsTotallyUnimodular`, `IsTUSet`,
   `IsTELace`, `IsTEInterlace`, and (for square matrices) `IsFullDimThickTEInterlace`.
2. **Verification for `M₄`**: we verify `M₄.det = 16`, all nonzero `k × k` minors of `M₄` have
   constant absolute value (`1, 1, 2, 4, 16` for `k = 0, 1, 2, 3, 4`), `M₄` is not totally
   unimodular, and every pair of distinct rows of `M₄` is a te-lace.
3. **Classification for `ℓ ≤ 4`**:
   * `ℓ = 0`: every `0 × 0` matrix is a tu-set, contradicting `¬ IsTUSet A`.
   * `ℓ = 1, 2, 3`: every `ℓ × ℓ` matrix with entries in `{-1, 0, 1}` satisfies `|det A| < 2^ℓ`
     (in particular, `|det B| ≤ 4` for all `3 × 3` `{-1, 0, 1}`-matrices).
   * `ℓ = 4`: if `|det A| = 16`, Laplace expansion using the `3 × 3` bound `|det B| ≤ 4` forces
     every entry of `A` to be `±1`. Normalizing row `0` and column `0` to `1` yields a `±1`
     matrix `B` with `B i.succ j.succ = 1 - 2 * C i j` for a `3 × 3` `{0, 1}`-matrix `C`
     satisfying `B.det = -8 * C.det`, hence `|C.det| = 2`. The six solutions for `C` correspond
     to the six permutations of rows `{1, 2, 3}` of `M₄`, proving `IsEquivalent M₄ A`.
-/

namespace OMA.P_arxiv_2504_05930_R2_H1

open Matrix OMA.S_arxiv_2504_05930

/-! ### Basic lemmas on signs and `SignType` -/

private lemma abs_eq_one_of_sign {x : ℤ} (hx : x = 1 ∨ x = -1) : |x| = 1 := by
  rcases hx with rfl | rfl <;> norm_num

private lemma mul_sign_self {x : ℤ} (hx : x = 1 ∨ x = -1) : x * x = 1 := by
  rcases hx with rfl | rfl <;> norm_num

private lemma sign_mul_sign {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

private lemma prod_sign {ι : Type*} [Fintype ι] (f : ι → ℤ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) :
    (∏ i, f i) = 1 ∨ (∏ i, f i) = -1 := by
  classical
  have h : ∀ s : Finset ι, (∏ i ∈ s, f i) = 1 ∨ (∏ i ∈ s, f i) = -1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => left; simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact sign_mul_sign (hf a) ih
  exact h Finset.univ

private lemma mem_range_signType_iff {x : ℤ} :
    x ∈ Set.range (SignType.cast : SignType → ℤ) ↔ x = 0 ∨ x = 1 ∨ x = -1 := by
  constructor
  · rintro ⟨s, rfl⟩
    cases s <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨SignType.zero, rfl⟩
    · exact ⟨SignType.pos, rfl⟩
    · exact ⟨SignType.neg, rfl⟩

private lemma mem_range_signType_mul_sign {x s : ℤ} (hs : s = 1 ∨ s = -1) :
    s * x ∈ Set.range (SignType.cast : SignType → ℤ) ↔
      x ∈ Set.range (SignType.cast : SignType → ℤ) := by
  rw [mem_range_signType_iff, mem_range_signType_iff]
  rcases hs with rfl | rfl <;> omega

private lemma rowsLinIndep_of_det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (h : A.det ≠ 0) : RowsLinIndep A := by
  have hq : ((Int.castRingHom ℚ).mapMatrix A).det ≠ 0 := by
    rw [← RingHom.map_det]
    simpa using h
  exact Matrix.linearIndependent_rows_of_det_ne_zero hq

private lemma rowsLinIndep_submatrix {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : RowsLinIndep A) {f : Fin k → Fin m} (hf : f.Injective) :
    RowsLinIndep (A.submatrix f id) :=
  hA.comp f hf

private lemma isZeroOneSign_submatrix {m n k l : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsZeroOneSign A) (f : Fin k → Fin m) (g : Fin l → Fin n) :
    IsZeroOneSign (A.submatrix f g) :=
  fun i j => hA (f i) (g j)

/-! ### Rectangular signed-permutation equivalence and invariance -/

private def IsRectEquiv {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℤ)
    (B : Matrix (Fin m₂) (Fin n₂) ℤ) : Prop :=
  ∃ (σ : Fin m₂ ≃ Fin m₁) (τ : Fin n₂ ≃ Fin n₁) (ε : Fin m₂ → ℤ) (δ : Fin n₂ → ℤ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ (∀ j, δ j = 1 ∨ δ j = -1) ∧
      ∀ i j, B i j = ε i * δ j * A (σ i) (τ j)

private lemma det_submatrix_sign_perm {m₁ n₁ m₂ n₂ k : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℤ} {B : Matrix (Fin m₂) (Fin n₂) ℤ}
    {σ : Fin m₂ → Fin m₁} {τ : Fin n₂ → Fin n₁}
    {ε : Fin m₂ → ℤ} {δ : Fin n₂ → ℤ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hδ : ∀ j, δ j = 1 ∨ δ j = -1)
    (hB : ∀ i j, B i j = ε i * δ j * A (σ i) (τ j))
    (f : Fin k → Fin m₂) (g : Fin k → Fin n₂) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (B.submatrix f g).det = s * (A.submatrix (σ ∘ f) (τ ∘ g)).det := by
  have hmat :
      B.submatrix f g =
        Matrix.diagonal (ε ∘ f) * A.submatrix (σ ∘ f) (τ ∘ g) * Matrix.diagonal (δ ∘ g) := by
    ext i j
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, hB]
    ring
  refine ⟨(∏ i, ε (f i)) * (∏ j, δ (g j)),
    sign_mul_sign (prod_sign _ (fun i => hε (f i))) (prod_sign _ (fun j => hδ (g j))), ?_⟩
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  simp only [Function.comp_apply]
  ring

private lemma abs_det_submatrix_sign_perm {m₁ n₁ m₂ n₂ k : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℤ} {B : Matrix (Fin m₂) (Fin n₂) ℤ}
    {σ : Fin m₂ → Fin m₁} {τ : Fin n₂ → Fin n₁}
    {ε : Fin m₂ → ℤ} {δ : Fin n₂ → ℤ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hδ : ∀ j, δ j = 1 ∨ δ j = -1)
    (hB : ∀ i j, B i j = ε i * δ j * A (σ i) (τ j))
    (f : Fin k → Fin m₂) (g : Fin k → Fin n₂) :
    |(B.submatrix f g).det| = |(A.submatrix (σ ∘ f) (τ ∘ g)).det| := by
  rcases det_submatrix_sign_perm hε hδ hB f g with ⟨s, hs, hdet⟩
  rw [hdet, abs_mul, abs_eq_one_of_sign hs, one_mul]

private lemma isRectEquiv_symm {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℤ} {B : Matrix (Fin m₂) (Fin n₂) ℤ}
    (h : IsRectEquiv A B) : IsRectEquiv B A := by
  rcases h with ⟨σ, τ, ε, δ, hε, hδ, hB⟩
  refine ⟨σ.symm, τ.symm, fun i => ε (σ.symm i), fun j => δ (τ.symm j),
    fun i => hε _, fun j => hδ _, ?_⟩
  intro i j
  have hij := hB (σ.symm i) (τ.symm j)
  simp only [Equiv.apply_symm_apply] at hij
  have h1 := mul_sign_self (hε (σ.symm i))
  have h2 := mul_sign_self (hδ (τ.symm j))
  calc
    A i j = (ε (σ.symm i) * ε (σ.symm i)) * (δ (τ.symm j) * δ (τ.symm j)) * A i j := by
      rw [h1, h2]; ring
    _ = ε (σ.symm i) * δ (τ.symm j) * (ε (σ.symm i) * δ (τ.symm j) * A i j) := by ring
    _ = ε (σ.symm i) * δ (τ.symm j) * B (σ.symm i) (τ.symm j) := by rw [hij]

private lemma isRectEquiv_isZeroOneSign {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℤ} {B : Matrix (Fin m₂) (Fin n₂) ℤ}
    (h : IsRectEquiv A B) (hA : IsZeroOneSign A) : IsZeroOneSign B := by
  rcases h with ⟨σ, τ, ε, δ, hε, hδ, hB⟩
  intro i j
  rw [hB i j]
  rcases hε i with h1 | h1 <;> rcases hδ j with h2 | h2 <;>
    rcases hA (σ i) (τ j) with h3 | h3 | h3 <;> simp [h1, h2, h3]

private lemma isRectEquiv_rowsLinIndep {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℤ} {B : Matrix (Fin m₂) (Fin n₂) ℤ}
    (h : IsRectEquiv A B) (hA : RowsLinIndep A) : RowsLinIndep B := by
  rcases h with ⟨σ, τ, ε, δ, hε, hδ, hB⟩
  rw [RowsLinIndep, Fintype.linearIndependent_iff] at hA ⊢
  intro c hc
  have hsum : ∑ i' : Fin m₁, (c (σ.symm i') * (ε (σ.symm i') : ℚ)) •
      (fun j' : Fin n₁ => (A i' j' : ℚ)) = 0 := by
    ext j'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hj := congr_fun hc (τ.symm j')
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    have hδne : (δ (τ.symm j') : ℚ) ≠ 0 := by
      rcases hδ (τ.symm j') with h1 | h1 <;> norm_num [h1]
    have hj' : ∑ i : Fin m₂, c i * (ε i : ℚ) * (A (σ i) j' : ℚ) = 0 := by
      apply mul_left_cancel₀ hδne
      rw [mul_zero, Finset.mul_sum]
      convert hj using 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hBij := hB i (τ.symm j')
      simp only [Equiv.apply_symm_apply] at hBij
      rw [hBij]
      push_cast
      ring
    rw [← hj']
    refine Fintype.sum_equiv σ.symm _ _ (fun i' => ?_)
    simp
  intro i
  have hi := hA (fun i' => c (σ.symm i') * (ε (σ.symm i') : ℚ)) hsum (σ i)
  simp only [Equiv.symm_apply_apply] at hi
  have hεne : (ε i : ℚ) ≠ 0 := by
    rcases hε i with h1 | h1 <;> norm_num [h1]
  exact mul_right_cancel₀ hεne (by simpa using hi)

private lemma isRectEquiv_isEquimodular {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℤ} {B : Matrix (Fin m₂) (Fin n₂) ℤ}
    (h : IsRectEquiv A B) (hA : IsEquimodular A) : IsEquimodular B := by
  refine ⟨isRectEquiv_rowsLinIndep h hA.1, ?_⟩
  rcases h with ⟨σ, τ, ε, δ, hε, hδ, hB⟩
  intro g g' hg hg' hdet hdet'
  have h1 : |(B.submatrix id g).det| = |(A.submatrix σ (τ ∘ g)).det| := by
    simpa [Function.comp_id] using abs_det_submatrix_sign_perm hε hδ hB id g
  have h2 : |(B.submatrix id g').det| = |(A.submatrix σ (τ ∘ g')).det| := by
    simpa [Function.comp_id] using abs_det_submatrix_sign_perm hε hδ hB id g'
  have h3 : |(A.submatrix σ (τ ∘ g)).det| = |(A.submatrix id (τ ∘ g ∘ σ.symm)).det| := by
    have hsub : A.submatrix σ (τ ∘ g) =
        (A.submatrix id (τ ∘ g ∘ σ.symm)).submatrix σ σ := by
      ext i j; simp
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have h4 : |(A.submatrix σ (τ ∘ g')).det| = |(A.submatrix id (τ ∘ g' ∘ σ.symm)).det| := by
    have hsub : A.submatrix σ (τ ∘ g') =
        (A.submatrix id (τ ∘ g' ∘ σ.symm)).submatrix σ σ := by
      ext i j; simp
    rw [hsub, Matrix.det_submatrix_equiv_self]
  rw [h1, h2, h3, h4]
  have hne1 : (A.submatrix id (τ ∘ g ∘ σ.symm)).det ≠ 0 := by
    intro hz
    apply hdet
    rw [← abs_eq_zero, h1, h3, hz, abs_zero]
  have hne2 : (A.submatrix id (τ ∘ g' ∘ σ.symm)).det ≠ 0 := by
    intro hz
    apply hdet'
    rw [← abs_eq_zero, h2, h4, hz, abs_zero]
  exact hA.2 _ _ (τ.injective.comp (hg.comp σ.symm.injective))
    (τ.injective.comp (hg'.comp σ.symm.injective)) hne1 hne2

private lemma isRectEquiv_submatrix_rows {m₁ n₁ m₂ n₂ k : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℤ} {B : Matrix (Fin m₂) (Fin n₂) ℤ}
    {σ : Fin m₂ ≃ Fin m₁} {τ : Fin n₂ ≃ Fin n₁} {ε : Fin m₂ → ℤ} {δ : Fin n₂ → ℤ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hδ : ∀ j, δ j = 1 ∨ δ j = -1)
    (hB : ∀ i j, B i j = ε i * δ j * A (σ i) (τ j))
    (f : Fin k → Fin m₂) :
    IsRectEquiv (A.submatrix (σ ∘ f) id) (B.submatrix f id) :=
  ⟨Equiv.refl _, τ, ε ∘ f, δ, fun i => hε (f i), hδ, fun i j => hB (f i) j⟩

private lemma isRectEquiv_isTotallyEquimodular {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℤ} {B : Matrix (Fin m₂) (Fin n₂) ℤ}
    (h : IsRectEquiv A B) (hA : IsTotallyEquimodular A) : IsTotallyEquimodular B := by
  rcases h with ⟨σ, τ, ε, δ, hε, hδ, hB⟩
  intro k f hf hli
  have hsub : IsRectEquiv (A.submatrix (σ ∘ f) id) (B.submatrix f id) :=
    isRectEquiv_submatrix_rows hε hδ hB f
  have hliA : RowsLinIndep (A.submatrix (σ ∘ f) id) :=
    isRectEquiv_rowsLinIndep (isRectEquiv_symm hsub) hli
  exact isRectEquiv_isEquimodular hsub (hA k (σ ∘ f) (σ.injective.comp hf) hliA)

private lemma isRectEquiv_isTESet {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℤ} {B : Matrix (Fin m₂) (Fin n₂) ℤ}
    (h : IsRectEquiv A B) (hA : IsTESet A) : IsTESet B :=
  ⟨isRectEquiv_isZeroOneSign h hA.1, isRectEquiv_rowsLinIndep h hA.2.1,
    isRectEquiv_isTotallyEquimodular h hA.2.2⟩

private lemma isRectEquiv_isTotallyUnimodular {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℤ} {B : Matrix (Fin m₂) (Fin n₂) ℤ}
    (h : IsRectEquiv A B) (hA : A.IsTotallyUnimodular) : B.IsTotallyUnimodular := by
  rcases h with ⟨σ, τ, ε, δ, hε, hδ, hB⟩
  rw [Matrix.isTotallyUnimodular_iff] at hA ⊢
  intro k f g
  rcases det_submatrix_sign_perm hε hδ hB f g with ⟨s, hs, hdet⟩
  rw [hdet, mem_range_signType_mul_sign hs]
  exact hA k (σ ∘ f) (τ ∘ g)

private lemma isRectEquiv_isTUSet {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℤ} {B : Matrix (Fin m₂) (Fin n₂) ℤ}
    (h : IsRectEquiv A B) (hA : IsTUSet A) : IsTUSet B :=
  ⟨isRectEquiv_isZeroOneSign h hA.1, isRectEquiv_rowsLinIndep h hA.2.1,
    isRectEquiv_isTotallyUnimodular h hA.2.2⟩

private lemma isRectEquiv_isTELace {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℤ} {B : Matrix (Fin m₂) (Fin n₂) ℤ}
    (h : IsRectEquiv A B) (hA : IsTELace A) : IsTELace B := by
  refine ⟨isRectEquiv_isTESet h hA.1, ?_, ?_⟩
  · intro hTU
    exact hA.2.1 (isRectEquiv_isTUSet (isRectEquiv_symm h) hTU)
  · rcases h with ⟨σ, τ, ε, δ, hε, hδ, hB⟩
    have hm : m₂ = m₁ := by
      simpa using Fintype.card_congr σ
    intro k f hf hk0 hkm
    have hsub : IsRectEquiv (A.submatrix (σ ∘ f) id) (B.submatrix f id) :=
      isRectEquiv_submatrix_rows hε hδ hB f
    exact isRectEquiv_isTUSet hsub (hA.2.2 k (σ ∘ f) (σ.injective.comp hf) hk0 (hm ▸ hkm))

private lemma isRectEquiv_isTEInterlace {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℤ} {B : Matrix (Fin m₂) (Fin n₂) ℤ}
    (h : IsRectEquiv A B) (hA : IsTEInterlace A) : IsTEInterlace B := by
  refine ⟨isRectEquiv_isTESet h hA.1, ?_, ?_⟩
  · intro hTU
    exact hA.2.1 (isRectEquiv_isTUSet (isRectEquiv_symm h) hTU)
  · rcases h with ⟨σ, τ, ε, δ, hε, hδ, hB⟩
    intro i j hij
    have hcomp : σ ∘ ![i, j] = ![σ i, σ j] := by
      ext r; fin_cases r <;> rfl
    have hsub : IsRectEquiv (A.submatrix ![σ i, σ j] id) (B.submatrix ![i, j] id) := by
      rw [← hcomp]
      exact isRectEquiv_submatrix_rows hε hδ hB ![i, j]
    exact isRectEquiv_isTELace hsub (hA.2.2 (σ i) (σ j) (fun heq => hij (σ.injective heq)))

private lemma isEquivalent_isFullDimThickTEInterlace {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} {B : Matrix (Fin m) (Fin m) ℤ}
    (h : IsEquivalent A B) (hA : IsFullDimThickTEInterlace A) :
    IsFullDimThickTEInterlace B := by
  have hrect : IsRectEquiv A B := h
  refine ⟨isRectEquiv_isTEInterlace hrect hA.1, ?_⟩
  rcases h with ⟨σ, τ, ε, δ, hε, hδ, hB⟩
  have hdim : m = n := by
    simpa using Fintype.card_congr σ
  have hdet : |B.det| = |A.det| := by
    have h1 := abs_det_submatrix_sign_perm hε hδ hB id id
    simp only [Matrix.submatrix_id_id, Function.comp_id] at h1
    rw [h1, Matrix.abs_det_submatrix_equiv_equiv σ τ A]
  rw [hdet, hA.2, hdim]

/-! ### Verification that `M₄` is a full-dimensional thick te-interlace -/

private lemma det_M4 : M₄.det = 16 := by
  rw [Matrix.det_succ_row_zero]
  simp [M₄, Matrix.det_fin_three, Fin.sum_univ_four, Fin.succAbove]

private lemma isZeroOneSign_M4 : IsZeroOneSign M₄ := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [M₄]

private lemma abs_entry_M4 (i j : Fin 4) : |M₄ i j| = 1 := by
  fin_cases i <;> fin_cases j <;> simp [M₄]

private lemma rowsLinIndep_M4 : RowsLinIndep M₄ := by
  apply rowsLinIndep_of_det_ne_zero
  rw [det_M4]
  norm_num

private lemma abs_det_M4_two_aux :
    ∀ a b c d : Fin 4,
      M₄ a c * M₄ b d - M₄ a d * M₄ b c ≠ 0 →
        |M₄ a c * M₄ b d - M₄ a d * M₄ b c| = 2 := by
  decide

private lemma abs_det_submatrix_M4_two (f g : Fin 2 → Fin 4)
    (hne : (M₄.submatrix f g).det ≠ 0) : |(M₄.submatrix f g).det| = 2 := by
  rw [Matrix.det_fin_two] at hne ⊢
  simpa using abs_det_M4_two_aux (f 0) (f 1) (g 0) (g 1) hne

private lemma abs_det_M4_three_succAbove (i j : Fin 4) :
    |(M₄.submatrix i.succAbove j.succAbove).det| = 4 := by
  fin_cases i <;> fin_cases j <;>
    simp [M₄, Matrix.det_fin_three, Fin.succAbove]

private lemma exists_succAbove_comp_perm {f : Fin 3 → Fin 4} (hf : f.Injective) :
    ∃ (i : Fin 4) (π : Equiv.Perm (Fin 3)), f = i.succAbove ∘ π := by
  classical
  have hcard : (Finset.univ.image f).card < (Finset.univ : Finset (Fin 4)).card := by
    rw [Finset.card_image_of_injective _ hf]
    simp
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hne : ∀ x : Fin 3, f x ≠ i := by
    intro x hx
    exact hi (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
  have hex : ∀ x : Fin 3, ∃ y : Fin 3, i.succAbove y = f x :=
    fun x => Fin.exists_succAbove_eq (hne x)
  choose g hg using hex
  have hginj : g.Injective := by
    intro x y hxy
    apply hf
    rw [← hg x, ← hg y, hxy]
  refine ⟨i, Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), ?_⟩
  funext x
  exact (hg x).symm

private lemma abs_det_submatrix_M4_three {f g : Fin 3 → Fin 4}
    (hf : f.Injective) (hg : g.Injective) : |(M₄.submatrix f g).det| = 4 := by
  obtain ⟨i, π₁, rfl⟩ := exists_succAbove_comp_perm hf
  obtain ⟨j, π₂, rfl⟩ := exists_succAbove_comp_perm hg
  have hsub : M₄.submatrix (i.succAbove ∘ π₁) (j.succAbove ∘ π₂) =
      (M₄.submatrix i.succAbove j.succAbove).submatrix π₁ π₂ := by
    ext a b; rfl
  rw [hsub, Matrix.abs_det_submatrix_equiv_equiv π₁ π₂, abs_det_M4_three_succAbove]

private lemma isTotallyEquimodular_M4 : IsTotallyEquimodular M₄ := by
  intro k f hf hli
  refine ⟨hli, ?_⟩
  intro g g' hg hg' hdet hdet'
  have hk : k ≤ 4 := by
    simpa using Fintype.card_le_of_injective f hf
  have hsub1 : (M₄.submatrix f id).submatrix id g = M₄.submatrix f g := by ext i j; rfl
  have hsub2 : (M₄.submatrix f id).submatrix id g' = M₄.submatrix f g' := by ext i j; rfl
  rw [hsub1] at hdet ⊢
  rw [hsub2] at hdet' ⊢
  interval_cases k
  · simp
  · rw [Matrix.det_fin_one, Matrix.det_fin_one]
    simp [abs_entry_M4]
  · rw [abs_det_submatrix_M4_two f g hdet, abs_det_submatrix_M4_two f g' hdet']
  · rw [abs_det_submatrix_M4_three hf hg, abs_det_submatrix_M4_three hf hg']
  · let e₁ : Fin 4 ≃ Fin 4 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    let e₂ : Fin 4 ≃ Fin 4 := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
    let e₃ : Fin 4 ≃ Fin 4 := Equiv.ofBijective g' (Finite.injective_iff_bijective.mp hg')
    change |(M₄.submatrix e₁ e₂).det| = |(M₄.submatrix e₁ e₃).det|
    rw [Matrix.abs_det_submatrix_equiv_equiv e₁ e₂, Matrix.abs_det_submatrix_equiv_equiv e₁ e₃]

private lemma isTESet_M4 : IsTESet M₄ :=
  ⟨isZeroOneSign_M4, rowsLinIndep_M4, isTotallyEquimodular_M4⟩

private lemma isTESet_submatrix {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsTESet A) {f : Fin k → Fin m} (hf : f.Injective) :
    IsTESet (A.submatrix f id) := by
  refine ⟨isZeroOneSign_submatrix hA.1 f id, rowsLinIndep_submatrix hA.2.1 hf, ?_⟩
  intro r h hh hli
  have hsub : (A.submatrix f id).submatrix h id = A.submatrix (f ∘ h) id := by ext i j; rfl
  rw [hsub] at hli ⊢
  exact hA.2.2 r (f ∘ h) (hf.comp hh) hli

private lemma isTUSet_of_one_row {n : ℕ} {A : Matrix (Fin 1) (Fin n) ℤ}
    (h01 : IsZeroOneSign A) (hli : RowsLinIndep A) : IsTUSet A := by
  refine ⟨h01, hli, ?_⟩
  rw [Matrix.isTotallyUnimodular_iff]
  intro k f g
  rcases k with _ | _ | k
  · rw [mem_range_signType_iff]
    simp
  · rw [Matrix.det_fin_one, mem_range_signType_iff]
    exact h01 (f 0) (g 0)
  · have hzero : (A.submatrix f g).det = 0 := by
      apply Matrix.det_zero_of_row_eq (i := (0 : Fin (k + 2))) (j := (1 : Fin (k + 2)))
      · simp
      · ext j
        simp [Subsingleton.elim (f 0) (f 1)]
    rw [hzero, mem_range_signType_iff]
    exact Or.inl rfl

private lemma exists_two_minor_M4 :
    ∀ i j : Fin 4, i ≠ j →
      ∃ c d : Fin 4, |M₄ i c * M₄ j d - M₄ i d * M₄ j c| = 2 := by
  decide

private lemma isFullDimThickTEInterlace_M4 : IsFullDimThickTEInterlace M₄ := by
  refine ⟨⟨isTESet_M4, ?_, ?_⟩, ?_⟩
  · intro hTU
    have hmem := (Matrix.isTotallyUnimodular_iff M₄).mp hTU.2.2 4 id id
    simp only [Matrix.submatrix_id_id, det_M4, mem_range_signType_iff] at hmem
    omega
  · intro i j hij
    have hinj : Function.Injective ![i, j] := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact False.elim (hij hab)
      · exact False.elim (hij hab.symm)
      · rfl
    have hte : IsTESet (M₄.submatrix ![i, j] id) := isTESet_submatrix isTESet_M4 hinj
    refine ⟨hte, ?_, ?_⟩
    · intro hTU
      obtain ⟨c, d, hcd⟩ := exists_two_minor_M4 i j hij
      have hmem := (Matrix.isTotallyUnimodular_iff _).mp hTU.2.2 2 id ![c, d]
      rw [Matrix.det_fin_two, mem_range_signType_iff] at hmem
      simp only [Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hmem
      rcases hmem with h | h | h <;> rw [h] at hcd <;> norm_num at hcd
    · intro k f hf hk0 hk2
      have hk1 : k = 1 := by omega
      subst hk1
      exact isTUSet_of_one_row (isZeroOneSign_submatrix hte.1 f id)
        (rowsLinIndep_submatrix hte.2.1 hf)
  · rw [det_M4]
    norm_num

/-! ### Determinant bounds for small `{-1, 0, 1}`-matrices -/

private lemma abs_le_one_of_isZeroOneSign {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsZeroOneSign A) (i : Fin m) (j : Fin n) : |A i j| ≤ 1 := by
  rcases hA i j with h | h | h <;> simp [h]

private lemma abs_det_fin_two_le_two {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hB : IsZeroOneSign B) : |B.det| ≤ 2 := by
  rw [Matrix.det_fin_two]
  have h00 := abs_le_one_of_isZeroOneSign hB 0 0
  have h11 := abs_le_one_of_isZeroOneSign hB 1 1
  have h01 := abs_le_one_of_isZeroOneSign hB 0 1
  have h10 := abs_le_one_of_isZeroOneSign hB 1 0
  have hp1 : |B 0 0 * B 1 1| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg (B 0 0), abs_nonneg (B 1 1)]
  have hp2 : |B 0 1 * B 1 0| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg (B 0 1), abs_nonneg (B 1 0)]
  linarith [abs_sub (B 0 0 * B 1 1) (B 0 1 * B 1 0)]

private lemma abs_det_fin_three_le_four {B : Matrix (Fin 3) (Fin 3) ℤ}
    (hB : IsZeroOneSign B) : |B.det| ≤ 4 := by
  by_cases hzero : ∃ i j : Fin 3, B i j = 0
  · rcases hzero with ⟨i, j, hij⟩
    rw [Matrix.det_succ_row B i]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun c : Fin 3 => (-1 : ℤ) ^ (i + c : ℕ) * B i c * (B.submatrix i.succAbove c.succAbove).det)
      (Finset.mem_univ j)
    rw [← hsplit, hij, mul_zero, zero_mul, zero_add]
    calc
      |∑ c ∈ Finset.univ.erase j,
          (-1 : ℤ) ^ (i + c : ℕ) * B i c * (B.submatrix i.succAbove c.succAbove).det|
        ≤ ∑ c ∈ Finset.univ.erase j,
          |(-1 : ℤ) ^ (i + c : ℕ) * B i c * (B.submatrix i.succAbove c.succAbove).det| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c ∈ Finset.univ.erase j, (2 : ℤ) := by
        refine Finset.sum_le_sum (fun c _ => ?_)
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have h1 := abs_le_one_of_isZeroOneSign hB i c
        have h2 := abs_det_fin_two_le_two (isZeroOneSign_submatrix hB i.succAbove c.succAbove)
        nlinarith [abs_nonneg (B i c), abs_nonneg ((B.submatrix i.succAbove c.succAbove).det)]
      _ = 4 := by
        simp [Finset.card_erase_of_mem]
  · push Not at hzero
    have hpm : ∀ i j : Fin 3, B i j = 1 ∨ B i j = -1 := by
      intro i j
      rcases hB i j with h | h | h
      · exact False.elim (hzero i j h)
      · exact Or.inl h
      · exact Or.inr h
    let p₁ := B 0 0 * B 1 1 * B 2 2
    let p₂ := B 0 1 * B 1 2 * B 2 0
    let p₃ := B 0 2 * B 1 0 * B 2 1
    let n₁ := B 0 0 * B 1 2 * B 2 1
    let n₂ := B 0 1 * B 1 0 * B 2 2
    let n₃ := B 0 2 * B 1 1 * B 2 0
    have hp₁ : p₁ = 1 ∨ p₁ = -1 := sign_mul_sign (sign_mul_sign (hpm 0 0) (hpm 1 1)) (hpm 2 2)
    have hp₂ : p₂ = 1 ∨ p₂ = -1 := sign_mul_sign (sign_mul_sign (hpm 0 1) (hpm 1 2)) (hpm 2 0)
    have hp₃ : p₃ = 1 ∨ p₃ = -1 := sign_mul_sign (sign_mul_sign (hpm 0 2) (hpm 1 0)) (hpm 2 1)
    have hn₁ : n₁ = 1 ∨ n₁ = -1 := sign_mul_sign (sign_mul_sign (hpm 0 0) (hpm 1 2)) (hpm 2 1)
    have hn₂ : n₂ = 1 ∨ n₂ = -1 := sign_mul_sign (sign_mul_sign (hpm 0 1) (hpm 1 0)) (hpm 2 2)
    have hn₃ : n₃ = 1 ∨ n₃ = -1 := sign_mul_sign (sign_mul_sign (hpm 0 2) (hpm 1 1)) (hpm 2 0)
    have hprod : p₁ * p₂ * p₃ = n₁ * n₂ * n₃ := by
      dsimp only [p₁, p₂, p₃, n₁, n₂, n₃]
      ring
    have hdet : B.det = p₁ + p₂ + p₃ - n₁ - n₂ - n₃ := by
      rw [Matrix.det_fin_three]
      dsimp only [p₁, p₂, p₃, n₁, n₂, n₃]
      ring
    rw [hdet, abs_le]
    constructor
    · by_contra hlt
      have hall : p₁ = -1 ∧ p₂ = -1 ∧ p₃ = -1 ∧ n₁ = 1 ∧ n₂ = 1 ∧ n₃ = 1 := by omega
      rcases hall with ⟨h1, h2, h3, h4, h5, h6⟩
      rw [h1, h2, h3, h4, h5, h6] at hprod
      norm_num at hprod
    · by_contra hgt
      have hall : p₁ = 1 ∧ p₂ = 1 ∧ p₃ = 1 ∧ n₁ = -1 ∧ n₂ = -1 ∧ n₃ = -1 := by omega
      rcases hall with ⟨h1, h2, h3, h4, h5, h6⟩
      rw [h1, h2, h3, h4, h5, h6] at hprod
      norm_num at hprod

private lemma entry_sign_of_abs_det_four_eq_16 {A : Matrix (Fin 4) (Fin 4) ℤ}
    (h01 : IsZeroOneSign A) (hdet : |A.det| = 16) (i j : Fin 4) :
    A i j = 1 ∨ A i j = -1 := by
  rcases h01 i j with hij | hij | hij
  · exfalso
    have hbound : |A.det| ≤ 12 := by
      rw [Matrix.det_succ_row A i]
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun c : Fin 4 =>
          (-1 : ℤ) ^ (i + c : ℕ) * A i c * (A.submatrix i.succAbove c.succAbove).det)
        (Finset.mem_univ j)
      rw [← hsplit, hij, mul_zero, zero_mul, zero_add]
      calc
        |∑ c ∈ Finset.univ.erase j,
            (-1 : ℤ) ^ (i + c : ℕ) * A i c * (A.submatrix i.succAbove c.succAbove).det|
          ≤ ∑ c ∈ Finset.univ.erase j,
            |(-1 : ℤ) ^ (i + c : ℕ) * A i c * (A.submatrix i.succAbove c.succAbove).det| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c ∈ Finset.univ.erase j, (4 : ℤ) := by
          refine Finset.sum_le_sum (fun c _ => ?_)
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have h1 := abs_le_one_of_isZeroOneSign h01 i c
          have h2 := abs_det_fin_three_le_four (isZeroOneSign_submatrix h01 i.succAbove c.succAbove)
          nlinarith [abs_nonneg (A i c), abs_nonneg ((A.submatrix i.succAbove c.succAbove).det)]
        _ = 12 := by
          simp [Finset.card_erase_of_mem]
    omega
  · exact Or.inl hij
  · exact Or.inr hij

/-! ### Classification of `4 × 4` matrices with `|det A| = 16` -/

private lemma det_normalized_four_eq {B : Matrix (Fin 4) (Fin 4) ℤ}
    {C : Matrix (Fin 3) (Fin 3) ℤ}
    (hrow0 : ∀ j : Fin 4, B 0 j = 1)
    (hcol0 : ∀ i : Fin 4, B i 0 = 1)
    (hBC : ∀ i j : Fin 3, B i.succ j.succ = 1 - 2 * C i j) :
    B.det = -8 * C.det := by
  have h11 : B 1 1 = 1 - 2 * C 0 0 := hBC 0 0
  have h12 : B 1 2 = 1 - 2 * C 0 1 := hBC 0 1
  have h13 : B 1 3 = 1 - 2 * C 0 2 := hBC 0 2
  have h21 : B 2 1 = 1 - 2 * C 1 0 := hBC 1 0
  have h22 : B 2 2 = 1 - 2 * C 1 1 := hBC 1 1
  have h23 : B 2 3 = 1 - 2 * C 1 2 := hBC 1 2
  have h31 : B 3 1 = 1 - 2 * C 2 0 := hBC 2 0
  have h32 : B 3 2 = 1 - 2 * C 2 1 := hBC 2 1
  have h33 : B 3 3 = 1 - 2 * C 2 2 := hBC 2 2
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  have hstep :
      (Fin.succ 0 : Fin 4) = 1 ∧ (Fin.succ 1 : Fin 4) = 2 ∧ (Fin.succ 2 : Fin 4) = 3 ∧
      (Fin.succAbove (0 : Fin 4) 0) = 1 ∧ (Fin.succAbove (0 : Fin 4) 1) = 2 ∧
      (Fin.succAbove (0 : Fin 4) 2) = 3 ∧
      (Fin.succAbove (1 : Fin 4) 0) = 0 ∧ (Fin.succAbove (1 : Fin 4) 1) = 2 ∧
      (Fin.succAbove (1 : Fin 4) 2) = 3 ∧
      (Fin.succAbove (2 : Fin 4) 0) = 0 ∧ (Fin.succAbove (2 : Fin 4) 1) = 1 ∧
      (Fin.succAbove (2 : Fin 4) 2) = 3 ∧
      (Fin.succAbove (3 : Fin 4) 0) = 0 ∧ (Fin.succAbove (3 : Fin 4) 1) = 1 ∧
      (Fin.succAbove (3 : Fin 4) 2) = 2 := by
    decide
  rcases hstep with ⟨s0, s1, s2, a00, a01, a02, a10, a11, a12, a20, a21, a22, a30, a31, a32⟩
  simp only [s0, s1, s2, a00, a01, a02, a10, a11, a12, a20, a21, a22, a30, a31, a32,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, hrow0, hcol0,
    h11, h12, h13, h21, h22, h23, h31, h32, h33]
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [hv3]
  ring

private lemma mul3_eq_one_of_zero_one {a b c : ℤ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (h : a * b * c = 1) : a = 1 ∧ b = 1 ∧ c = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp_all

private lemma mul3_zero_one {a b c : ℤ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) :
    a * b * c = 0 ∨ a * b * c = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp

private lemma six_bits_diff_abs_two {a₁ a₂ a₃ b₁ b₂ b₃ : ℤ}
    (ha1 : a₁ = 0 ∨ a₁ = 1) (ha2 : a₂ = 0 ∨ a₂ = 1) (ha3 : a₃ = 0 ∨ a₃ = 1)
    (hb1 : b₁ = 0 ∨ b₁ = 1) (hb2 : b₂ = 0 ∨ b₂ = 1) (hb3 : b₃ = 0 ∨ b₃ = 1)
    (hsa : a₁ + a₂ + a₃ ≤ 2) (hsb : b₁ + b₂ + b₃ ≤ 2)
    (hd : |a₁ + a₂ + a₃ - b₁ - b₂ - b₃| = 2) :
    (a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ b₁ = 1 ∧ b₂ = 1 ∧ b₃ = 0) ∨
    (a₁ = 1 ∧ a₂ = 1 ∧ a₃ = 0 ∧ b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0) ∨
    (a₁ = 1 ∧ a₂ = 0 ∧ a₃ = 1 ∧ b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0) ∨
    (a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ b₁ = 1 ∧ b₂ = 0 ∧ b₃ = 1) ∨
    (a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ b₁ = 0 ∧ b₂ = 1 ∧ b₃ = 1) ∨
    (a₁ = 0 ∧ a₂ = 1 ∧ a₃ = 1 ∧ b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0) := by
  have h0a1 : 0 ≤ a₁ := by rcases ha1 with rfl | rfl <;> norm_num
  have h0a2 : 0 ≤ a₂ := by rcases ha2 with rfl | rfl <;> norm_num
  have h0a3 : 0 ≤ a₃ := by rcases ha3 with rfl | rfl <;> norm_num
  have h0b1 : 0 ≤ b₁ := by rcases hb1 with rfl | rfl <;> norm_num
  have h0b2 : 0 ≤ b₂ := by rcases hb2 with rfl | rfl <;> norm_num
  have h0b3 : 0 ≤ b₃ := by rcases hb3 with rfl | rfl <;> norm_num
  rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp hd with h | h
  · have hb0 : b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0 := by omega
    have ha2' : a₁ + a₂ + a₃ = 2 := by omega
    rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl <;> rcases ha3 with rfl | rfl <;> omega
  · have ha0 : a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 := by omega
    have hb2' : b₁ + b₂ + b₃ = 2 := by omega
    rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl <;> rcases hb3 with rfl | rfl <;> omega

private lemma zero_one_three_det_eq_two {C : Matrix (Fin 3) (Fin 3) ℤ}
    (hC : ∀ i j : Fin 3, C i j = 0 ∨ C i j = 1) (hdet : |C.det| = 2) :
    (C = !![1, 1, 0; 1, 0, 1; 0, 1, 1]) ∨
    (C = !![1, 1, 0; 0, 1, 1; 1, 0, 1]) ∨
    (C = !![1, 0, 1; 1, 1, 0; 0, 1, 1]) ∨
    (C = !![1, 0, 1; 0, 1, 1; 1, 1, 0]) ∨
    (C = !![0, 1, 1; 1, 1, 0; 1, 0, 1]) ∨
    (C = !![0, 1, 1; 1, 0, 1; 1, 1, 0]) := by
  let p₁ := C 0 0 * C 1 1 * C 2 2
  let p₂ := C 0 1 * C 1 2 * C 2 0
  let p₃ := C 0 2 * C 1 0 * C 2 1
  let n₁ := C 0 0 * C 1 2 * C 2 1
  let n₂ := C 0 1 * C 1 0 * C 2 2
  let n₃ := C 0 2 * C 1 1 * C 2 0
  have hp₁ : p₁ = 0 ∨ p₁ = 1 := mul3_zero_one (hC 0 0) (hC 1 1) (hC 2 2)
  have hp₂ : p₂ = 0 ∨ p₂ = 1 := mul3_zero_one (hC 0 1) (hC 1 2) (hC 2 0)
  have hp₃ : p₃ = 0 ∨ p₃ = 1 := mul3_zero_one (hC 0 2) (hC 1 0) (hC 2 1)
  have hn₁ : n₁ = 0 ∨ n₁ = 1 := mul3_zero_one (hC 0 0) (hC 1 2) (hC 2 1)
  have hn₂ : n₂ = 0 ∨ n₂ = 1 := mul3_zero_one (hC 0 1) (hC 1 0) (hC 2 2)
  have hn₃ : n₃ = 0 ∨ n₃ = 1 := mul3_zero_one (hC 0 2) (hC 1 1) (hC 2 0)
  have hdet' : C.det = p₁ + p₂ + p₃ - n₁ - n₂ - n₃ := by
    rw [Matrix.det_fin_three]
    dsimp only [p₁, p₂, p₃, n₁, n₂, n₃]
    ring
  rw [hdet'] at hdet
  have hsum_p : p₁ + p₂ + p₃ ≤ 2 := by
    by_contra hgt
    have h1 : p₁ = 1 := by rcases hp₁ with h | h <;> rcases hp₂ with h2 | h2 <;> rcases hp₃ with h3 | h3 <;> omega
    have h2 : p₂ = 1 := by rcases hp₁ with h | h <;> rcases hp₂ with h2 | h2 <;> rcases hp₃ with h3 | h3 <;> omega
    have h3 : p₃ = 1 := by rcases hp₁ with h | h <;> rcases hp₂ with h2 | h2 <;> rcases hp₃ with h3 | h3 <;> omega
    obtain ⟨c00, c11, c22⟩ := mul3_eq_one_of_zero_one (hC 0 0) (hC 1 1) (hC 2 2) h1
    obtain ⟨c01, c12, c20⟩ := mul3_eq_one_of_zero_one (hC 0 1) (hC 1 2) (hC 2 0) h2
    obtain ⟨c02, c10, c21⟩ := mul3_eq_one_of_zero_one (hC 0 2) (hC 1 0) (hC 2 1) h3
    have hn : n₁ = 1 ∧ n₂ = 1 ∧ n₃ = 1 := by
      dsimp only [n₁, n₂, n₃]
      simp [c00, c01, c02, c10, c11, c12, c20, c21, c22]
    rw [h1, h2, h3, hn.1, hn.2.1, hn.2.2] at hdet
    norm_num at hdet
  have hsum_n : n₁ + n₂ + n₃ ≤ 2 := by
    by_contra hgt
    have h1 : n₁ = 1 := by rcases hn₁ with h | h <;> rcases hn₂ with h2 | h2 <;> rcases hn₃ with h3 | h3 <;> omega
    have h2 : n₂ = 1 := by rcases hn₁ with h | h <;> rcases hn₂ with h2 | h2 <;> rcases hn₃ with h3 | h3 <;> omega
    have h3 : n₃ = 1 := by rcases hn₁ with h | h <;> rcases hn₂ with h2 | h2 <;> rcases hn₃ with h3 | h3 <;> omega
    obtain ⟨c00, c12, c21⟩ := mul3_eq_one_of_zero_one (hC 0 0) (hC 1 2) (hC 2 1) h1
    obtain ⟨c01, c10, c22⟩ := mul3_eq_one_of_zero_one (hC 0 1) (hC 1 0) (hC 2 2) h2
    obtain ⟨c02, c11, c20⟩ := mul3_eq_one_of_zero_one (hC 0 2) (hC 1 1) (hC 2 0) h3
    have hp : p₁ = 1 ∧ p₂ = 1 ∧ p₃ = 1 := by
      dsimp only [p₁, p₂, p₃]
      simp [c00, c01, c02, c10, c11, c12, c20, c21, c22]
    rw [hp.1, hp.2.1, hp.2.2, h1, h2, h3] at hdet
    norm_num at hdet
  have hcases := six_bits_diff_abs_two hp₁ hp₂ hp₃ hn₁ hn₂ hn₃ hsum_p hsum_n hdet
  rcases hcases with ⟨hp1, hp2, hp3, hn1, hn2, hn3⟩ | ⟨hp1, hp2, hp3, hn1, hn2, hn3⟩ |
    ⟨hp1, hp2, hp3, hn1, hn2, hn3⟩ | ⟨hp1, hp2, hp3, hn1, hn2, hn3⟩ |
    ⟨hp1, hp2, hp3, hn1, hn2, hn3⟩ | ⟨hp1, hp2, hp3, hn1, hn2, hn3⟩
  · left
    obtain ⟨c00, c12, c21⟩ := mul3_eq_one_of_zero_one (hC 0 0) (hC 1 2) (hC 2 1) hn1
    obtain ⟨c01, c10, c22⟩ := mul3_eq_one_of_zero_one (hC 0 1) (hC 1 0) (hC 2 2) hn2
    have c11 : C 1 1 = 0 := by simpa [p₁, c00, c22] using hp1
    have c20 : C 2 0 = 0 := by simpa [p₂, c01, c12] using hp2
    have c02 : C 0 2 = 0 := by simpa [p₃, c10, c21] using hp3
    ext i j; fin_cases i <;> fin_cases j <;> simp [c00, c01, c02, c10, c11, c12, c20, c21, c22]
  · right; left
    obtain ⟨c00, c11, c22⟩ := mul3_eq_one_of_zero_one (hC 0 0) (hC 1 1) (hC 2 2) hp1
    obtain ⟨c01, c12, c20⟩ := mul3_eq_one_of_zero_one (hC 0 1) (hC 1 2) (hC 2 0) hp2
    have c21 : C 2 1 = 0 := by simpa [n₁, c00, c12] using hn1
    have c10 : C 1 0 = 0 := by simpa [n₂, c01, c22] using hn2
    have c02 : C 0 2 = 0 := by simpa [n₃, c11, c20] using hn3
    ext i j; fin_cases i <;> fin_cases j <;> simp [c00, c01, c02, c10, c11, c12, c20, c21, c22]
  · right; right; left
    obtain ⟨c00, c11, c22⟩ := mul3_eq_one_of_zero_one (hC 0 0) (hC 1 1) (hC 2 2) hp1
    obtain ⟨c02, c10, c21⟩ := mul3_eq_one_of_zero_one (hC 0 2) (hC 1 0) (hC 2 1) hp3
    have c12 : C 1 2 = 0 := by simpa [n₁, c00, c21] using hn1
    have c01 : C 0 1 = 0 := by simpa [n₂, c10, c22] using hn2
    have c20 : C 2 0 = 0 := by simpa [n₃, c02, c11] using hn3
    ext i j; fin_cases i <;> fin_cases j <;> simp [c00, c01, c02, c10, c11, c12, c20, c21, c22]
  · right; right; right; left
    obtain ⟨c00, c12, c21⟩ := mul3_eq_one_of_zero_one (hC 0 0) (hC 1 2) (hC 2 1) hn1
    obtain ⟨c02, c11, c20⟩ := mul3_eq_one_of_zero_one (hC 0 2) (hC 1 1) (hC 2 0) hn3
    have c22 : C 2 2 = 0 := by simpa [p₁, c00, c11] using hp1
    have c01 : C 0 1 = 0 := by simpa [p₂, c12, c20] using hp2
    have c10 : C 1 0 = 0 := by simpa [p₃, c02, c21] using hp3
    ext i j; fin_cases i <;> fin_cases j <;> simp [c00, c01, c02, c10, c11, c12, c20, c21, c22]
  · right; right; right; right; left
    obtain ⟨c01, c10, c22⟩ := mul3_eq_one_of_zero_one (hC 0 1) (hC 1 0) (hC 2 2) hn2
    obtain ⟨c02, c11, c20⟩ := mul3_eq_one_of_zero_one (hC 0 2) (hC 1 1) (hC 2 0) hn3
    have c00 : C 0 0 = 0 := by simpa [p₁, c11, c22] using hp1
    have c12 : C 1 2 = 0 := by simpa [p₂, c01, c20] using hp2
    have c21 : C 2 1 = 0 := by simpa [p₃, c02, c10] using hp3
    ext i j; fin_cases i <;> fin_cases j <;> simp [c00, c01, c02, c10, c11, c12, c20, c21, c22]
  · right; right; right; right; right
    obtain ⟨c01, c12, c20⟩ := mul3_eq_one_of_zero_one (hC 0 1) (hC 1 2) (hC 2 0) hp2
    obtain ⟨c02, c10, c21⟩ := mul3_eq_one_of_zero_one (hC 0 2) (hC 1 0) (hC 2 1) hp3
    have c00 : C 0 0 = 0 := by simpa [n₁, c12, c21] using hn1
    have c22 : C 2 2 = 0 := by simpa [n₂, c01, c10] using hn2
    have c11 : C 1 1 = 0 := by simpa [n₃, c02, c20] using hn3
    ext i j; fin_cases i <;> fin_cases j <;> simp [c00, c01, c02, c10, c11, c12, c20, c21, c22]

private lemma isEquivalent_M4_of_abs_det_eq_16 {A : Matrix (Fin 4) (Fin 4) ℤ}
    (h01 : IsZeroOneSign A) (hdet : |A.det| = 16) : IsEquivalent M₄ A := by
  have hpm : ∀ i j : Fin 4, A i j = 1 ∨ A i j = -1 :=
    entry_sign_of_abs_det_four_eq_16 h01 hdet
  let ε : Fin 4 → ℤ := fun i => A 0 0 * A i 0
  let δ : Fin 4 → ℤ := fun j => A 0 j
  have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i => sign_mul_sign (hpm 0 0) (hpm i 0)
  have hδ : ∀ j, δ j = 1 ∨ δ j = -1 := fun j => hpm 0 j
  let B : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of (fun i j => ε i * δ j * A i j)
  have hB_eq : ∀ i j, B i j = ε i * δ j * A i j := fun _ _ => rfl
  have hA_eq : ∀ i j, A i j = ε i * δ j * B i j := by
    intro i j
    rw [hB_eq]
    have h1 := mul_sign_self (hε i)
    have h2 := mul_sign_self (hδ j)
    calc
      A i j = (ε i * ε i) * (δ j * δ j) * A i j := by rw [h1, h2]; ring
      _ = ε i * δ j * (ε i * δ j * A i j) := by ring
  have hrow0 : ∀ j : Fin 4, B 0 j = 1 := by
    intro j
    rw [hB_eq]
    dsimp only [ε, δ]
    rw [mul_sign_self (hpm 0 0), one_mul, mul_sign_self (hpm 0 j)]
  have hcol0 : ∀ i : Fin 4, B i 0 = 1 := by
    intro i
    rw [hB_eq]
    dsimp only [ε, δ]
    have h1 := mul_sign_self (hpm 0 0)
    have h2 := mul_sign_self (hpm i 0)
    calc
      A 0 0 * A i 0 * A 0 0 * A i 0 = (A 0 0 * A 0 0) * (A i 0 * A i 0) := by ring
      _ = 1 := by rw [h1, h2]; ring
  have hBpm : ∀ i j : Fin 4, B i j = 1 ∨ B i j = -1 := by
    intro i j
    rw [hB_eq]
    exact sign_mul_sign (sign_mul_sign (hε i) (hδ j)) (hpm i j)
  have hBdet : |B.det| = 16 := by
    have h1 := abs_det_submatrix_sign_perm (σ := id) (τ := id) hε hδ hB_eq id id
    simpa [Matrix.submatrix_id_id, hdet] using h1
  let C : Matrix (Fin 3) (Fin 3) ℤ :=
    Matrix.of (fun i j => if B i.succ j.succ = 1 then 0 else 1)
  have hC01 : ∀ i j : Fin 3, C i j = 0 ∨ C i j = 1 := by
    intro i j
    dsimp only [C, Matrix.of_apply]
    split_ifs <;> simp
  have hBC : ∀ i j : Fin 3, B i.succ j.succ = 1 - 2 * C i j := by
    intro i j
    dsimp only [C, Matrix.of_apply]
    rcases hBpm i.succ j.succ with h | h <;> simp [h]
  have hBdetC : B.det = -8 * C.det := det_normalized_four_eq hrow0 hcol0 hBC
  have hCdet : |C.det| = 2 := by
    rw [hBdetC, abs_mul] at hBdet
    norm_num at hBdet
    omega
  have h11 : B 1 1 = 1 - 2 * C 0 0 := hBC 0 0
  have h12 : B 1 2 = 1 - 2 * C 0 1 := hBC 0 1
  have h13 : B 1 3 = 1 - 2 * C 0 2 := hBC 0 2
  have h21 : B 2 1 = 1 - 2 * C 1 0 := hBC 1 0
  have h22 : B 2 2 = 1 - 2 * C 1 1 := hBC 1 1
  have h23 : B 2 3 = 1 - 2 * C 1 2 := hBC 1 2
  have h31 : B 3 1 = 1 - 2 * C 2 0 := hBC 2 0
  have h32 : B 3 2 = 1 - 2 * C 2 1 := hBC 2 1
  have h33 : B 3 3 = 1 - 2 * C 2 2 := hBC 2 2
  have hM4_row0 : ∀ j : Fin 4, M₄ 0 j = 1 := by decide
  have hM4_col0 : ∀ i : Fin 4, M₄ i 0 = 1 := by decide
  have hcheck : ∀ (σ : Fin 4 ≃ Fin 4),
      σ 0 = 0 →
      B 1 1 = M₄ (σ 1) 1 → B 1 2 = M₄ (σ 1) 2 → B 1 3 = M₄ (σ 1) 3 →
      B 2 1 = M₄ (σ 2) 1 → B 2 2 = M₄ (σ 2) 2 → B 2 3 = M₄ (σ 2) 3 →
      B 3 1 = M₄ (σ 3) 1 → B 3 2 = M₄ (σ 3) 2 → B 3 3 = M₄ (σ 3) 3 →
      ∀ i j : Fin 4, B i j = M₄ (σ i) j := by
    intro σ hσ0 e11 e12 e13 e21 e22 e23 e31 e32 e33 i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · rw [hrow0, hσ0, hM4_row0]
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [hcol0, hM4_col0]
      · fin_cases i' <;> fin_cases j'
        · exact e11
        · exact e12
        · exact e13
        · exact e21
        · exact e22
        · exact e23
        · exact e31
        · exact e32
        · exact e33
  have hperm : ∃ σ : Fin 4 ≃ Fin 4, ∀ i j : Fin 4, B i j = M₄ (σ i) j := by
    have hcases := zero_one_three_det_eq_two hC01 hCdet
    rcases hcases with hC | hC | hC | hC | hC | hC
    · refine ⟨Equiv.refl (Fin 4), hcheck _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
        simp [h11, h12, h13, h21, h22, h23, h31, h32, h33, hC, M₄]
    · refine ⟨Equiv.swap (2 : Fin 4) (3 : Fin 4), hcheck _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
        simp [h11, h12, h13, h21, h22, h23, h31, h32, h33, hC, M₄, Equiv.swap_apply_def]
    · refine ⟨Equiv.swap (1 : Fin 4) (2 : Fin 4), hcheck _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
        simp [h11, h12, h13, h21, h22, h23, h31, h32, h33, hC, M₄, Equiv.swap_apply_def]
    · refine ⟨(Equiv.swap (2 : Fin 4) (3 : Fin 4)).trans (Equiv.swap (1 : Fin 4) (2 : Fin 4)),
        hcheck _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
        simp [h11, h12, h13, h21, h22, h23, h31, h32, h33, hC, M₄, Equiv.swap_apply_def]
    · refine ⟨(Equiv.swap (1 : Fin 4) (2 : Fin 4)).trans (Equiv.swap (2 : Fin 4) (3 : Fin 4)),
        hcheck _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
        simp [h11, h12, h13, h21, h22, h23, h31, h32, h33, hC, M₄, Equiv.swap_apply_def]
    · refine ⟨Equiv.swap (1 : Fin 4) (3 : Fin 4), hcheck _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
        simp [h11, h12, h13, h21, h22, h23, h31, h32, h33, hC, M₄, Equiv.swap_apply_def]
  rcases hperm with ⟨σ, hσ⟩
  refine ⟨σ, Equiv.refl (Fin 4), ε, δ, hε, hδ, fun i j => ?_⟩
  rw [hA_eq i j, hσ i j]
  rfl

/-! ### Ruling out `ℓ = 0, 1, 2, 3` and concluding `H1` -/

private lemma isTUSet_fin_zero (A : Matrix (Fin 0) (Fin 0) ℤ) : IsTUSet A := by
  refine ⟨fun i => Fin.elim0 i, linearIndependent_empty_type, ?_⟩
  rw [Matrix.isTotallyUnimodular_iff]
  intro k f g
  rcases k with _ | k
  · rw [mem_range_signType_iff]
    simp
  · exact Fin.elim0 (f 0)

private lemma H1_proof : OMA.R_arxiv_2504_05930_R2.H1 := by
  intro ℓ hℓ A
  constructor
  · intro hA
    interval_cases ℓ
    · exact False.elim (hA.1.2.1 (isTUSet_fin_zero A))
    · have h1 := abs_le_one_of_isZeroOneSign hA.1.1.1 0 0
      have hdet := hA.2
      rw [Matrix.det_fin_one] at hdet
      omega
    · have h2 := abs_det_fin_two_le_two hA.1.1.1
      have hdet := hA.2
      omega
    · have h3 := abs_det_fin_three_le_four hA.1.1.1
      have hdet := hA.2
      omega
    · exact isEquivalent_M4_of_abs_det_eq_16 hA.1.1.1 (by simpa using hA.2)
  · intro hEq
    exact isEquivalent_isFullDimThickTEInterlace hEq isFullDimThickTEInterlace_M4

end OMA.P_arxiv_2504_05930_R2_H1

theorem OMA.sol_R2_H1 : OMA.R_arxiv_2504_05930_R2.H1 :=
  OMA.P_arxiv_2504_05930_R2_H1.H1_proof
end

section
-- Step arxiv-2504.05930.R2.H2: hypothesis H2 of reduction arxiv-2504.05930.R2
-- Credit: @apullin
-- The matrices and classification statement are from Chervet, Grappe and Vallée,
-- Totally equimodular matrices: decomposition and triangulation, arXiv:2504.05930, Conjecture 3.8. Source: https://arxiv.org/abs/2504.05930


open Matrix
open scoped BigOperators

namespace OMA.Interlace

def Sign (x : ℤ) : Prop := x = 1 ∨ x = -1
def Signs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) := ∀ i j, Sign (A i j)
def scale (n : ℕ) : ℤ := 2 ^ (n - 1)
abbrev F := ZMod 2

lemma sign_iff_abs (x : ℤ) : Sign x ↔ |x| = 1 := by
  unfold Sign
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; omega
  · rw [abs_of_nonpos hx]; omega

lemma sign_ne_zero {x : ℤ} (hx : Sign x) : x ≠ 0 := by
  rcases hx with rfl | rfl <;> decide

lemma sign_sq {x : ℤ} (h : Sign x) : x * x = 1 := by
  rcases h with rfl | rfl <;> decide

lemma sign_prod {x y : ℤ} (hx : Sign x) (hy : Sign y) : Sign (x*y) := by
  simp only [sign_iff_abs] at *
  rw [abs_mul, hx, hy, one_mul]

lemma sign_cast {x : ℤ} (hx : Sign x) : (x : F) = 1 := by
  rcases hx with rfl | rfl <;> decide

lemma cast_two : (2 : F) = 0 := by decide

lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

lemma abs_le_or_sign {x : ℤ} (h : |x| ≤ 1) : x = 0 ∨ Sign x := by
  unfold Sign
  have := abs_le.mp h
  omega

lemma abs_resign {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℤ)
    (s t : α → ℤ) (hs : ∀ i, Sign (s i)) (ht : ∀ j, Sign (t j)) :
    |(Matrix.of fun i j => s i * t j * A i j).det| = |A.det| := by
  have h : (Matrix.of fun i j => s i * t j * A i j) =
      Matrix.of (fun i j => s i * (Matrix.of fun i j => t j * A i j) i j) := by
    ext i j
    simp [mul_assoc]
  have habs (u : α → ℤ) (hu : ∀ i, Sign (u i)) : |∏ i, u i| = 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one fun i _ => (sign_iff_abs _).mp (hu i)
  rw [h, det_mul_column, det_mul_row, abs_mul, abs_mul, habs s hs, habs t ht, one_mul, one_mul]

lemma sign_det_dvd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : Signs A) :
    scale n ∣ A.det := by
  cases n with
  | zero => simp [scale]
  | succ n =>
    let B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
      Matrix.of fun i j => if i = 0 then A 0 j else (A i j - A 0 j) / 2
    let c : Fin (n+1) → ℤ := fun i => if i = 0 then 1 else 2
    let d : Fin (n+1) → ℤ := fun i => if i = 0 then 0 else -1
    have e : (Matrix.of fun i j => c i * B i j).det = A.det :=
      det_eq_of_forall_row_eq_smul_add_const d 0 (by simp [d]) (by
        intro i j
        by_cases hi : i = 0
        · simp [hi, B, c, d]
        · simp only [Matrix.of_apply, B, c, d, hi, if_false]
          rcases hA i j with hij | hij <;> rcases hA 0 j with h0j | h0j <;> norm_num [hij, h0j])
    rw [← e, det_mul_column]
    have hc : ∏ i, c i = scale (n+1) := by
      rw [Fin.prod_univ_succ]
      simp [c, scale, Fin.succ_ne_zero]
    rw [hc]
    exact dvd_mul_right _ _

def Uniform {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :=
  ∀ {k : ℕ} (f : Fin k → Fin m) (g g' : Fin k → Fin n),
    f.Injective → g.Injective → g'.Injective →
    (A.submatrix f g).det ≠ 0 → (A.submatrix f g').det ≠ 0 →
    |(A.submatrix f g).det| = |(A.submatrix f g').det|

lemma Uniform.sub {m n m' n' : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (h : Uniform A) (f : Fin m' → Fin m) (g : Fin n' → Fin n)
    (hf : f.Injective) (hg : g.Injective) : Uniform (A.submatrix f g) :=
  fun p q q' hp hq hq' => h (f ∘ p) (g ∘ q) (g ∘ q') (hf.comp hp) (hg.comp hq) (hg.comp hq')

def resign {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (s : Fin m → ℤ) (t : Fin n → ℤ) :=
  Matrix.of fun i j => s i * t j * A i j

lemma abs_det_resign_sub {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (s : Fin m → ℤ) (t : Fin n → ℤ) (hs : ∀ i, Sign (s i)) (ht : ∀ i, Sign (t i))
    (f : Fin k → Fin m) (g : Fin k → Fin n) :
    |((resign A s t).submatrix f g).det| = |(A.submatrix f g).det| :=
  abs_resign (A.submatrix f g) (s ∘ f) (t ∘ g) (fun _ => hs _) (fun _ => ht _)

lemma Uniform.resign {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (h : Uniform A) (s : Fin m → ℤ) (t : Fin n → ℤ)
    (hs : ∀ i, Sign (s i)) (ht : ∀ i, Sign (t i)) : Uniform (resign A s t) := by
  intro k f g g' hf hg hg' hn hn'
  have H := abs_det_resign_sub A s t hs ht f
  rw [H g, H g']
  apply h f g g' hf hg hg'
  · apply abs_ne_zero.mp
    rw [← H g]
    exact abs_ne_zero.mpr hn
  · apply abs_ne_zero.mp
    rw [← H g']
    exact abs_ne_zero.mpr hn'

lemma abs_sub_equiv {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (f g : Fin k ≃ Fin n) :
    |(A.submatrix f g).det| = |A.det| :=
  Matrix.abs_det_reindex f.symm g.symm A

lemma split_fin {k n : ℕ} (f : Fin k → Fin n) (hf : f.Injective) :
    ∃ e : Fin k ⊕ Fin (n-k) ≃ Fin n, ∀ i, e (Sum.inl i) = f i := by
  classical
  letI : Fintype (Set.range f) := Fintype.ofFinite _
  letI : Fintype {a : Fin n // a ∉ Set.range f} := Fintype.ofFinite _
  let e₁ := Equiv.ofInjective f hf
  let e₂ := Equiv.sumCompl (fun x => x ∈ Set.range f)
  have h : Fintype.card (Set.range f) + Fintype.card {a : Fin n // a ∉ Set.range f} = n := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr e₂
  have h₁ : k = Fintype.card (Set.range f) := by simpa only [Fintype.card_fin] using Fintype.card_congr e₁
  have he : Fintype.card {a : Fin n // a ∉ Set.range f} = n-k := by omega
  let e₃ := (Fintype.equivFinOfCardEq he).symm
  exact ⟨(Equiv.sumCongr e₁ e₃).trans e₂, fun _ => rfl⟩

lemma abs_complement {n k : ℕ} {A D : Matrix (Fin n) (Fin n) ℤ} {s : ℤ}
    (h : A * D = s • 1) (f g : Fin k → Fin n) (hf : f.Injective) (hg : g.Injective) :
    ∃ f' g' : Fin (n-k) → Fin n,
      |A.det| * |(D.submatrix g f).det| = |s| ^ k * |(A.submatrix f' g').det| := by
  classical
  obtain ⟨e, he⟩ := split_fin f hf
  obtain ⟨e', he'⟩ := split_fin g hg
  let B := A.submatrix e e'
  let C := D.submatrix e' e
  have hc : B * C = s • 1 := by
    change A.submatrix e e' * D.submatrix e' e = _
    rw [Matrix.submatrix_mul_equiv, h]
    ext i j
    change s * (1 : Matrix (Fin n) (Fin n) ℤ) (e i) (e j) =
      s * (1 : Matrix (Fin k ⊕ Fin (n-k)) (Fin k ⊕ Fin (n-k)) ℤ) i j
    simp only [Matrix.one_apply, e.injective.eq_iff]
  let T := fromBlocks C.toBlocks₁₁ 0 C.toBlocks₂₁ (1 : Matrix (Fin (n-k)) (Fin (n-k)) ℤ)
  have hT : B * T = fromBlocks (s • 1) B.toBlocks₁₂ 0 B.toBlocks₂₂ := by
    have hh : fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ *
        fromBlocks C.toBlocks₁₁ C.toBlocks₁₂ C.toBlocks₂₁ C.toBlocks₂₂ = s • 1 := by
      simpa only [Matrix.fromBlocks_toBlocks] using hc
    rw [Matrix.fromBlocks_multiply] at hh
    have h11 : B.toBlocks₁₁ * C.toBlocks₁₁ + B.toBlocks₁₂ * C.toBlocks₂₁ =
        s • (1 : Matrix (Fin k) (Fin k) ℤ) := by
      refine (congrArg Matrix.toBlocks₁₁ hh).trans ?_
      ext i j
      change s * (1 : Matrix (Fin k ⊕ Fin (n-k)) (Fin k ⊕ Fin (n-k)) ℤ)
        (Sum.inl i) (Sum.inl j) = s * (1 : Matrix (Fin k) (Fin k) ℤ) i j
      simp only [Matrix.one_apply, Sum.inl.injEq]
    have h21 : B.toBlocks₂₁ * C.toBlocks₁₁ + B.toBlocks₂₂ * C.toBlocks₂₁ = 0 := by
      refine (congrArg Matrix.toBlocks₂₁ hh).trans ?_
      ext i j
      change s * (1 : Matrix (Fin k ⊕ Fin (n-k)) (Fin k ⊕ Fin (n-k)) ℤ)
        (Sum.inr i) (Sum.inl j) = 0
      simp
    calc
      B * T = fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ * T := by
        rw [Matrix.fromBlocks_toBlocks]
      _ = _ := by
        rw [show T = _ from rfl, Matrix.fromBlocks_multiply]
        simp [h11, h21]
  have hdet := congrArg Matrix.det hT
  simp only [det_mul, T, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁,
    det_one, mul_one, det_smul, Fintype.card_fin] at hdet
  have hdet' := congrArg abs hdet
  simp only [abs_mul, abs_pow] at hdet'
  have hb : |B.det| = |A.det| := abs_det_reindex e.symm e'.symm A
  have h11 : C.toBlocks₁₁ = D.submatrix g f := by
    ext i j
    exact congrArg₂ D (he' i) (he j)
  rw [hb, h11] at hdet'
  exact ⟨e ∘ Sum.inr, e' ∘ Sum.inr, hdet'⟩

end OMA.Interlace

namespace OMA.Interlace

lemma pair_inj {α : Type*} {a b : α} (h : a ≠ b) : Function.Injective ![a,b] := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact (h hij).elim
  · exact (h hij.symm).elim
  · rfl

lemma small_sign {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : Signs A) (hn : n ≤ 2) :
    |A.det| ≤ scale n := by
  interval_cases n
  · have : A.det = 1 := Matrix.det_isEmpty
    norm_num [this, scale]
  · rw [det_fin_one, (sign_iff_abs _).mp (hA 0 0)]
    norm_num [scale]
  · rw [det_fin_two]
    have h₁ := (sign_iff_abs _).mp (sign_prod (hA 0 0) (hA 1 1))
    have h₂ := (sign_iff_abs _).mp (sign_prod (hA 0 1) (hA 1 0))
    have h := abs_add_le (A 0 0 * A 1 1) (-(A 0 1 * A 1 0))
    rw [← sub_eq_add_neg, abs_neg] at h
    rw [h₁, h₂] at h
    exact h

lemma smul_one_entry {α : Type*} [DecidableEq α] (s : ℤ) (i j : α) :
    (s • (1 : Matrix α α ℤ)) i j = if i = j then s else 0 := by
  change s * (1 : Matrix α α ℤ) i j = _
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma matrix_smul_cancel {α β : Type*} {X Y : Matrix α β ℤ} {c : ℤ}
    (hc : c ≠ 0) (h : c • X = c • Y) : X = Y := by
  ext i j
  exact mul_left_cancel₀ hc (congrArg (fun Z : Matrix α β ℤ => Z i j) h)

structure Scaled {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) where
  D : Matrix (Fin (n+1)) (Fin (n+1)) ℤ
  q : ℤ
  qpos : 0 < q
  det_eq : |A.det| = scale (n+1) * q
  left : A * D = (2*q) • 1
  right : D * A = (2*q) • 1
  cof : ∀ i j, |(A.submatrix i.succAbove j.succAbove).det| = scale n * |D j i|

lemma make_scaled {n : ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ}
    (hn : 1 ≤ n) (hA : Signs A) (hdet : A.det ≠ 0) : Nonempty (Scaled A) := by
  classical
  obtain ⟨q₀, hq₀⟩ := sign_det_dvd hA
  have hq : |A.det| = scale (n+1) * |q₀| := by
    rw [hq₀, abs_mul, abs_of_pos (scale_pos _)]
  have hs : scale (n+1) = scale n * 2 := by
    unfold scale
    change (2 : ℤ)^n = 2^(n-1)*2
    conv_lhs => rw [show n=(n-1)+1 by omega, pow_succ]
  let s : ℤ := if 0 ≤ A.det then 1 else -1
  have hsign : Sign s := by unfold s; split <;> simp [Sign]
  have hdets : s * A.det = |A.det| := by
    by_cases h : 0 ≤ A.det <;> simp [s, h, abs_of_nonneg, abs_of_neg (lt_of_not_ge h)]
  have ha : ∀ i j, scale n ∣ s * A.adjugate i j := by
    intro i j
    rw [adjugate_fin_succ_eq_det_submatrix, ← mul_assoc]
    apply dvd_mul_of_dvd_right
    exact sign_det_dvd (fun x y => hA (j.succAbove x) (i.succAbove y))
  choose d hd using ha
  let D : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := Matrix.of d
  have hD : s • A.adjugate = scale n • D := by
    ext i j
    exact hd i j
  have hl : A * D = (2 * |q₀|) • 1 := by
    apply matrix_smul_cancel (ne_of_gt (scale_pos n))
    calc
      scale n • (A * D) = A * (s • A.adjugate) := by rw [hD, Matrix.mul_smul]
      _ = scale n • ((2 * |q₀|) • 1) := by
        rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, smul_smul, hdets, hq, hs, mul_assoc]
  have hr : D * A = (2 * |q₀|) • 1 := by
    apply matrix_smul_cancel (ne_of_gt (scale_pos n))
    calc
      scale n • (D * A) = (s • A.adjugate) * A := by rw [hD, Matrix.smul_mul]
      _ = scale n • ((2 * |q₀|) • 1) := by
        rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, smul_smul, hdets, hq, hs, mul_assoc]
  refine ⟨⟨D, |q₀|, ?_, hq, hl, hr, ?_⟩⟩
  · apply abs_pos.mpr
    exact fun h => hdet (by rw [hq₀, h, mul_zero])
  · intro i j
    have hc := congrArg abs (hd j i)
    rw [abs_mul, (sign_iff_abs _).mp hsign, one_mul, abs_mul,
      abs_of_pos (scale_pos n), adjugate_fin_succ_eq_det_submatrix, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul] at hc
    exact hc

lemma Scaled.two_abs {n : ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ} (I : Scaled A)
    (hn : 2 ≤ n) (hA : Signs A) (f g : Fin 2 → Fin (n+1)) (hf : f.Injective) (hg : g.Injective) :
    ∃ t : ℤ, |(I.D.submatrix f g).det| = I.q * t := by
  obtain ⟨p, q, hcomp⟩ := abs_complement I.left g f hg hf
  obtain ⟨u, hu⟩ := sign_det_dvd (A := A.submatrix p q) (fun i j => hA (p i) (q j))
  have hp : scale (n+1) = 4 * scale (n+1-2) := by
    unfold scale
    have he : n+1-1 = (n+1-2-1)+2 := by omega
    rw [he, pow_add]
    ring
  have hh : |(A.submatrix p q).det| = scale (n+1-2) * |u| := by
    rw [hu, abs_mul, abs_of_pos (scale_pos _)]
  rw [I.det_eq, hp, hh, abs_of_pos (by have := I.qpos; positivity :
    0 < 2 * I.q)] at hcomp
  refine ⟨|u|, mul_left_cancel₀ (a := 4 * scale (n+1-2) * I.q) (by
    have := I.qpos
    have := scale_pos (n+1-2)
    positivity) ?_⟩
  linarith only [hcomp, show (2 * I.q) ^ 2 * (scale (n+1-2) * |u|) =
      (4 * scale (n+1-2) * I.q) * (I.q * |u|) by ring]

lemma product_column_nonzero {α : Type*} [Fintype α] [DecidableEq α]
    {A D : Matrix α α ℤ} {s : ℤ} (h : A*D = s • 1) (hs : s ≠ 0) (j : α) :
    ∃ i, D i j ≠ 0 := by
  by_contra! hz
  have e := congrArg (fun X : Matrix α α ℤ => X j j) h
  rw [smul_one_entry, if_pos rfl, mul_apply] at e
  apply hs
  simpa [hz] using e.symm

lemma product_row_nonzero {α : Type*} [Fintype α] [DecidableEq α]
    {A D : Matrix α α ℤ} {s : ℤ} (h : D*A = s • 1) (hs : s ≠ 0) (i : α) :
    ∃ j, D i j ≠ 0 := by
  by_contra! hz
  have e := congrArg (fun X : Matrix α α ℤ => X i i) h
  rw [smul_one_entry, if_pos rfl, mul_apply] at e
  apply hs
  simpa [hz] using e.symm

lemma two_nonzero {n : ℕ} (hn : 2 ≤ n) {A D : Matrix (Fin n) (Fin n) ℤ}
    {s : ℤ} (h : A*D = s • 1) (hs : s ≠ 0) :
    ∃ f g : Fin 2 → Fin n, f.Injective ∧ g.Injective ∧ (D.submatrix f g).det ≠ 0 := by
  classical
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by intro e; have := congrArg Fin.val e; simp [a,b] at this
  obtain ⟨i, hi⟩ := product_column_nonzero h hs a
  by_contra! hc
  have he (j : Fin n) : D i a * D j b = D i b * D j a := by
    by_cases hij : i = j
    · simp [hij, mul_comm]
    have hh := hc ![i,j] ![a,b] (pair_inj hij) (pair_inj hab)
    rw [det_fin_two, sub_eq_zero] at hh
    exact hh
  have hh : D i a * (A*D) b b = D i b * (A*D) b a := by
    simp only [mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    calc
      D i a * (A b j * D j b) = A b j * (D i a * D j b) := by ring
      _ = A b j * (D i b * D j a) := by rw [he]
      _ = _ := by ring
  rw [h, smul_one_entry, if_pos rfl, smul_one_entry, if_neg hab.symm, mul_zero] at hh
  exact (mul_ne_zero hi hs) hh

lemma two_bound {n : ℕ} {D : Matrix (Fin n) (Fin n) ℤ}
    (h : ∀ i j, |D i j| ≤ 1) (f g : Fin 2 → Fin n) :
    |(D.submatrix f g).det| ≤ 2 := by
  rw [det_fin_two]
  rw [sub_eq_add_neg]
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  simp only [submatrix_apply, abs_mul]
  have hm (i j k l : Fin n) : |D i j| * |D k l| ≤ 1 := by
    exact (mul_le_mul (h i j) (h k l) (abs_nonneg _) zero_le_one).trans (by norm_num)
  linarith [hm (f 0) (g 0) (f 1) (g 1), hm (f 0) (g 1) (f 1) (g 0)]

lemma Scaled.parity {n : ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ} (I : Scaled A)
    (hn : 2 ≤ n) (hA : Signs A) (hq : I.q = 2) (i i' j j' : Fin (n+1)) :
    (I.D i j : F) * (I.D i' j' : F) = (I.D i j' : F) * (I.D i' j : F) := by
  by_cases hi : i = i'
  · simp [hi, mul_comm]
  by_cases hj : j = j'
  · simp [hj]
  obtain ⟨t, ht⟩ := I.two_abs hn hA ![i,i'] ![j,j'] (pair_inj hi) (pair_inj hj)
  rw [hq] at ht
  have hm : (2 : ℤ) ∣ (I.D.submatrix ![i,i'] ![j,j']).det := by
    by_cases h : 0 ≤ (I.D.submatrix ![i,i'] ![j,j']).det
    · rw [abs_of_nonneg h] at ht
      exact ⟨t, ht⟩
    · rw [abs_of_neg (lt_of_not_ge h)] at ht
      exact ⟨-t, by linarith⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hm
  rw [det_fin_two] at hz
  push_cast at hz
  exact sub_eq_zero.mp (by simpa using hz)

def ProperSmall {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ {k : ℕ}, k < n → ∀ (f g : Fin k → Fin n), f.Injective → g.Injective →
    |(A.submatrix f g).det| ≤ scale k

lemma minimal_inverse {n : ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ}
    (hA : Signs A) (hs : ProperSmall A) (hb : scale (n+1) < |A.det|) :
    ∃ I : Scaled A, I.q = 2 ∧ Signs I.D := by
  classical
  have hn : 2 ≤ n := by
    by_contra! h
    exact (not_lt_of_ge (small_sign hA (by omega))) hb
  have hdet : A.det ≠ 0 := by
    intro e
    rw [e, abs_zero] at hb
    exact (not_lt_of_ge (scale_pos (n+1)).le) hb
  obtain ⟨I⟩ := make_scaled (by omega) hA hdet
  have hbd (i j : Fin (n+1)) : |I.D i j| ≤ 1 := by
    have hh := hs (Nat.lt_succ_self n) j.succAbove i.succAbove
      j.succAboveEmb.injective i.succAboveEmb.injective
    rw [I.cof] at hh
    have hp := scale_pos n
    nlinarith
  have hqgt : 1 < I.q := by
    rw [I.det_eq] at hb
    have hp := scale_pos (n+1)
    nlinarith
  have hne : 2*I.q ≠ 0 := by have := I.qpos; positivity
  obtain ⟨f,g,hf,hg,hnz⟩ := two_nonzero (by omega) I.left hne
  obtain ⟨t, ht⟩ := I.two_abs hn hA f g hf hg
  have htwo := two_bound hbd f g
  have hp := abs_pos.mpr hnz
  rw [ht] at htwo hp
  have htpos : 1 ≤ t := by
    have hq := I.qpos
    by_contra! h
    have h := mul_nonpos_of_nonneg_of_nonpos hq.le (by omega : t ≤ 0)
    omega
  have hq : I.q = 2 := by
    have hq := I.qpos
    nlinarith
  refine ⟨I, hq, fun i j => ?_⟩
  rcases abs_le_or_sign (hbd i j) with hzero | hsign
  · obtain ⟨i', hi'⟩ := product_column_nonzero I.left hne j
    obtain ⟨j', hj'⟩ := product_row_nonzero I.right hne i
    have he := I.parity hn hA hq i i' j j'
    have hi' := (abs_le_or_sign (hbd i' j)).resolve_left hi'
    have hj' := (abs_le_or_sign (hbd i j')).resolve_left hj'
    simp [hzero, sign_cast hi', sign_cast hj'] at he
  · exact hsign

end OMA.Interlace

namespace OMA.Interlace

def digit (z : ℤ) : ℤ := (1-z)/2
def bit (z : ℤ) : F := digit z

lemma digit_values {z : ℤ} (hz : Sign z) : digit z = 0 ∨ digit z = 1 := by
  rcases hz with rfl | rfl <;> decide

lemma digit_spec {z : ℤ} (hz : Sign z) : 1 - 2 * digit z = z := by
  rcases hz with rfl | rfl <;> decide

lemma bit_inj {x y : ℤ} (hx : Sign x) (hy : Sign y) (h : bit x = bit y) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | rfl | exact False.elim ((by decide : ¬ bit _ = bit _) h)

lemma bit_mul {x y : ℤ} (hx : Sign x) (hy : Sign y) : bit (x*y) = bit x + bit y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

lemma f_cases (x : F) : x = 0 ∨ x = 1 := (by decide : ∀ x : F, x = 0 ∨ x = 1) x
lemma f_add_self (x : F) : x+x = 0 := (by decide : ∀ x : F, x+x=0) x
lemma f_sq (x : F) : x*x = x := (by decide : ∀ x : F, x*x=x) x
lemma f_sub (x y : F) : x-y=x+y := (by decide : ∀ x y : F, x-y=x+y) x y

lemma cast_two_mul (x : ℤ) : ((2*x : ℤ) : F) = 0 := by
  push_cast
  rw [cast_two, zero_mul]

lemma row_even {n : ℕ} {A C : Matrix (Fin n) (Fin n) ℤ} (hA : Signs A) (hC : Signs C)
    (h : A*C = (4 : ℤ) • 1) (p i : Fin n) : ∑ j, bit (A i j * A p j) = 0 := by
  have hv (k : Fin n) := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M k p) h
  simp only [smul_one_entry, mul_apply] at hv
  let u (j : Fin n) := digit (A i j * A p j) * (A p j * C j p)
  have hu (j : Fin n) : 2 * u j = A p j * C j p - A i j * C j p := by
    have hp := sign_sq (hA p j)
    have hx := digit_spec (sign_prod (hA i j) (hA p j))
    dsimp [u]
    linear_combination -(A p j * C j p) * hx - (A i j * C j p) * hp
  have hsum : (∑ j, u j) = 2 * (if i = p then 0 else 1) := by
    have hd : 2 * (∑ j, u j) = (∑ j, A p j * C j p) - (∑ j, A i j * C j p) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => hu j)
    rw [hv p, hv i, if_pos rfl] at hd
    by_cases e : i = p <;> simp [e] at hd ⊢ <;> omega
  have he := congrArg (fun z : ℤ => (z : F)) hsum
  simp only [cast_two_mul, Int.cast_sum] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro j _
  dsimp [bit,u]
  rw [Int.cast_mul, sign_cast (sign_prod (hA p j) (hC j p)), mul_one]

lemma column_rigid {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (hA : Signs A) (hB : Signs B) (p j : Fin n)
    (h0 : ∀ i, ∑ k, bit (A i k * A p k) = 0)
    (h1 : ∀ i, ∑ k, bit (B i k * B p k) = 0)
    (h : ∀ i k, k ≠ j → B i k = A i k) :
    ∀ i, B i j = (B p j * A p j) * A i j := by
  intro i
  have hs : (∑ k ∈ Finset.univ.erase j, bit (B i k * B p k)) =
      ∑ k ∈ Finset.univ.erase j, bit (A i k * A p k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [h i k (Finset.mem_erase.mp hk).1, h p k (Finset.mem_erase.mp hk).1]
  have hB' := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
    (fun k => bit (B i k * B p k)) (Finset.mem_univ j)
  have hA' := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
    (fun k => bit (A i k * A p k)) (Finset.mem_univ j)
  rw [h1 i, hs] at hB'
  rw [h0 i] at hA'
  have he := bit_inj (sign_prod (hB i j) (hB p j)) (sign_prod (hA i j) (hA p j))
    (add_left_cancel (hB'.trans hA'.symm))
  linear_combination (B p j) * he - (B i j) * sign_sq (hB p j)

lemma exists_replacement {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.det ≠ 0) {v : Fin n → ℤ} (hv : ∃ i, v i ≠ 0) :
    ∃ j, (A.updateCol j v).det ≠ 0 := by
  by_contra! h
  have hz : A.cramer v = 0 := funext fun i => (Matrix.cramer_apply A v i).trans (h i)
  have he := Matrix.mulVec_cramer A v
  rw [hz, Matrix.mulVec_zero] at he
  obtain ⟨i,hi⟩ := hv
  exact (mul_ne_zero hA hi) (congrFun he.symm i)

end OMA.Interlace

namespace OMA.Interlace

lemma fin_other {d : ℕ} (hd : 2 ≤ d) (j : Fin d) : ∃ k : Fin d, k ≠ j := by
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  by_cases h : a = j
  · exact ⟨b, fun e => by have := congrArg Fin.val (e.trans h.symm); simp [a, b] at this⟩
  · exact ⟨a,h⟩

lemma no_extension {d : ℕ} (hd : 3 ≤ d)
    {M C : Matrix (Fin d) (Fin d) ℤ} (hC : Signs C)
    (hL : M*C = (4 : ℤ) • 1) (hR : C*M = (4 : ℤ) • 1)
    (hdet : |M.det| = 2^d)
    {N : Matrix (Fin (d+1)) (Fin (d+1)) ℤ} (hN : Signs N) (hU : Uniform N) (j : Fin d)
    (hsub : ∀ a b, N a.castSucc b.castSucc = M a b)
    (hdup : ∀ a, N a.castSucc (Fin.last d) = M a j)
    (hsep : N (Fin.last d) (Fin.last d) = -N (Fin.last d) j.castSucc) : False := by
  classical
  let l := Fin.last d
  let P := N.updateCol l (fun a => N a l + (-1 : ℤ) * N a j.castSucc)
  have hPl : P.det = N.det := det_updateCol_add_smul_self N (Fin.castSucc_ne_last j).symm (-1)
  have hPsub : P.submatrix l.succAbove l.succAbove = M := by
    ext i k
    simpa [P, l, Matrix.updateCol_ne (Fin.castSucc_ne_last k)] using hsub i k
  have hPzero (i : Fin d) : P i.castSucc l = 0 := by
    simp [P, l, hdup, hsub]
  have hPval : P l l = (-2) * N l j.castSucc := by
    simp only [P, Matrix.updateCol_self, l, hsep]
    ring
  have hNd : |N.det| = 2^(d+1) := by
    rw [← hPl, det_succ_column P l, Fin.sum_univ_castSucc]
    have hz : (∑ i : Fin d, (-1 : ℤ)^(i.castSucc.val+l.val) * P i.castSucc l *
        (P.submatrix i.castSucc.succAbove l.succAbove).det) = 0 := by simp [hPzero]
    rw [hz, zero_add, hPsub, hPval, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, (sign_iff_abs _).mp (hN l j.castSucc), mul_one, hdet, pow_succ]
    norm_num
    ring
  obtain ⟨I⟩ := make_scaled (by omega) hN (abs_ne_zero.mp (by rw [hNd]; positivity))
  have hq : I.q = 2 := by
    have he := I.det_eq
    rw [hNd, pow_succ] at he
    have hscale : scale (d+1) = (2:ℤ)^d := rfl
    rw [hscale] at he
    exact (mul_left_cancel₀ (by positivity : (2:ℤ)^d ≠ 0) he).symm
  have hIl : N * I.D = (4 : ℤ) • 1 := by rw [I.left, hq]; rfl
  have hIr : I.D * N = (4 : ℤ) • 1 := by rw [I.right, hq]; rfl
  have foldcol (i k : Fin d) :
      I.D k.castSucc i.castSucc + (if k = j then I.D l i.castSucc else 0) = C k i := by
    let W (k : Fin d) := I.D k.castSucc i.castSucc + (if k = j then I.D l i.castSucc else 0)
    have hw : M *ᵥ W = M *ᵥ (fun k => C k i) := by
      funext a
      have e := congrArg (fun X : Matrix (Fin (d+1)) (Fin (d+1)) ℤ =>
        X a.castSucc i.castSucc) hIl
      rw [mul_apply, smul_one_entry, Fin.sum_univ_castSucc] at e
      have e' := congrArg (fun X : Matrix (Fin d) (Fin d) ℤ => X a i) hL
      rw [mul_apply, smul_one_entry] at e'
      simp only [hsub,hdup, Fin.castSucc_inj] at e
      simp only [mulVec, dotProduct, W, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact e.trans e'.symm
    have he := congrArg (fun v => C *ᵥ v) hw
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hR, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at he
    have hh := congrFun he k
    change (4 : ℤ) * W k = 4 * C k i at hh
    exact mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) hh
  obtain ⟨k,hkj⟩ := fin_other (by omega) j
  have hK (i : Fin d) : Sign (I.D k.castSucc i.castSucc) := by
    have e := foldcol i k
    rw [if_neg hkj, add_zero] at e
    rw [e]
    exact hC k i
  have small (i : Fin d) (z : Fin (d+1)) : I.D z i.castSucc = 0 ∨ Sign (I.D z i.castSucc) := by
    by_cases hz : I.D z i.castSucc = 0
    · exact Or.inl hz
    right
    let a := i.castSucc
    have hne (b : Fin (d+1)) (hb : I.D b a ≠ 0) :
        (N.submatrix a.succAbove b.succAbove).det ≠ 0 := by
      apply abs_ne_zero.mp
      rw [I.cof]
      exact mul_ne_zero (ne_of_gt (scale_pos d)) (abs_ne_zero.mpr hb)
    have hcmp := hU a.succAbove z.succAbove k.castSucc.succAbove
      a.succAboveEmb.injective z.succAboveEmb.injective k.castSucc.succAboveEmb.injective
      (hne z hz) (hne k.castSucc (sign_ne_zero (hK i)))
    rw [I.cof, I.cof, (sign_iff_abs _).mp (hK i)] at hcmp
    exact (sign_iff_abs _).mpr (mul_left_cancel₀ (ne_of_gt (scale_pos d)) hcmp)
  let a : Fin d := ⟨0, by omega⟩
  have hpar (i : Fin d) : (I.D l i.castSucc : F) = (I.D l a.castSucc : F) := by
    have he := I.parity (by omega) hN hq l k.castSucc i.castSucc a.castSucc
    simpa [sign_cast (hK i), sign_cast (hK a)] using he
  have row_impossible (z : Fin (d+1)) (hz : ∀ i : Fin d, I.D z i.castSucc = 0) : False := by
    obtain ⟨p,hp⟩ := fin_other (by omega) z
    have he := congrArg (fun X : Matrix (Fin (d+1)) (Fin (d+1)) ℤ => X z p) hIr
    rw [smul_one_entry, if_neg hp.symm, mul_apply, Fin.sum_univ_castSucc] at he
    have hlast : I.D z l = 0 := (mul_eq_zero.mp (by simpa [hz, l] using he :
      I.D z l * N l p = 0)).resolve_right (sign_ne_zero (hN l p))
    obtain ⟨y,hy⟩ := product_row_nonzero hIr (by decide) z
    exact hy (Fin.lastCases hlast hz y)
  rcases small a l with h0 | h1
  · apply row_impossible l
    intro i
    rcases small i l with hi | hi
    · exact hi
    · have := hpar i
      rw [h0, Int.cast_zero, sign_cast hi] at this
      exact ((by decide : (1 : F) ≠ 0) this).elim
  · apply row_impossible j.castSucc
    intro i
    rcases small i j.castSucc with hi | hi
    · exact hi
    · have he := congrArg (fun x : ℤ => (x : F)) (foldcol i j)
      rw [if_pos rfl, Int.cast_add, sign_cast (hC j i), sign_cast hi, hpar, sign_cast h1] at he
      exact ((by decide : (1 : F) + 1 ≠ 1) he).elim

end OMA.Interlace

namespace OMA.Interlace

lemma append_inj {α : Type*} {n : ℕ} {f : Fin n → α} {x : α}
    (hf : f.Injective) (hx : ∀ i, x ≠ f i) : (Fin.lastCases (motive := fun _ => α) x f).Injective := by
  intro a b
  refine Fin.lastCases ?_ (fun i => ?_) a
  · refine Fin.lastCases (fun _ => rfl) (fun i e => ?_) b
    exact (hx i (by simpa using e)).elim
  · refine Fin.lastCases (fun e => ?_) (fun j e => ?_) b
    · exact (hx i (by simpa using e.symm)).elim
    · exact congrArg Fin.castSucc (hf (by simpa using e))

lemma update_inj {α β : Type*} [DecidableEq α] {f : α → β} {x : β} (j : α)
    (hf : f.Injective) (hx : ∀ i, x ≠ f i) : (Function.update f j x).Injective := by
  intro a b h
  by_cases ha : a = j <;> by_cases hb : b = j
  · exact ha.trans hb.symm
  · exact (hx b (by simpa [ha,hb] using h)).elim
  · exact (hx a (by simpa [ha,hb] using h.symm)).elim
  · exact hf (by simpa [ha,hb] using h)

lemma proper_small_of_thick {n : ℕ} (hn : 3 ≤ n) {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : Signs A) (hU : Uniform A) (hdet : |A.det| = 2^n) : ProperSmall A := by
  classical
  let Bad (k : ℕ) := ∃ f g : Fin k → Fin n, f.Injective ∧ g.Injective ∧
    scale k < |(A.submatrix f g).det|
  have hex : ∃ k, Bad k := by
    refine ⟨n,id,id,Function.injective_id,Function.injective_id,?_⟩
    change scale n < |A.det|
    rw [hdet]
    have hpow : (2 : ℤ)^n = 2 * scale n := by
      unfold scale
      conv_lhs => rw [show n = (n-1)+1 by omega,pow_succ,mul_comm]
    rw [hpow]
    have := scale_pos n
    omega
  obtain ⟨k,hbk,hmin⟩ : ∃ k, Bad k ∧ ∀ t, t < k → ¬Bad t :=
    ⟨Nat.find hex,Nat.find_spec hex,fun _ => Nat.find_min hex⟩
  obtain ⟨f,g,hf,hg,hbad⟩ := hbk
  have hk3 : 3 ≤ k := by
    by_contra! h
    exact (not_lt_of_ge (small_sign (fun i j => hA (f i) (g j)) (by omega))) hbad
  have hkn : k ≤ n := by simpa using Fintype.card_le_of_injective f hf
  have same : k = n := by
    by_contra! hne
    have hlt : k < n := lt_of_le_of_ne hkn hne
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    let M := A.submatrix f g
    have hsign : Signs M := fun i j => hA (f i) (g j)
    have hproper (g' : Fin (m+1) → Fin n) (hg' : g'.Injective) :
        ProperSmall (A.submatrix f g') := by
      intro t ht p q hp hq
      apply le_of_not_gt
      exact fun hh => hmin t ht ⟨f ∘ p, g' ∘ q, hf.comp hp, hg'.comp hq, hh⟩
    obtain ⟨I,hq,hI⟩ := minimal_inverse hsign (hproper g hg) hbad
    have hMdet : |M.det| = 2^(m+1) := by
      rw [I.det_eq, hq, pow_succ]
      rfl
    have hML : M * I.D = (4 : ℤ) • 1 := by rw [I.left,hq]; rfl
    have hMR : I.D * M = (4 : ℤ) • 1 := by rw [I.right,hq]; rfl
    obtain ⟨u,hu⟩ : ∃ u : Fin n, ∀ i, u ≠ g i := by
      by_contra! h
      have hh := Fintype.card_congr (Equiv.ofBijective g ⟨hg,fun x => ⟨_,(h x).choose_spec.symm⟩⟩)
      simp at hh
      omega
    let v := fun i => A (f i) u
    have hv : ∃ i, v i ≠ 0 := ⟨0, sign_ne_zero (hA (f 0) u)⟩
    obtain ⟨j,hj⟩ := exists_replacement (A := M)
      (abs_ne_zero.mp (by rw [hMdet]; positivity)) hv
    let g' := Function.update g j u
    have hg' : g'.Injective := update_inj j hg hu
    let M' := A.submatrix f g'
    have hEq : M' = M.updateCol j v := by
      ext i a
      by_cases ha : a = j <;> simp [ha,M',M,g',v]
    have hdet' : M'.det ≠ 0 := by rwa [hEq]
    have hcomp : |M'.det| = |M.det| := hU f g' g hf hg' hg
      hdet' (abs_ne_zero.mp (by rw [hMdet]; positivity))
    have hbad' : scale (m+1) < |M'.det| := hcomp.symm ▸ hbad
    have hsign' : Signs M' := fun i j => hA (f i) (g' j)
    obtain ⟨I',hq',hI'⟩ := minimal_inverse hsign' (hproper g' hg') hbad'
    have hM'L : M' * I'.D = (4 : ℤ) • 1 := by rw [I'.left,hq']; rfl
    let s := A (f 0) u * A (f 0) (g j)
    have hs : Sign s := sign_prod (hA _ _) (hA _ _)
    have hcopy (i : Fin (m+1)) : A (f i) u = s * A (f i) (g j) := by
      have h := column_rigid hsign hsign' 0 j (row_even hsign hI hML 0)
        (row_even hsign' hI' hM'L 0) (by
          intro i a ha
          simp [M',M,g',ha]) i
      simpa [M',M,g',s] using h
    obtain ⟨r,hr⟩ : ∃ r, A r u ≠ s * A r (g j) := by
      by_contra! h
      have he : A.updateCol u (s • fun i => A i (g j)) = A := by
        ext i a
        by_cases ha : a=u
        · subst a
          simpa using (h i).symm
        · simp [Matrix.updateCol_ne ha]
      have hd := det_updateCol_smul A u s (fun i => A i (g j))
      rw [he, det_updateCol_eq_zero (hu j).symm, mul_zero] at hd
      rw [hd,abs_zero] at hdet
      exact (by positivity : (0:ℤ) < 2^n).ne hdet
    have hrf (i : Fin (m+1)) : r ≠ f i := fun e => hr (e ▸ hcopy i)
    let a : Fin (m+2) → Fin n := Fin.lastCases r f
    let b : Fin (m+2) → Fin n := Fin.lastCases u g
    let t (i : Fin (m+2)) : ℤ := if i = Fin.last _ then s else 1
    have ht (i : Fin (m+2)) : Sign (t i) := by
      by_cases hi : i = Fin.last _
      · simpa only [t,hi,if_true] using hs
      · simp [t,hi,Sign]
    let N := resign (A.submatrix a b) (fun _ => 1) t
    have hU' : Uniform N := Uniform.resign (hU.sub a b (append_inj hf hrf) (append_inj hg hu))
      _ _ (fun _ => Or.inl rfl) ht
    have hSN : Signs N := by
      intro i k
      simpa only [N,resign,Matrix.of_apply,one_mul,Matrix.submatrix_apply] using
        sign_prod (ht k) (hA (a i) (b k))
    apply no_extension hk3 hI hML hMR hMdet hSN hU' j
    · intro i k
      simp [N,resign,a,b,t,Fin.castSucc_ne_last,M]
    · intro i
      simp [N,resign,a,b,t,hcopy,M,← mul_assoc s s,sign_sq hs]
    · have he : s * A r u ≠ A r (g j) := by
        intro he
        apply hr
        linear_combination s * he - A r u * sign_sq hs
      have hss := sign_prod hs (hA r u)
      rcases hss with hs₁ | hs₁ <;> rcases hA r (g j) with hs₂ | hs₂ <;>
        simp [N,resign,a,b,t,Fin.castSucc_ne_last,hs₁,hs₂] at he ⊢
  intro k hk f' g' hf' hg'
  exact le_of_not_gt (fun hh => hmin k (by omega) ⟨f',g',hf',hg',hh⟩)

end OMA.Interlace

open Matrix
namespace OMA.Interlace

abbrev Edge5 (i j : Fin 5) : Prop := j = i+1 ∨ i = j+1

lemma edge5_twin : ∀ i j : Fin 5, (∀ k, Edge5 i k ↔ Edge5 j k) → i = j := by decide

lemma edge5_single : ∀ i : Fin 5, Edge5 (i+2) (i+3) ∧ ¬Edge5 i (i+2) ∧ ¬Edge5 i (i+3) := by decide

lemma edge5_nonadj : ∀ i j : Fin 5, ¬Edge5 i j → ∃ k, Edge5 i k ∧ Edge5 j k := by decide

lemma edge5_adj : ∀ i j : Fin 5, Edge5 i j →
    ∃ k l, Edge5 i k ∧ Edge5 j l ∧ ¬Edge5 i l ∧ ¬Edge5 j k ∧ ¬Edge5 k l := by decide

lemma pattern_odd : ∀ p : Fin 5 → Bool,
    (∀ i, p i = true → p (i+1) = false) →
    ¬ (∀ i, p i = true ∨ p (i+1) = true) := by decide

lemma pattern_type : ∀ p : Fin 5 → Bool,
    (∀ i, p i = true → p (i+1) = false) →
    (∃ i, p i = true) → (∀ i, p i = true → ∃ j, j ≠ i ∧ p j = true) →
    ∃ t, ∀ i, p i = true ↔ Edge5 t i := by decide

lemma cycle_classification {α : Type*} [Fintype α] [Nonempty α] (R : α → α → Prop)
    (symm : ∀ {a b}, R a b → R b a) (irrefl : ∀ a, ¬R a a)
    (tri : ∀ {a b c}, R a b → R b c → R a c → False)
    (disjoint : ∀ {a b c d}, R a b → R c d → ¬R a c → ¬R a d → ¬R b c → ¬R b d → False)
    (twins : ∀ {a b}, (∀ x, R a x ↔ R b x) → a = b)
    (many : ∀ a, ∃ b c, b ≠ c ∧ R a b ∧ R a c) :
    ∃ e : Fin 5 ≃ α, ∀ i j, R (e i) (e j) ↔ Edge5 i j := by
  classical
  have symm_not {a b : α} (h : ¬R a b) : ¬R b a := fun hab => h (symm hab)
  have cycle : ∃ w : Fin 5 → α, ∀ i j, R (w i) (w j) ↔ Edge5 i j := by
    by_contra! noCycle
    have comparable (v a b : α) (ha : R v a) (hb : R v b) :
        (∀ x, R a x → R b x) ∨ (∀ x, R b x → R a x) := by
      by_contra! H
      obtain ⟨x,hax,hbx⟩ := H.1
      obtain ⟨y,hby,hay⟩ := H.2
      have hab : ¬R a b := fun h => tri ha h hb
      have hvx : ¬R v x := fun h => tri ha hax h
      have hvy : ¬R v y := fun h => tri hb hby h
      have hxy : R x y := by
        by_contra hh
        exact disjoint hax hby hab hay (symm_not hbx) hh
      obtain ⟨i,j,hij⟩ := noCycle ![v,a,x,y,b]
      fin_cases i <;> fin_cases j <;>
        simp [irrefl, ha, symm ha, hb, symm hb, hab, symm_not hab, hax,
          symm hax, hby, symm hby, hvx, symm_not hvx, hvy, symm_not hvy,
          hxy, symm hxy, hbx, symm_not hbx, hay, symm_not hay] at hij <;> first | exact hij (by decide) | exact (by decide : ¬ Edge5 _ _) hij
    let N (v : α) := Finset.univ.filter (R v)
    have memN {v x : α} : x ∈ N v ↔ R v x := by simp [N]
    obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ (fun x => (N x).card) Finset.univ_nonempty
    have ledeg (a : α) : (N a).card ≤ (N v).card := hv a (Finset.mem_univ _)
    obtain ⟨a, ha, hamin⟩ := Finset.exists_min_image (N v) (fun x => (N x).card) (by
      obtain ⟨b,c,hbc,hvb,hvc⟩ := many v
      exact ⟨b, memN.mpr hvb⟩)
    have hsub {b : α} (hb : R v b) {x : α} (hx : R a x) : R b x := by
      rcases comparable v a b (memN.mp ha) hb with h | h
      · exact h x hx
      · have hba : N b ⊆ N a := fun z hz => memN.mpr (h z (memN.mp hz))
        have he := Finset.eq_of_subset_of_card_le hba (hamin b (memN.mpr hb))
        exact memN.mp (he.symm ▸ memN.mpr hx)
    obtain ⟨b,c,hbc,hab,hac⟩ := many a
    obtain ⟨x,hxa,hxv⟩ : ∃ x, R a x ∧ x ≠ v := by
      by_cases hb : b = v
      · exact ⟨c,hac,fun e => hbc (hb.trans e.symm)⟩
      · exact ⟨b,hab,hb⟩
    have hsub' : N v ⊆ N x := fun y hy => memN.mpr (symm (hsub (memN.mp hy) hxa))
    have hEq := Finset.eq_of_subset_of_card_le hsub' (ledeg x)
    exact hxv (twins fun y => by rw [← memN, ← memN, hEq])
  obtain ⟨w,hw⟩ := cycle
  have hinj : w.Injective := by
    intro i j e
    exact edge5_twin i j (fun k => by rw [← hw i k, ← hw j k, e])
  have hsingle (x : α) (i : Fin 5) (hi : R x (w i)) :
      ∃ j, j ≠ i ∧ R x (w j) := by
    by_contra! h
    obtain ⟨h₁,h₂,h₃⟩ := edge5_single i
    have hn₂ : i+2 ≠ i := (by decide : ∀ i : Fin 5, i+2 ≠ i) i
    have hn₃ : i+3 ≠ i := (by decide : ∀ i : Fin 5, i+3 ≠ i) i
    exact disjoint hi ((hw _ _).mpr h₁) (h _ hn₂) (h _ hn₃) ((hw _ _).not.mpr h₂)
      ((hw _ _).not.mpr h₃)
  have htriangle (x : α) (i : Fin 5) (hi : R x (w i)) : ¬R x (w (i+1)) :=
    fun h => tri hi ((hw _ _).mpr (Or.inl rfl)) h
  have hsome (x : α) : ∃ i, R x (w i) := by
    by_contra! hx
    obtain ⟨y,z,hyz,hxy,hxz⟩ := many x
    let p : Fin 5 → Bool := fun i => decide (R y (w i))
    apply pattern_odd p
    · intro i hi
      exact decide_eq_false (htriangle y i (of_decide_eq_true hi))
    · intro i
      by_contra! hh
      exact disjoint hxy ((hw _ _).mpr (Or.inl rfl)) (hx _) (hx _)
        (fun h => hh.1 (decide_eq_true h)) (fun h => hh.2 (decide_eq_true h))
  have htype (x : α) : ∃ t, ∀ i, R x (w i) ↔ Edge5 t i := by
    let p : Fin 5 → Bool := fun i => decide (R x (w i))
    obtain ⟨t, ht⟩ := pattern_type p
      (fun i hi => decide_eq_false (htriangle x i (of_decide_eq_true hi)))
      (by obtain ⟨j,hj⟩ := hsome x; exact ⟨j,decide_eq_true hj⟩)
      (fun i hi => by
        obtain ⟨j,hji,hj⟩ := hsingle x i (of_decide_eq_true hi)
        exact ⟨j,hji,decide_eq_true hj⟩)
    exact ⟨t, fun i => ⟨fun h => (ht i).mp (decide_eq_true h),
      fun h => of_decide_eq_true ((ht i).mpr h)⟩⟩
  have hadj {x y : α} {i j : Fin 5} (hx : ∀ k, R x (w k) ↔ Edge5 i k)
      (hy : ∀ k, R y (w k) ↔ Edge5 j k) : R x y ↔ Edge5 i j := by
    by_cases hij : Edge5 i j
    · refine iff_of_true ?_ hij
      by_contra hh
      obtain ⟨k,l,hik,hjl,hil,hjk,hkl⟩ := edge5_adj i j hij
      exact disjoint ((hx k).mpr hik) ((hy l).mpr hjl) hh ((hx l).not.mpr hil)
        (symm_not ((hy k).not.mpr hjk)) ((hw k l).not.mpr hkl)
    · refine iff_of_false ?_ hij
      intro hh
      obtain ⟨k,hik,hjk⟩ := edge5_nonadj i j hij
      exact tri hh ((hy k).mpr hjk) ((hx k).mpr hik)
  have hsurj : w.Surjective := by
    intro x
    obtain ⟨i,hi⟩ := htype x
    refine ⟨i, (twins fun y => ?_).symm⟩
    obtain ⟨j,hj⟩ := htype y
    exact (hadj hi hj).trans (hadj (hw i) hj).symm
  exact ⟨Equiv.ofBijective w ⟨hinj,hsurj⟩, hw⟩

end OMA.Interlace

namespace OMA.Interlace
open OMA.S_arxiv_2504_05930 (M₄)

def bil {n : ℕ} (x y : Fin n → F) : F := ∑ j, x j * y j

lemma bil_symm {n : ℕ} (x y : Fin n → F) : bil x y = bil y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma bil_add {n : ℕ} (a b c d : Fin n → F) :
    bil (a+b) (c+d) = bil a c + bil a d + bil b c + bil b d := by
  simp only [bil, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring

def cube {n : ℕ} (x y z : Fin n → F) : F := ∑ j, x j * y j * z j

lemma cube_cycle {n : ℕ} (x y z : Fin n → F) : cube y z x = cube x y z := by
  apply Finset.sum_congr rfl
  intro j _
  ring

def Pattern {n : ℕ} (x y z : Fin n → F) (a b c : F) :=
  ∃ j, x j = a ∧ y j = b ∧ z j = c

lemma some_term {n : ℕ} {v : Fin n → F} (h : ∑ j, v j ≠ 0) : ∃ j, v j ≠ 0 := by
  by_contra! hh
  exact h (by simp [hh])

lemma parity_pair {n : ℕ} {x y z : Fin n → F}
    (hxy : bil x y = 1) (ht : cube x y z = 0) : Pattern x y z 1 1 0 := by
  have hs : (∑ j, x j * y j * (1-z j)) = 1 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    change bil x y - cube x y z = 1
    rw [hxy,ht,sub_zero]
  obtain ⟨j,hj⟩ := some_term (hs.symm ▸ (by decide : (1 : F) ≠ 0))
  refine ⟨j,?_⟩
  rcases f_cases (x j) with h₁ | h₁ <;> rcases f_cases (y j) with h₂ | h₂ <;>
    rcases f_cases (z j) with h₃ | h₃ <;> simp [h₁,h₂,h₃] at hj ⊢

lemma parity_single {n : ℕ} {x y z : Fin n → F} (hx : ∑ j, x j = 0)
    (hxy : bil x y = 1) (hxz : bil x z = 1) (ht : cube x y z = 1) :
    Pattern x y z 1 0 0 := by
  have e : (∑ j, x j * (1-y j) * (1-z j)) =
      (∑ j, x j) - bil x y - bil x z + cube x y z := by
    simp only [bil,cube,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hx,hxy,hxz,ht,show (0 : F)-1-1+1 = 1 by decide] at e
  obtain ⟨j,hj⟩ := some_term (e.symm ▸ (by decide : (1 : F) ≠ 0))
  refine ⟨j,?_⟩
  rcases f_cases (x j) with h₁ | h₁ <;> rcases f_cases (y j) with h₂ | h₂ <;>
    rcases f_cases (z j) with h₃ | h₃ <;> simp [h₁,h₂,h₃] at hj ⊢

lemma parity_four {n : ℕ} {x y z : Fin n → F}
    (hx : ∑ j, x j = 0) (hy : ∑ j, y j = 0) (hz : ∑ j, z j = 0)
    (hxy : bil x y = 1) (hxz : bil x z = 1) (hyz : bil y z = 1)
    (hzero : Pattern x y z 0 0 0) :
    ∃ w, Pattern x y z w w w ∧ Pattern x y z (w+1) (w+1) w ∧
      Pattern x y z (w+1) w (w+1) ∧ Pattern x y z w (w+1) (w+1) := by
  have hyx : bil y x = 1 := (bil_symm _ _).trans hxy
  have hzx : bil z x = 1 := (bil_symm _ _).trans hxz
  have hzy : bil z y = 1 := (bil_symm _ _).trans hyz
  have hcy := cube_cycle x y z
  have hcz := (cube_cycle y z x).trans hcy
  rcases f_cases (cube x y z) with ht | ht
  · obtain ⟨a,ha₁,ha₂,ha₃⟩ := parity_pair hxy ht
    obtain ⟨b,hb₁,hb₂,hb₃⟩ := parity_pair hyz (hcy.trans ht)
    obtain ⟨c,hc₁,hc₂,hc₃⟩ := parity_pair hzx (hcz.trans ht)
    exact ⟨0,hzero,⟨a,ha₁,ha₂,ha₃⟩,⟨c,hc₂,hc₃,hc₁⟩,⟨b,hb₃,hb₁,hb₂⟩⟩
  · obtain ⟨j,hj⟩ := some_term (ht.symm ▸ (by decide : (1 : F) ≠ 0))
    have h111 : Pattern x y z 1 1 1 := by
      refine ⟨j,?_⟩
      rcases f_cases (x j) with h₁ | h₁ <;> rcases f_cases (y j) with h₂ | h₂ <;>
        rcases f_cases (z j) with h₃ | h₃ <;> simp [h₁,h₂,h₃] at hj ⊢
    obtain ⟨a,ha₁,ha₂,ha₃⟩ := parity_single hx hxy hxz ht
    obtain ⟨b,hb₁,hb₂,hb₃⟩ := parity_single hy hyz hyx (hcy.trans ht)
    obtain ⟨c,hc₁,hc₂,hc₃⟩ := parity_single hz hzx hzy (hcz.trans ht)
    exact ⟨1,h111,⟨c,hc₂,hc₃,hc₁⟩,⟨b,hb₃,hb₁,hb₂⟩,⟨a,ha₁,ha₂,ha₃⟩⟩

lemma det_inj {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {f : Fin k → Fin m} {g : Fin k → Fin n} (h : (A.submatrix f g).det ≠ 0) :
    f.Injective ∧ g.Injective := by
  constructor
  · intro i j hij
    by_contra hne
    exact h (det_zero_of_row_eq hne (funext fun _ => congrArg (fun t => A t _) hij))
  · intro i j hij
    by_contra hne
    exact h (det_zero_of_column_eq hne (fun _ => congrArg (fun t => A _ t) hij))

lemma sign4 : Signs M₄ := by
  intro i j
  fin_cases i <;> fin_cases j <;> unfold Sign <;> decide

lemma det4 : M₄.det = 16 := by
  rw [det_succ_row_zero]
  simp only [Fin.sum_univ_succ, det_fin_three]
  decide

lemma quad_forbidden {n : ℕ} (hn : 4 < n) {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : Signs A) (hp : ProperSmall A) (r a b c j₀ : Fin n)
    (hcol : ∀ i, A i j₀ = 1)
    (hx : ∑ j, bit (A a j * A r j) = 0) (hy : ∑ j, bit (A b j * A r j) = 0)
    (hz : ∑ j, bit (A c j * A r j) = 0)
    (hxy : bil (fun j => bit (A a j * A r j)) (fun j => bit (A b j * A r j)) = 1)
    (hxz : bil (fun j => bit (A a j * A r j)) (fun j => bit (A c j * A r j)) = 1)
    (hyz : bil (fun j => bit (A b j * A r j)) (fun j => bit (A c j * A r j)) = 1) : False := by
  let x j := bit (A a j * A r j)
  let y j := bit (A b j * A r j)
  let z j := bit (A c j * A r j)
  have h0 : Pattern x y z 0 0 0 := by refine ⟨j₀,?_⟩; simp [x,y,z,hcol,show bit 1 = 0 by decide]
  obtain ⟨w, ⟨j₁, x₁,y₁,z₁⟩, ⟨j₂,x₂,y₂,z₂⟩, ⟨j₃,x₃,y₃,z₃⟩, ⟨j₄,x₄,y₄,z₄⟩⟩ :=
    parity_four hx hy hz hxy hxz hyz h0
  let f : Fin 4 → Fin n := ![r,a,b,c]
  let g : Fin 4 → Fin n := ![j₁,j₂,j₃,j₄]
  let s (i : Fin 4) : ℤ := if i = 0 ∨ w = 0 then 1 else -1
  have hs : ∀ i, Sign (s i) := by intro i; unfold s; split <;> simp [Sign]
  let t (j : Fin 4) := A r (g j)
  have ht : ∀ j, Sign (t j) := fun j => hA r (g j)
  have e : resign (A.submatrix f g) (fun _ => 1) t =
      resign M₄ s (fun _ => 1) := by
    ext i j
    apply bit_inj
    · exact sign_prod (sign_prod (Or.inl rfl) (ht j)) (hA (f i) (g j))
    · exact sign_prod (sign_prod (hs i) (Or.inl rfl)) (sign4 i j)
    change bit (1 * t j * A (f i) (g j)) = bit (s i * 1 * M₄ i j)
    rw [one_mul,mul_one,mul_comm (t j),bit_mul (hs i) (sign4 i j)]
    have bit0 : bit 1 = 0 := by decide
    have bit1 : bit (-1) = 1 := by decide
    have oneone : (1 : F) + 1 = 0 := by decide
    change bit (A a j₁ * A r j₁) = w at x₁
    change bit (A b j₁ * A r j₁) = w at y₁
    change bit (A c j₁ * A r j₁) = w at z₁
    change bit (A a j₂ * A r j₂) = w+1 at x₂
    change bit (A b j₂ * A r j₂) = w+1 at y₂
    change bit (A c j₂ * A r j₂) = w at z₂
    change bit (A a j₃ * A r j₃) = w+1 at x₃
    change bit (A b j₃ * A r j₃) = w at y₃
    change bit (A c j₃ * A r j₃) = w+1 at z₃
    change bit (A a j₄ * A r j₄) = w at x₄
    change bit (A b j₄ * A r j₄) = w+1 at y₄
    change bit (A c j₄ * A r j₄) = w+1 at z₄
    rcases f_cases w with hw | hw <;> fin_cases i <;> fin_cases j <;>
      simp [s,t,f,g,M₄,bit0,bit1,oneone,hw,fun p => sign_sq (hA r p),
        x₁,y₁,z₁,x₂,y₂,z₂,x₃,y₃,z₃,x₄,y₄,z₄]
  have hv := abs_resign (A.submatrix f g) (fun _ => 1) t (fun _ => Or.inl rfl) ht
  change |(resign (A.submatrix f g) (fun _ => 1) t).det| = _ at hv
  rw [e] at hv
  have hv' := abs_resign M₄ s (fun _ => 1) hs (fun _ => Or.inl rfl)
  change |(resign M₄ s (fun _ => 1)).det| = _ at hv'
  have habs := hv.symm.trans hv'
  rw [det4] at habs
  have hi := det_inj (abs_ne_zero.mp (by rw [habs]; norm_num))
  have h := hp hn f g hi.1 hi.2
  rw [habs] at h
  norm_num [scale] at h

end OMA.Interlace

namespace OMA.Interlace

def core {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => digit (A i.succ j.succ)

lemma core_mul {m : ℕ} {A C : Matrix (Fin (m+1)) (Fin (m+1)) ℤ}
    (hA : Signs A) (hr : ∀ j, A 0 j = 1) (hc : ∀ i, A i 0 = 1)
    (h : A*C = (4 : ℤ) • 1) :
    core A * C.submatrix Fin.succ Fin.succ = (-2 : ℤ) • 1 := by
  ext i j
  have ha := congrArg (fun M : Matrix (Fin (m+1)) (Fin (m+1)) ℤ => M i.succ j.succ) h
  have h0 := congrArg (fun M : Matrix (Fin (m+1)) (Fin (m+1)) ℤ => M 0 j.succ) h
  rw [mul_apply, Fin.sum_univ_succ, smul_one_entry] at ha h0
  simp only [hr,hc,one_mul,Fin.succ_inj,(Fin.succ_ne_zero j).symm,if_false] at ha h0
  rw [mul_apply, smul_one_entry]
  have hsum : (∑ k : Fin m, A i.succ k.succ * C k.succ j.succ) =
      (∑ k : Fin m, C k.succ j.succ) -
      2 * ∑ k : Fin m, core A i k * (C.submatrix Fin.succ Fin.succ) k j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hd := digit_spec (hA i.succ k.succ)
    change A i.succ k.succ * C k.succ j.succ =
      C k.succ j.succ - 2 * (digit (A i.succ k.succ) * C k.succ j.succ)
    linear_combination -(C k.succ j.succ) * hd
  rw [hsum] at ha
  by_cases e : i = j <;> simp [e] at ha ⊢ <;> omega

lemma mul_core {m : ℕ} {A C : Matrix (Fin (m+1)) (Fin (m+1)) ℤ}
    (hA : Signs A) (hr : ∀ j, A 0 j = 1) (hc : ∀ i, A i 0 = 1)
    (h : C*A = (4 : ℤ) • 1) :
    C.submatrix Fin.succ Fin.succ * core A = (-2 : ℤ) • 1 := by
  have e := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_one] at e
  have hh := core_mul (A := Aᵀ) (C := Cᵀ) (fun i j => hA j i) hc hr e
  have ht := congrArg Matrix.transpose hh
  rw [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_one] at ht
  exact ht

lemma kernel_constant {m : ℕ} {B D : Matrix (Fin m) (Fin m) ℤ}
    (hD : Signs D) (hDB : D*B = (-2 : ℤ) • 1) (v : Fin m → F)
    (hv : ∀ i, ∑ j, (B i j : F) * v j = 0) : ∀ i j, v i = v j := by
  let x (i : Fin m) : ℤ := if v i = 0 then 0 else 1
  have hx (i : Fin m) : (x i : F) = v i := by
    rcases f_cases (v i) with h | h <;> simp [x,h]
  have hz (i : Fin m) : (2 : ℤ) ∣ (B *ᵥ x) i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    rw [mulVec, dotProduct, Int.cast_sum]
    simpa only [Int.cast_mul, hx] using hv i
  choose y hy using hz
  have heq : B *ᵥ x = (2 : ℤ) • y := funext hy
  have he := congrArg (fun w => D *ᵥ w) heq
  rw [mulVec_mulVec, hDB, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul] at he
  have hsum (i : Fin m) : v i = ∑ k, (y k : F) := by
    have hi := congrFun he i
    change (-2) * x i = 2 * ∑ k, D i k * y k at hi
    have hh : x i + (∑ k, D i k * y k) = 0 := by omega
    have hf := congrArg (fun z : ℤ => (z : F)) hh
    simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, hx, sign_cast (hD i _),
      one_mul, Int.cast_zero] at hf
    exact add_left_cancel (b := v i) (a := ∑ k, (y k : F)) (c := ∑ k, (y k : F))
      (by rw [add_comm, hf, f_add_self])
  intro i j
  exact (hsum i).trans (hsum j).symm

lemma even_order_cast {m : ℕ} (hm : 1 ≤ m)
    {A C : Matrix (Fin (m+1)) (Fin (m+1)) ℤ}
    (hA : Signs A) (hC : Signs C) (h : A*C = (4 : ℤ) • 1) :
    (m : F) = 1 := by
  let p : Fin (m+1) := ⟨1, by omega⟩
  have hp : p ≠ 0 := by intro e; have := congrArg Fin.val e; simp [p] at this
  have he := congrArg (fun M : Matrix (Fin (m+1)) (Fin (m+1)) ℤ => M p 0) h
  rw [mul_apply, smul_one_entry, if_neg hp] at he
  have hcast := congrArg (fun z : ℤ => (z : F)) he
  have hsz : ((m+1 : ℕ) : F) = 0 := by
    simpa only [Int.cast_sum, Int.cast_mul, sign_cast (hA p _), sign_cast (hC _ 0),
      one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one, Int.cast_zero] using hcast
  rw [Nat.cast_succ] at hsz
  exact add_right_cancel (hsz.trans (f_add_self (1 : F)).symm)

def gram {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) (i j : Fin m) : F :=
  bil (fun k => bit (A i.succ k)) (fun k => bit (A j.succ k))

lemma core_graph {m : ℕ} (hm : 4 ≤ m)
    {A C : Matrix (Fin (m+1)) (Fin (m+1)) ℤ}
    (hA : Signs A) (hC : Signs C) (hL : A*C = (4 : ℤ) • 1) (hR : C*A = (4 : ℤ) • 1)
    (hrow : ∀ j, A 0 j = 1) (hcol : ∀ i, A i 0 = 1)
    (hp : ProperSmall A) (hdet : A.det ≠ 0) :
    ∃ e : Fin 5 ≃ Fin m, ∀ i j, gram A (e i) (e j) = 1 ↔ Edge5 i j := by
  classical
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let B := core A
  let D := C.submatrix Fin.succ Fin.succ
  let x (i : Fin m) (j : Fin m) : F := B i j
  let G := gram A
  have hG (i j : Fin m) : G i j = bil (x i) (x j) := by
    simp [G,gram,bil,Fin.sum_univ_succ,hcol,show bit 1 = 0 by decide]
    rfl
  have hsym (i j : Fin m) : G i j = G j i := by rw [hG,hG,bil_symm]
  have hxe (i : Fin m) : ∑ k, x i k = 0 := by
    have he := row_even hA hC hL 0 i.succ
    rw [Fin.sum_univ_succ] at he
    change (∑ k : Fin m, bit (A i.succ k.succ)) = 0
    simpa only [hrow,hcol,mul_one,show bit 1 = 0 by decide,zero_add] using he
  have hxc (j : Fin m) : ∑ i, x i j = 0 := by
    have ht := congrArg Matrix.transpose hR
    rw [Matrix.transpose_mul,Matrix.transpose_smul,Matrix.transpose_one] at ht
    have he := row_even (A := Aᵀ) (C := Cᵀ) (fun i j => hA j i) (fun i j => hC j i) ht 0 j.succ
    rw [Fin.sum_univ_succ] at he
    change (∑ k : Fin m, bit (A k.succ j.succ)) = 0
    simpa only [transpose_apply,hcol,hrow,mul_one,show bit 1 = 0 by decide,zero_add] using he
  have hdiag (i : Fin m) : G i i = 0 := by
    simpa only [hG,bil,f_sq] using hxe i
  have hGsum (i : Fin m) : ∑ j, G i j = 0 := by
    simp only [hG,bil]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hxc,mul_zero,Finset.sum_const_zero]
  have hDB : D*B = (-2 : ℤ) • 1 := mul_core hA hrow hcol hR
  have hodd := even_order_cast (by omega) hA hC hL
  have kernel_even (w : Fin m → F) (hw : ∑ j, w j = 0)
      (hker : ∀ i, ∑ j, x i j * w j = 0) (i : Fin m) : w i = 0 := by
    have hconst := kernel_constant (fun a b => hC a.succ b.succ) hDB w hker
    have he : (∑ j, w j) = w i := by
      calc
        (∑ j, w j) = ∑ _ : Fin m, w i := Finset.sum_congr rfl (fun j _ => hconst j i)
        _ = w i := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hodd,one_mul]
    exact he.symm.trans hw
  have row_eq (i j : Fin m) (hh : ∀ k, x i k = x j k) : i = j := by
    by_contra hn
    apply hdet
    apply det_zero_of_row_eq (show i.succ ≠ j.succ from fun e => hn (Fin.succ_inj.mp e))
    funext k
    refine Fin.cases (by rw [hcol,hcol]) (fun a => ?_) k
    exact bit_inj (hA i.succ a.succ) (hA j.succ a.succ) (hh a)
  have twins {i j : Fin m} (h : ∀ k, G i k = G j k) : i = j := by
    apply row_eq i j
    intro k
    have e := kernel_even (x i + x j) (by simp [Finset.sum_add_distrib,hxe]) (fun a => by
      simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
      change bil (x a) (x i) + bil (x a) (x j) = 0
      rw [← hG,← hG,hsym a i,hsym a j,h a,f_add_self]) k
    change x i k + x j k = 0 at e
    exact add_right_cancel (e.trans (f_add_self (x j k)).symm)
  have nonisolated (i : Fin m) : ∃ j, G i j = 1 := by
    by_contra! h
    have hz (j : Fin m) : G i j = 0 := (f_cases (G i j)).resolve_right (h j)
    have he (a : Fin m) : ∑ j, x a j * x i j = 0 :=
      (hG a i).symm.trans ((hsym a i).trans (hz a))
    have hh := kernel_even (x i) (hxe i) he
    have hre : A i.succ = A 0 := by
      funext j
      refine Fin.cases (by simp [hrow,hcol]) (fun k => ?_) j
      apply bit_inj (hA _ _) (hA _ _)
      rw [hrow]
      exact hh k
    exact hdet (det_zero_of_row_eq (Fin.succ_ne_zero _) hre)
  let R (i j : Fin m) := G i j = 1
  have noedge {i j : Fin m} (h : ¬R i j) : G i j = 0 := (f_cases _).resolve_right h
  have symm {i j : Fin m} (h : R i j) : R j i := (hsym j i).trans h
  have irrefl (i : Fin m) : ¬R i i := by change G i i ≠ 1; rw [hdiag]; decide
  have many (i : Fin m) : ∃ b c, b ≠ c ∧ R i b ∧ R i c := by
    obtain ⟨b,hb⟩ := nonisolated i
    suffices ∃ c, c ≠ b ∧ R i c by
      obtain ⟨c,hbc,hc⟩ := this
      exact ⟨b,c,hbc.symm,hb,hc⟩
    by_contra! H
    have he : (∑ j, G i j) = 1 := by
      rw [Finset.sum_eq_single b, hb]
      · intro j _ hj
        exact noedge (H j hj)
      · simp
    rw [hGsum] at he
    exact (by decide : (0 : F) ≠ 1) he
  have tri {i j k : Fin m} (hij : R i j) (hjk : R j k) (hik : R i k) : False := by
    apply quad_forbidden (by omega) hA hp 0 i.succ j.succ k.succ 0 hcol
      (row_even hA hC hL _ _) (row_even hA hC hL _ _) (row_even hA hC hL _ _)
    · change gram A i j = 1 at hij
      simpa only [gram,hrow,mul_one] using hij
    · change gram A i k = 1 at hik
      simpa only [gram,hrow,mul_one] using hik
    · change gram A j k = 1 at hjk
      simpa only [gram,hrow,mul_one] using hjk
  have disjoint {a b c d : Fin m} (ab : R a b) (cd : R c d)
      (ac : ¬R a c) (ad : ¬R a d) (bc : ¬R b c) (bd : ¬R b d) : False := by
    have e (i j : Fin m) :
        bil (fun k => bit (A i.succ k * A a.succ k))
            (fun k => bit (A j.succ k * A a.succ k)) =
        G i j + G i a + G a j + G a a := by
      simp_rw [bit_mul (hA _ _) (hA _ _)]
      exact bil_add _ _ _ _
    apply quad_forbidden (by omega) hA hp a.succ b.succ c.succ d.succ 0 hcol
      (row_even hA hC hL _ _) (row_even hA hC hL _ _) (row_even hA hC hL _ _)
    · rw [e, noedge bc, hsym b a, ab, noedge ac, hdiag]; decide
    · rw [e, noedge bd, hsym b a, ab, noedge ad, hdiag]; decide
    · rw [e, cd, hsym c a, noedge ac, noedge ad, hdiag]; decide
  exact cycle_classification R symm irrefl tri disjoint
    (fun h => twins (fun k => by
      rcases f_cases (G _ k) with hk | hk
      · exact hk.trans (noedge (fun w => (by decide : (0 : F) ≠ 1) (hk.symm.trans ((h k).mpr w)))).symm
      · exact hk.trans ((h k).mp hk).symm)) many

end OMA.Interlace

namespace OMA.Interlace

open S_arxiv_2504_05930

private lemma abs_le_of_mem_sign {x : ℤ} (h : x ∈ Set.range (SignType.cast : SignType → ℤ)) :
    |x| ≤ 1 := by
  obtain ⟨s, rfl⟩ := h
  cases s <;> decide

private lemma mem_sign_of_abs_le {x : ℤ} (h : |x| ≤ 1) :
    x ∈ Set.range (SignType.cast : SignType → ℤ) := by
  rcases abs_le_or_sign h with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨-1, rfl⟩

private lemma ineq_det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (h : 1 < |A.det|) :
    A.det ≠ 0 := abs_ne_zero.mp (by omega)

lemma interlace_signs {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (h : IsTEInterlace A) (hd : A.det ≠ 0) : Signs A := by
  classical
  intro i j
  rcases h.1.1 i j with hz | hs
  · exfalso
    obtain ⟨k,hk⟩ : ∃ k, A k j ≠ 0 := by
      by_contra! H
      exact hd (det_eq_zero_of_column_eq_zero j H)
    obtain ⟨l,hl⟩ : ∃ l, A i l ≠ 0 := by
      by_contra! H
      exact hd (det_eq_zero_of_row_eq_zero i H)
    have hik : i ≠ k := fun e => hk (e ▸ hz)
    have hsign (i j : Fin n) (hn : A i j ≠ 0) : Sign (A i j) := (h.1.1 i j).resolve_left hn
    let B := A.submatrix ![i,k] id
    have hB : IsTELace B := h.2.2 i k hik
    let g : Fin 2 → Fin n := ![l,j]
    have hv : |(B.submatrix id g).det| = 1 := by
      rw [det_fin_two]
      change |A i l * A k j - A i j * A k l| = 1
      simp [hz, abs_mul, (sign_iff_abs _).mp (hsign i l hl), (sign_iff_abs _).mp (hsign k j hk)]
    have hv' : (B.submatrix id g).det ≠ 0 := abs_ne_zero.mp (by rw [hv]; decide)
    have hEq := hB.1.2.2 2 id Function.injective_id (by simpa using hB.1.2.1)
    apply hB.2.1
    refine ⟨hB.1.1, hB.1.2.1, fun m f q hf hq => mem_sign_of_abs_le ?_⟩
    have hm : m ≤ 2 := by simpa using Fintype.card_le_of_injective f hf
    interval_cases m
    · simp
    · rw [det_fin_one]
      change |B (f 0) (q 0)| ≤ 1
      rcases hB.1.1 (f 0) (q 0) with he | he | he <;> rw [he] <;> decide
    · let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
      change |((B.submatrix id q).submatrix e (Equiv.refl _)).det| ≤ 1
      rw [abs_sub_equiv]
      by_cases hn : (B.submatrix id q).det = 0
      · simp [hn]
      · have hu := hEq.2 q g hq (det_inj hv').2 hn hv'
        change |(B.submatrix id q).det| = |(B.submatrix id g).det| at hu
        rw [hu,hv]
  · exact hs

private lemma sub_rows_independent {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (h : RowsLinIndep A) {f : Fin k → Fin m} (hf : f.Injective) :
    RowsLinIndep (A.submatrix f id) := h.comp f hf

lemma interlace_uniform {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (h : IsTEInterlace A) : Uniform A :=
  fun {k} f g g' hf hg hg' hn hn' =>
    (h.1.2.2 k f hf (sub_rows_independent h.1.2.1 hf)).2 g g' hg hg' hn hn'

private lemma te_of_uniform {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} (h : Uniform A) :
    IsTotallyEquimodular A :=
  fun k f hf hl => ⟨hl, fun g g' hg hg' => h f g g' hf hg hg'⟩

private lemma rows_independent_of_det {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (h : A.det ≠ 0) : RowsLinIndep A := by
  apply linearIndependent_rows_of_det_ne_zero (A := A.map (Int.castRingHom ℚ))
  change ((Int.castRingHom ℚ).mapMatrix A).det ≠ 0
  rw [← RingHom.map_det]
  change (A.det : ℚ) ≠ 0
  exact_mod_cast h

private lemma tu_single_row {n : ℕ} {B : Matrix (Fin 1) (Fin n) ℤ}
    (hB : Signs B) : B.IsTotallyUnimodular := by
  intro k f g hf hg
  have hk : k ≤ 1 := by simpa using Fintype.card_le_of_injective f hf
  apply mem_sign_of_abs_le
  interval_cases k
  · simp
  · rw [det_fin_one]
    exact le_of_eq ((sign_iff_abs _).mp (hB (f 0) (g 0)))

private lemma not_tu_pair_of_det {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : Signs A) (hdet : A.det ≠ 0) {i j : Fin n} (hij : i ≠ j) :
    ¬ (A.submatrix ![i,j] id).IsTotallyUnimodular := by
  intro htu
  have hz (c : Fin n) : A i i * A j c - A i c * A j i = 0 := by
    let B := (A.submatrix ![i,j] id).submatrix id ![i,c]
    have hb : |B.det| ≤ 1 := abs_le_of_mem_sign ((isTotallyUnimodular_iff _).mp htu 2 id ![i,c])
    obtain ⟨z,hz⟩ := sign_det_dvd (A := B) (fun p q => hA _ _)
    have hzero : B.det = 0 := by
      have hb := abs_le.mp hb
      change B.det = 2 * z at hz
      omega
    rw [det_fin_two] at hzero
    exact hzero
  let t := A j i * A i i
  have he : A.updateRow j (t • A i) = A := by
    ext p q
    by_cases hp : p = j
    · subst p
      rw [updateRow_self]
      change t * A i q = A j q
      dsimp [t]
      linear_combination -A i i * hz q + A j q * sign_sq (hA i i)
    · simp [updateRow_ne hp]
  have hh := det_updateRow_smul A j t (A i)
  rw [he,det_updateRow_eq_zero hij,mul_zero] at hh
  exact hdet hh

lemma interlace_of_sign_uniform {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : Signs A) (hU : Uniform A) (hD : 1 < |A.det|) : IsTEInterlace A := by
  classical
  have hd := ineq_det_ne_zero hD
  have hli := rows_independent_of_det hd
  refine ⟨⟨fun i j => Or.inr (hA i j), hli, te_of_uniform hU⟩, ?_, ?_⟩
  · intro h
    exact (not_le_of_gt hD) (abs_le_of_mem_sign (h.2.2 n id id Function.injective_id Function.injective_id))
  · intro i j hij
    let f : Fin 2 → Fin n := ![i,j]
    have hs : Signs (A.submatrix f id) := fun p q => hA (f p) q
    have hlin := sub_rows_independent hli (pair_inj hij)
    refine ⟨⟨fun p q => Or.inr (hs p q), hlin, te_of_uniform
      (hU.sub f id (pair_inj hij) Function.injective_id)⟩, ?_, ?_⟩
    · exact fun h => not_tu_pair_of_det hA hd hij h.2.2
    · intro k g hg hk hlt
      have he : k = 1 := by omega
      subst k
      exact ⟨fun p q => Or.inr (hs (g p) q), sub_rows_independent hlin hg,
        tu_single_row fun p q => hs (g p) q⟩

end OMA.Interlace

namespace OMA.Interlace

open S_arxiv_2504_05930

lemma sign6 : Signs M₆ := by
  intro i j
  fin_cases i <;> fin_cases j <;> unfold Sign <;> decide

private def invRows : Fin 6 → Fin 6 := ![0,1,3,5,2,4]
private def invCols : Fin 6 → Fin 6 := ![0,5,2,4,1,3]
private def invRowSigns : Fin 6 → ℤ := ![1,-1,-1,-1,-1,-1]
private def invColSigns : Fin 6 → ℤ := ![-1,1,1,1,1,1]

private def inv6 : Matrix (Fin 6) (Fin 6) ℤ :=
  resign (M₆.submatrix invRows invCols) invRowSigns invColSigns

private lemma invRowSigns_valid (i : Fin 6) : Sign (invRowSigns i) := by
  fin_cases i <;> unfold Sign <;> decide

private lemma invColSigns_valid (j : Fin 6) : Sign (invColSigns j) := by
  fin_cases j <;> unfold Sign <;> decide

private lemma sign_inv6 : Signs inv6 :=
  fun i j => sign_prod (sign_prod (invRowSigns_valid i) (invColSigns_valid j))
    (sign6 (invRows i) (invCols j))

private lemma inv6_mul : inv6 * M₆ = (4 : ℤ) • 1 := Matrix.ext (by decide)

private lemma inv6_det_eq : |inv6.det| = |M₆.det| := by
  have hr : invRows.Bijective := by unfold Function.Bijective Function.Injective Function.Surjective; decide
  have hc : invCols.Bijective := by unfold Function.Bijective Function.Injective Function.Surjective; decide
  calc
    |inv6.det| = |(M₆.submatrix invRows invCols).det| :=
      abs_resign _ _ _ invRowSigns_valid invColSigns_valid
    _ = |M₆.det| := abs_sub_equiv _ (Equiv.ofBijective _ hr) (Equiv.ofBijective _ hc)

private lemma abs_det6 : |M₆.det| = 64 := by
  have h := congrArg (fun A : Matrix (Fin 6) (Fin 6) ℤ => |A.det|) inv6_mul
  simp only [det_mul, abs_mul, inv6_det_eq, det_smul, det_one, mul_one, Fintype.card_fin] at h
  exact (mul_self_inj (abs_nonneg M₆.det) (by decide : (0 : ℤ) ≤ 64)).mp h

private lemma sign_three_bound {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Signs A) :
    |A.det| ≤ scale 3 := by
  have h (i j k : Fin 3) : -1 ≤ A 0 i * A 1 j * A 2 k ∧ A 0 i * A 1 j * A 2 k ≤ 1 :=
    abs_le.mp (le_of_eq ((sign_iff_abs _).mp (sign_prod (sign_prod (hA 0 i) (hA 1 j)) (hA 2 k))))
  have hbd : |A.det| ≤ 6 := by
    rw [abs_le,det_fin_three]
    have := h 0 1 2
    have := h 0 2 1
    have := h 1 0 2
    have := h 1 2 0
    have := h 2 0 1
    have := h 2 1 0
    omega
  obtain ⟨q,hq⟩ := sign_det_dvd hA
  change A.det = 4 * q at hq
  change |A.det| ≤ 4
  rw [abs_le] at hbd ⊢
  omega

private lemma proper_small6 : ProperSmall M₆ := by
  classical
  have hi := inv6_det_eq.trans abs_det6
  intro k hk f g hf hg
  have hs : Signs (M₆.submatrix f g) := fun i j => sign6 (f i) (g j)
  by_cases h : k ≤ 2
  · exact small_sign hs h
  interval_cases k
  · exact sign_three_bound hs
  · obtain ⟨p,q,he⟩ := abs_complement inv6_mul g f hg hf
    have hb := small_sign (A := inv6.submatrix p q) (fun i j => sign_inv6 (p i) (q j)) (by decide)
    rw [hi] at he
    change 64 * |(M₆.submatrix f g).det| = 256 * |(inv6.submatrix p q).det| at he
    change |(inv6.submatrix p q).det| ≤ 2 at hb
    change |(M₆.submatrix f g).det| ≤ 8
    omega
  · obtain ⟨p,q,he⟩ := abs_complement inv6_mul g f hg hf
    have hb := small_sign (A := inv6.submatrix p q) (fun i j => sign_inv6 (p i) (q j)) (by decide)
    rw [hi] at he
    change 64 * |(M₆.submatrix f g).det| = 1024 * |(inv6.submatrix p q).det| at he
    change |(inv6.submatrix p q).det| ≤ 1 at hb
    change |(M₆.submatrix f g).det| ≤ 16
    omega

lemma Uniform.of_proper_small {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : Signs A) (hp : ProperSmall A) : Uniform A := by
  classical
  intro k f g g' hf hg hg' hn hn'
  have hk : k ≤ n := by simpa using Fintype.card_le_of_injective f hf
  rcases lt_or_eq_of_le hk with hk | rfl
  · have aux (p : Fin k → Fin n) (hp' : p.Injective) (hz : (A.submatrix f p).det ≠ 0) :
        |(A.submatrix f p).det| = scale k := by
      obtain ⟨q,hq⟩ := sign_det_dvd (A := A.submatrix f p) (fun i j => hA (f i) (p j))
      have hlt := hp hk f p hf hp'
      have hq₁ : 1 ≤ |q| := by
        have hpos : 0 < |q| := abs_pos.mpr (fun he => hz (by rw [hq, he, mul_zero]))
        omega
      rw [hq, abs_mul, abs_of_pos (scale_pos k)] at hlt ⊢
      exact le_antisymm hlt (le_mul_of_one_le_right (scale_pos k).le hq₁)
    exact (aux g hg hn).trans (aux g' hg' hn').symm
  · let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    let d := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
    let d' := Equiv.ofBijective g' (Finite.injective_iff_bijective.mp hg')
    exact (abs_sub_equiv A e d).trans (abs_sub_equiv A e d').symm

lemma equivalent_to_m6_data {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (h : IsEquivalent M₆ A) :
    Signs A ∧ Uniform A ∧ |A.det| = 2 ^ n := by
  obtain ⟨f,g,s,t,hs,ht,hA⟩ := h
  have he : A = resign (M₆.submatrix f g) s t := Matrix.ext hA
  have hn : n = 6 := by simpa using Fintype.card_congr f
  rw [he]
  refine ⟨fun i j => sign_prod (sign_prod (hs i) (ht j)) (sign6 (f i) (g j)), ?_, ?_⟩
  · have hu : Uniform M₆ := Uniform.of_proper_small sign6 proper_small6
    intro k
    exact Uniform.resign (Uniform.sub hu f g f.injective g.injective) s t hs ht (k := k)
  · change |(Matrix.of fun i j => s i * t j * (M₆.submatrix f g) i j).det| = 2 ^ n
    rw [abs_resign _ _ _ hs ht, abs_sub_equiv _ _ _, abs_det6, hn]
    decide

end OMA.Interlace

namespace OMA.Interlace

open S_arxiv_2504_05930

private def pairBit (a b j : Fin 6) : F :=
  (if j = a then 1 else 0) + (if j = b then 1 else 0)

private lemma pairBit_one {a b j : Fin 6} (h : a ≠ b) :
    pairBit a b j = 1 ↔ j = a ∨ j = b := by
  by_cases h₁ : j = a <;> by_cases h₂ : j = b <;> simp_all [pairBit]

private lemma bil_pairBit (a b : Fin 6) (v : Fin 6 → F) :
    bil (pairBit a b) v = v a + v b := by
  simp [bil, pairBit, add_mul, Finset.sum_add_distrib, ite_mul]

set_option maxRecDepth 4096 in
private lemma pairize : ∀ v : Fin 6 → F, v 0 = 0 → (∑ j, v j) = 0 →
    (∃ j, v j = 1) → ∃ (t : F) (a b : Fin 6), a ≠ b ∧ ∀ j, v j + t = pairBit a b j := by
  decide

private lemma pairBit_overlap {a b : Fin 6} {v : Fin 6 → F}
    (hab : a ≠ b) (h : bil (pairBit a b) v = 0) {p : Fin 6}
    (hp : pairBit a b p = 1) (hv : v p = 1) (q : Fin 6) (hq : pairBit a b q = 1) :
    v q = 1 := by
  rw [bil_pairBit] at h
  have he : v a = v b := add_right_cancel (h.trans (f_add_self (v b)).symm)
  rcases (pairBit_one hab).mp hp with rfl | rfl <;>
    rcases (pairBit_one hab).mp hq with rfl | rfl <;> simpa [he] using hv

private lemma equal_of_ones {x y : F} (h : x = 1 ↔ y = 1) : x = y := by
  rcases f_cases x with hx | hx <;> rcases f_cases y with hy | hy <;> simp_all

private lemma far_apart : ∀ i j : Fin 5, i ≠ j → ∃ a b : Fin 5,
    (a = i ∨ a = i+1) ∧ (b = j ∨ b = j+1) ∧ a ≠ b ∧ ¬Edge5 a b := by decide

private lemma cycle_prev : ∀ i : Fin 5, i-1 ≠ i ∧ (i-1)+1 = i := by decide

private def refCol : Fin 5 → Fin 6 := ![4,3,2,1,5]

private lemma refCol_inj : refCol.Injective := by
  unfold Function.Injective
  decide

private lemma m6_pairs : ∀ (i : Fin 5) (j : Fin 6),
    bit (M₆ i.succ j) = pairBit (refCol (i-1)) (refCol i) j := by decide

private lemma shift_bit_sign (t : F) :
    bit (if t = 0 then (1 : ℤ) else -1) = t := by
  rcases f_cases t with rfl | rfl <;> decide

private lemma shift_sign (t : F) : Sign (if t = 0 then (1 : ℤ) else -1) := by
  unfold Sign
  split <;> simp

-- After row sign changes, each non-anchor row is the indicator of a pair of columns.
-- The five-cycle gives one distinct intersection column for each edge.
lemma recover_m6 {A : Matrix (Fin 6) (Fin 6) ℤ} (hA : Signs A)
    (hrow : ∀ j, A 0 j = 1) (hcol : ∀ i, A i 0 = 1) (hd : A.det ≠ 0)
    (hEven : ∀ i : Fin 5, ∑ j, bit (A i.succ j) = 0)
    (e : Fin 5 ≃ Fin 5) (he : ∀ i j, gram A (e i) (e j) = 1 ↔ Edge5 i j) :
    IsEquivalent M₆ A := by
  classical
  let v (i : Fin 5) (j : Fin 6) := bit (A (e i).succ j)
  have hv0 (i : Fin 5) : v i 0 = 0 := by
    change bit (A (e i).succ 0) = 0
    rw [hcol]
    decide
  have hsum (i : Fin 5) : ∑ j, v i j = 0 := hEven (e i)
  have hv1 (i : Fin 5) : ∃ j, v i j = 1 := by
    by_contra! hz
    apply hd
    apply det_zero_of_row_eq (Fin.succ_ne_zero (e i))
    funext j
    apply bit_inj (hA _ _) (hA _ _)
    rw [hrow]
    exact (f_cases (v i j)).resolve_right (hz j)
  choose t a b hab hrep using fun i => pairize (v i) (hv0 i) (hsum i) (hv1 i)
  let w (i : Fin 5) := pairBit (a i) (b i)
  have hGram (i j : Fin 5) : bil (w i) (w j) = gram A (e i) (e j) := by
    have hfun (p : Fin 5) : w p = v p + fun _ => t p := funext (hrep p) |>.symm
    rw [hfun i,hfun j,bil_add]
    change bil (v i) (v j) + _ + _ + _ = bil (v i) (v j)
    simp only [bil, ← Finset.sum_mul, ← Finset.mul_sum, hsum, zero_mul, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show ((6 : ℕ) : F) = 0 by decide]
  have hEdge (i j : Fin 5) : bil (w i) (w j) = 1 ↔ Edge5 i j := hGram i j ▸ he i j
  have share (i : Fin 5) : ∃ j, w i j = 1 ∧ w (i+1) j = 1 := by
    have h := (hEdge i (i+1)).mpr (Or.inl rfl)
    obtain ⟨p,hp⟩ := some_term (h.symm ▸ (by decide : (1 : F) ≠ 0))
    exact ⟨p, (f_cases (w i p)).resolve_left (fun hz => hp (by rw [hz,zero_mul])),
      (f_cases (w (i+1) p)).resolve_left (fun hz => hp (by rw [hz,mul_zero]))⟩
  choose z hz using share
  have disj {i j : Fin 5} (hne : i ≠ j) (hn : ¬ Edge5 i j) (p : Fin 6)
      (hip : w i p = 1) (hjp : w j p = 1) : False := by
    have hij := (f_cases (bil (w i) (w j))).resolve_right ((hEdge i j).not.mpr hn)
    have hji := (bil_symm (w j) (w i)).trans hij
    have heq : w i = w j := funext fun q => equal_of_ones
      ⟨pairBit_overlap (hab i) hij hip hjp q, pairBit_overlap (hab j) hji hjp hip q⟩
    exact hne (edge5_twin i j fun k => (hEdge i k).symm.trans (heq ▸ hEdge j k))
  have hz_inj : z.Injective := by
    intro i j hij
    by_contra hne
    obtain ⟨p,q,hp,hq,hpq,hn⟩ := far_apart i j hne
    have hi : w p (z i) = 1 := by
      rcases hp with hp | hp
      · rw [hp]; exact (hz i).1
      · rw [hp]; exact (hz i).2
    have hj : w q (z j) = 1 := by
      rcases hq with hq | hq
      · rw [hq]; exact (hz j).1
      · rw [hq]; exact (hz j).2
    exact disj hpq hn (z i) hi (hij.symm ▸ hj)
  have hw (i : Fin 5) (q : Fin 6) : w i q = pairBit (z (i-1)) (z i) q := by
    apply equal_of_ones
    have hn := hz_inj.ne (cycle_prev i).1
    have hl := (hz (i-1)).2
    rw [(cycle_prev i).2] at hl
    have hr := (hz i).1
    change pairBit (a i) (b i) q = 1 ↔ _
    rw [pairBit_one (hab i), pairBit_one hn]
    change pairBit (a i) (b i) _ = 1 at hl hr
    rw [pairBit_one (hab i)] at hl hr
    rcases hl with hl | hl <;> rcases hr with hr | hr <;> grind
  obtain ⟨p,hp⟩ := split_fin z hz_inj
  obtain ⟨q,hq⟩ := split_fin refCol refCol_inj
  let τ := p.symm.trans q
  have hτ (i : Fin 5) : τ (z i) = refCol i := by
    rw [← hp i, ← hq i]
    simp [τ]
  let σ := (finSuccEquiv 5).trans ((Equiv.optionCongr e.symm).trans (finSuccEquiv 5).symm)
  have hσ₀ : σ 0 = 0 := by simp [σ,Equiv.optionCongr]
  have hσ (i : Fin 5) : σ (e i).succ = i.succ := by simp [σ,Equiv.optionCongr]
  let s (i : Fin 6) : ℤ :=
    Fin.cases 1 (fun k => if t (e.symm k) = 0 then 1 else -1) i
  have hs (i : Fin 6) : Sign (s i) :=
    Fin.cases (Or.inl rfl) (fun k => shift_sign (t (e.symm k))) i
  have hs' (i : Fin 5) : s (e i).succ = if t i = 0 then 1 else -1 := by simp [s]
  refine ⟨σ,τ,s,fun _ => 1,hs,fun _ => Or.inl rfl,?_⟩
  intro i j
  induction i using Fin.cases with
  | zero =>
    rw [hrow,hσ₀,show s 0 = 1 from rfl,one_mul,one_mul]
    exact (by decide : ∀ k : Fin 6, M₆ 0 k = 1) (τ j) |>.symm
  | succ k =>
    obtain ⟨i,rfl⟩ := e.surjective k
    rw [mul_one,hσ]
    apply bit_inj (hA _ _) (sign_prod (hs _) (sign6 _ _))
    rw [bit_mul (hs _) (sign6 _ _),hs',shift_bit_sign,m6_pairs,← hτ (i-1),← hτ i]
    have hcol :
        pairBit (τ (z (i-1))) (τ (z i)) (τ j) = pairBit (z (i-1)) (z i) j := by
      simp [pairBit, τ.injective.eq_iff]
    rw [hcol, ← hw]
    have hx := hrep i j
    change v i j + t i = w i j at hx
    change v i j = t i + w i j
    rw [← hx, ← add_assoc, add_comm (t i) (v i j),add_assoc,f_add_self,add_zero]

end OMA.Interlace

namespace OMA.Interlace

open S_arxiv_2504_05930

private lemma equivalent_unresign {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {B : Matrix (Fin m) (Fin m) ℤ} {s t : Fin n → ℤ}
    (hs : ∀ i, Sign (s i)) (ht : ∀ j, Sign (t j))
    (h : IsEquivalent B (resign A s t)) : IsEquivalent B A := by
  obtain ⟨σ,τ,u,v,hu,hv,h⟩ := h
  refine ⟨σ,τ,fun i => s i * u i,fun j => t j * v j,
    fun i => sign_prod (hs i) (hu i),fun j => sign_prod (ht j) (hv j),?_⟩
  intro i j
  calc
    A i j = (s i * t j) * resign A s t i j := by
      change A i j = (s i * t j) * ((s i * t j) * A i j)
      rw [← mul_assoc, sign_sq (sign_prod (hs i) (ht j)), one_mul]
    _ = _ := by rw [h]; ring

lemma classify_thick {m : ℕ} (hm : 4 ≤ m) {A : Matrix (Fin (m+1)) (Fin (m+1)) ℤ}
    (hA : Signs A) (hU : Uniform A) (hd : |A.det| = 2^(m+1)) :
    IsEquivalent M₆ A := by
  let s (i : Fin (m+1)) := A i 0 * A 0 0
  let t (j : Fin (m+1)) := A 0 j
  have hs (i : Fin (m+1)) : Sign (s i) := sign_prod (hA i 0) (hA 0 0)
  have ht (j : Fin (m+1)) : Sign (t j) := hA 0 j
  let N := resign A s t
  have hn (i j : Fin (m+1)) : Sign (N i j) := sign_prod (sign_prod (hs i) (ht j)) (hA i j)
  have hr (j : Fin (m+1)) : N 0 j = 1 := by
    change (A 0 0 * A 0 0) * A 0 j * A 0 j = 1
    rw [sign_sq (hA 0 0),one_mul,sign_sq (hA 0 j)]
  have hc (i : Fin (m+1)) : N i 0 = 1 := by
    change (A i 0 * A 0 0) * A 0 0 * A i 0 = 1
    rw [mul_assoc (A i 0) (A 0 0),sign_sq (hA 0 0),mul_one,sign_sq (hA i 0)]
  have hnd : |N.det| = 2^(m+1) := (abs_resign A s t hs ht).trans hd
  have hne : N.det ≠ 0 := abs_ne_zero.mp (by rw [hnd]; positivity)
  have hp : ProperSmall N := proper_small_of_thick (by omega) hn (Uniform.resign hU s t hs ht) hnd
  have hb : scale (m+1) < |N.det| := by
    rw [hnd,pow_succ]
    change (2 : ℤ)^m < 2^m * 2
    have h : (0 : ℤ) < 2^m := by positivity
    omega
  obtain ⟨I,hq,hI⟩ := minimal_inverse hn hp hb
  have hL : N*I.D = (4 : ℤ) • 1 := by rw [I.left,hq]; rfl
  have hR : I.D*N = (4 : ℤ) • 1 := by rw [I.right,hq]; rfl
  obtain ⟨e,he⟩ := core_graph hm hn hI hL hR hr hc hp hne
  have hEq : m = 5 := by simpa using (Fintype.card_congr e).symm
  subst m
  refine equivalent_unresign hs ht (recover_m6 hn hr hc hne (fun i => ?_) e he)
  simpa only [hr,mul_one] using row_even hn hI hL 0 i.succ

end OMA.Interlace

open OMA.Interlace in
theorem OMA.sol_R2_H2 : OMA.R_arxiv_2504_05930_R2.H2 := by
  intro n h A
  constructor
  · rintro ⟨hA,hd⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact classify_thick (by omega) (interlace_signs hA (abs_ne_zero.mp (by rw [hd]; positivity)))
      (interlace_uniform hA) hd
  · intro hEq
    obtain ⟨hs,hu,hd⟩ := equivalent_to_m6_data hEq
    have H : 1 < |A.det| := by
      have hn : n = 6 := (OMA.R_arxiv_2504_05930_R2.isEquivalent_dim_eq hEq).symm
      rw [hd,hn]
      decide
    exact ⟨interlace_of_sign_uniform hs hu H,hd⟩
end

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_05930.main :=
  OMA.R_arxiv_2504_05930_R2.main OMA.sol_R2_H1 OMA.sol_R2_H2
