import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1_H2_R1
import Mathlib

/-! Complete-mapping case: the cells `(i, g⁻¹ (σ (f i)))` for `i ≠ 0` form a near transversal. -/

theorem OMA.solution : OMA.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1_H2_R1.H1 := by
  intro n T _hn_even hn2 ⟨G, instG, f, g, h, hmat, ⟨τ, hτ⟩⟩
  let _instG' : Group G := instG
  let σ : Fin n → Fin n := fun i => g.symm (τ (f i))
  have hσ : Function.Injective σ :=
    g.symm.injective.comp (τ.injective.comp f.injective)
  let i₀ : Fin n := ⟨0, by omega⟩
  let U : Finset (Fin n) := Finset.univ.erase i₀
  let emb : Fin n ↪ Fin n × Fin n := ⟨fun i => (i, σ i), fun i j hij => congrArg Prod.fst hij⟩
  refine ⟨U.map emb, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
  · intro x₁ x₂ hx
    rcases Finset.mem_map.mp x₁.property with ⟨i₁, _, hi₁eq⟩
    rcases Finset.mem_map.mp x₂.property with ⟨i₂, _, hi₂eq⟩
    change (i₁, σ i₁) = x₁.val at hi₁eq
    change (i₂, σ i₂) = x₂.val at hi₂eq
    have hi : i₁ = i₂ := by simpa [← hi₁eq, ← hi₂eq] using hx
    exact Subtype.ext (hi₁eq.symm.trans ((congrArg emb hi).trans hi₂eq))
  · intro x₁ x₂ hx
    rcases Finset.mem_map.mp x₁.property with ⟨i₁, _, hi₁eq⟩
    rcases Finset.mem_map.mp x₂.property with ⟨i₂, _, hi₂eq⟩
    change (i₁, σ i₁) = x₁.val at hi₁eq
    change (i₂, σ i₂) = x₂.val at hi₂eq
    have hσi : σ i₁ = σ i₂ := by simpa [← hi₁eq, ← hi₂eq] using hx
    have hi : i₁ = i₂ := hσ hσi
    exact Subtype.ext (hi₁eq.symm.trans ((congrArg emb hi).trans hi₂eq))
  · intro x₁ x₂ hx
    rcases Finset.mem_map.mp x₁.property with ⟨i₁, _, hi₁eq⟩
    rcases Finset.mem_map.mp x₂.property with ⟨i₂, _, hi₂eq⟩
    change (i₁, σ i₁) = x₁.val at hi₁eq
    change (i₂, σ i₂) = x₂.val at hi₂eq
    have hx' : T.mat i₁ (σ i₁) = T.mat i₂ (σ i₂) := by
      simpa [← hi₁eq, ← hi₂eq] using hx
    have hm : h (T.mat i₁ (σ i₁)) = h (T.mat i₂ (σ i₂)) := congrArg h hx'
    simp only [hmat, σ, Equiv.apply_symm_apply] at hm
    have hi : i₁ = i₂ := f.injective (hτ hm)
    exact Subtype.ext (hi₁eq.symm.trans ((congrArg emb hi).trans hi₂eq))
