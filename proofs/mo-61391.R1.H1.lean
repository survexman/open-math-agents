import OMAReductions.R_mo_61391_R1

-- Step mo-61391.R1.H1: hypothesis H1 of reduction mo-61391.R1
-- Credit: @survexman
-- H1 := ∀ (Γ : Type) [Group Γ], Group.ResiduallyFinite Γ → IsSofic Γ
-- Proof: separate the nontrivial elements of F by finite quotients, map Γ to their
-- (finite) product Q and let Γ act on Q by left multiplication. This is a homomorphism
-- into Sym(Q), and elements of F other than 1 act without fixed points.

open OMA.S_mo_61391 in
theorem OMA.solution : OMA.R_mo_61391_R1.H1 := by
  unfold OMA.R_mo_61391_R1.H1 IsSofic
  classical
  intro Γ _ hRF F ε hε
  have hex : ∀ g : (F.filter (· ≠ 1)),
      ∃ H : FiniteIndexNormalSubgroup Γ, (g : Γ) ∉ H :=
    fun g => Group.exists_finiteIndexNormalSubgroup_notMem (g : Γ) (Finset.mem_filter.mp g.2).2
  choose N hN using hex
  let Q := (g : (F.filter (· ≠ 1))) → Γ ⧸ (N g).toSubgroup
  let ψ : Γ →* Q := MonoidHom.pi fun g => QuotientGroup.mk' (N g).toSubgroup
  have hfin : ∀ g, Finite (Γ ⧸ (N g).toSubgroup) := fun g =>
    Subgroup.finite_quotient_of_finiteIndex
  have : Finite Q := Pi.finite
  let _ : Fintype Q := Fintype.ofFinite Q
  have hψ : ∀ g ∈ F, g ≠ 1 → ψ g ≠ 1 := by
    intro g hg h1 hψ1
    have hm : g ∈ F.filter (· ≠ 1) := Finset.mem_filter.mpr ⟨hg, h1⟩
    have := congrFun hψ1 ⟨g, hm⟩
    apply hN ⟨g, hm⟩
    have h2 : (QuotientGroup.mk g : Γ ⧸ (N ⟨g, hm⟩).toSubgroup) = 1 := this
    exact FiniteIndexNormalSubgroup.mem_toSubgroup_iff.mp ((QuotientGroup.eq_one_iff g).mp h2)
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let φ : Γ → Equiv.Perm (Fin (Fintype.card Q)) :=
    fun g => e.permCongr (MulAction.toPerm (ψ g))
  have hmul : ∀ g h, φ (g * h) = φ g * φ h := by
    intro g h
    ext i
    simp [φ, Equiv.permCongr_apply, mul_assoc]
  refine ⟨Fintype.card Q, φ, ?_, ?_⟩
  · intro g _ h _
    rw [hmul]
    simp [permDist, hε]
  · intro g hg h1
    have hcard : 0 < Fintype.card Q := Fintype.card_pos
    have hall : (Finset.univ.filter fun i => φ g i ≠ (1 : Equiv.Perm (Fin (Fintype.card Q))) i) = Finset.univ := by
      apply Finset.filter_true_of_mem
      intro i _ heq
      apply hψ g hg h1
      have : ψ g • e.symm i = e.symm i := by
        have := congrArg e.symm heq
        simpa [φ, Equiv.permCongr_apply] using this
      have h2 : ψ g * e.symm i = 1 * e.symm i := by simpa using this
      exact mul_right_cancel h2
    rw [permDist, hall, Finset.card_univ, Fintype.card_fin, div_self (by positivity)]
    linarith

