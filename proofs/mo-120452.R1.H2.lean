import OMAReductions.R_mo_120452_R1

-- Step mo-120452.R1.H2: hypothesis H2 of reduction mo-120452.R1
-- Credit: @survexman
-- Rank one: Lusztig's T is RingQuot.liftAlgHom of E -> -(F K), F -> -(Kinv E), K <-> Kinv,
-- with explicit inverse E -> -(Kinv F), F -> -(E K); the braid group relations are trivial.

namespace OMA.S120452H2Aux

section Generic

variable {R : Type*} [Ring R] [Algebra ℂ R] {E F K Ki : R} {u s : ℂ}

lemma KiE (hu : u ≠ 0) (hKiK : Ki * K = 1) (hKKi : K * Ki = 1) (hKE : K * E = u • (E * K)) :
    Ki * E = u⁻¹ • (E * Ki) := by
  have h : E * Ki = u • (Ki * E) := by
    calc E * Ki = Ki * (K * E) * Ki := by
          rw [← mul_assoc Ki K E, hKiK, one_mul]
      _ = u • (Ki * E) := by
          rw [hKE, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, hKKi, mul_one]
  rw [h, smul_smul, inv_mul_cancel₀ hu, one_smul]

lemma KiF (hu : u ≠ 0) (hKiK : Ki * K = 1) (hKKi : K * Ki = 1) (hKF : K * F = u⁻¹ • (F * K)) :
    Ki * F = u • (F * Ki) := by
  have h := KiE (inv_ne_zero hu) hKiK hKKi hKF
  rwa [inv_inv] at h

/-- `E * F` commutes with `K`. -/
lemma EF_K (hu : u ≠ 0) (hKE : K * E = u • (E * K)) (hKF : K * F = u⁻¹ • (F * K)) :
    K * (E * F) = E * F * K := by
  rw [← mul_assoc, hKE, smul_mul_assoc, mul_assoc, hKF, mul_smul_comm, smul_smul,
    mul_inv_cancel₀ hu, one_smul, mul_assoc]

lemma FE_K (hu : u ≠ 0) (hKE : K * E = u • (E * K)) (hKF : K * F = u⁻¹ • (F * K)) :
    K * (F * E) = F * E * K := by
  rw [← mul_assoc, hKF, smul_mul_assoc, mul_assoc, hKE, mul_smul_comm, smul_smul,
    inv_mul_cancel₀ hu, one_smul, mul_assoc]

variable (hu : u ≠ 0) (hKiK : Ki * K = 1) (hKKi : K * Ki = 1)
  (hKE : K * E = u • (E * K)) (hKF : K * F = u⁻¹ • (F * K)) (hEF : E * F - F * E = s • (K - Ki))
include hu hKiK hKKi hKE hKF

lemma g1 : Ki * -(F * K) = u • (-(F * K) * Ki) := by
  rw [mul_neg, neg_mul, smul_neg, ← mul_assoc, KiF hu hKiK hKKi hKF, smul_mul_assoc, mul_assoc,
    hKiK, mul_one, mul_assoc, hKKi, mul_one]

lemma g2 : Ki * -(Ki * E) = u⁻¹ • (-(Ki * E) * Ki) := by
  rw [mul_neg, neg_mul, smul_neg, mul_assoc Ki E Ki]
  have h : E * Ki = u • (Ki * E) := by
    rw [KiE hu hKiK hKKi hKE, smul_smul, mul_inv_cancel₀ hu, one_smul]
  rw [h, mul_smul_comm, smul_smul, inv_mul_cancel₀ hu, one_smul]

lemma g1' : Ki * -(Ki * F) = u • (-(Ki * F) * Ki) := by
  rw [mul_neg, neg_mul, smul_neg, mul_assoc Ki F Ki]
  have h : F * Ki = u⁻¹ • (Ki * F) := by
    rw [KiF hu hKiK hKKi hKF, smul_smul, inv_mul_cancel₀ hu, one_smul]
  rw [h, mul_smul_comm, smul_smul, mul_inv_cancel₀ hu, one_smul]

lemma g2' : Ki * -(E * K) = u⁻¹ • (-(E * K) * Ki) := by
  rw [mul_neg, neg_mul, smul_neg, ← mul_assoc, KiE hu hKiK hKKi hKE, smul_mul_assoc, mul_assoc,
    hKiK, mul_one, mul_assoc, hKKi, mul_one]

include hEF

lemma g3 : -(F * K) * -(Ki * E) - -(Ki * E) * -(F * K) = s • (Ki - K) := by
  have h1 : F * K * (Ki * E) = F * E := by
    rw [mul_assoc, ← mul_assoc K, hKKi, one_mul]
  have h2 : Ki * E * (F * K) = E * F := by
    rw [mul_assoc, ← mul_assoc E, ← EF_K hu hKE hKF, ← mul_assoc, hKiK, one_mul]
  rw [neg_mul_neg, neg_mul_neg, h1, h2]
  have : F * E - E * F = -(E * F - F * E) := by abel
  rw [this, hEF, ← smul_neg, neg_sub]

lemma g3' : -(Ki * F) * -(E * K) - -(E * K) * -(Ki * F) = s • (Ki - K) := by
  have h1 : Ki * F * (E * K) = F * E := by
    rw [mul_assoc, ← mul_assoc F, ← FE_K hu hKE hKF, ← mul_assoc, hKiK, one_mul]
  have h2 : E * K * (Ki * F) = E * F := by
    rw [mul_assoc, ← mul_assoc K, hKKi, one_mul]
  rw [neg_mul_neg, neg_mul_neg, h1, h2]
  have : F * E - E * F = -(E * F - F * E) := by abel
  rw [this, hEF, ← smul_neg, neg_sub]

end Generic

lemma c1 {R : Type*} [Ring R] {K Ki : R} (hKKi : K * Ki = 1) (X : R) : -(K * -(Ki * X)) = X := by
  rw [mul_neg, neg_neg, ← mul_assoc, hKKi, one_mul]

lemma c2 {R : Type*} [Ring R] {K Ki : R} (hKKi : K * Ki = 1) (X : R) : -(-(X * K) * Ki) = X := by
  rw [neg_mul, neg_neg, mul_assoc, hKKi, mul_one]

open OMA.S_mo_120452

section Uq

variable {I : Type} [DecidableEq I] (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ)

lemma uKKi (i : I) : gen A d q (.K i) * gen A d q (.Kinv i) = 1 := by
  rw [gen, gen, ← map_mul, RingQuot.mkAlgHom_rel ℂ (Rel.K_Kinv i), map_one]

lemma uKiK (i : I) : gen A d q (.Kinv i) * gen A d q (.K i) = 1 := by
  rw [gen, gen, ← map_mul, RingQuot.mkAlgHom_rel ℂ (Rel.Kinv_K i), map_one]

lemma uKE (i : I) : gen A d q (.K i) * gen A d q (.E i) =
    q ^ ((d i : ℤ) * A i i) • (gen A d q (.E i) * gen A d q (.K i)) := by
  rw [gen, gen, ← map_mul, RingQuot.mkAlgHom_rel ℂ (Rel.K_E i i), map_smul, map_mul]

lemma uKF (i : I) : gen A d q (.K i) * gen A d q (.F i) =
    (q ^ ((d i : ℤ) * A i i))⁻¹ • (gen A d q (.F i) * gen A d q (.K i)) := by
  rw [gen, gen, ← map_mul, RingQuot.mkAlgHom_rel ℂ (Rel.K_F i i), map_smul, map_mul, zpow_neg]

lemma uEF (i : I) : gen A d q (.E i) * gen A d q (.F i) - gen A d q (.F i) * gen A d q (.E i) =
    (q ^ d i - (q ^ d i)⁻¹)⁻¹ • (gen A d q (.K i) - gen A d q (.Kinv i)) := by
  rw [gen, gen, ← map_mul, ← map_mul, ← map_sub, RingQuot.mkAlgHom_rel ℂ (Rel.E_F i i),
    if_pos rfl, map_smul, map_sub]; rfl

noncomputable def tgen : Gen I → Uq A d q
  | .E j => -(gen A d q (.F j) * gen A d q (.K j))
  | .F j => -(gen A d q (.Kinv j) * gen A d q (.E j))
  | .K j => gen A d q (.Kinv j)
  | .Kinv j => gen A d q (.K j)

noncomputable def sgen : Gen I → Uq A d q
  | .E j => -(gen A d q (.Kinv j) * gen A d q (.F j))
  | .F j => -(gen A d q (.E j) * gen A d q (.K j))
  | .K j => gen A d q (.Kinv j)
  | .Kinv j => gen A d q (.K j)

variable [Subsingleton I]

lemma t_rel (hq : q ≠ 0) : ∀ ⦃x y : FreeU I⦄, Rel A d q x y →
    FreeAlgebra.lift ℂ (tgen A d q) x = FreeAlgebra.lift ℂ (tgen A d q) y := by
  intro x y h
  cases h with
  | K_Kinv i => simpa [X, tgen] using uKiK A d q i
  | Kinv_K i => simpa [X, tgen] using uKKi A d q i
  | K_K i j => obtain rfl := Subsingleton.elim i j; rfl
  | K_E i j =>
    obtain rfl := Subsingleton.elim i j
    simp only [X, map_mul, map_smul, FreeAlgebra.lift_ι_apply, tgen]
    exact g1 (zpow_ne_zero _ hq) (uKiK A d q i) (uKKi A d q i) (uKE A d q i) (uKF A d q i)
  | K_F i j =>
    obtain rfl := Subsingleton.elim i j
    simp only [X, map_mul, map_smul, FreeAlgebra.lift_ι_apply, tgen, zpow_neg]
    exact g2 (zpow_ne_zero _ hq) (uKiK A d q i) (uKKi A d q i) (uKE A d q i) (uKF A d q i)
  | E_F i j =>
    obtain rfl := Subsingleton.elim i j
    simp only [X, map_mul, map_sub, map_smul, FreeAlgebra.lift_ι_apply, tgen, if_true]
    exact g3 (zpow_ne_zero _ hq) (uKiK A d q i) (uKKi A d q i) (uKE A d q i) (uKF A d q i)
      (uEF A d q i)
  | serre_E i j hij => exact absurd (Subsingleton.elim i j) hij
  | serre_F i j hij => exact absurd (Subsingleton.elim i j) hij

lemma s_rel (hq : q ≠ 0) : ∀ ⦃x y : FreeU I⦄, Rel A d q x y →
    FreeAlgebra.lift ℂ (sgen A d q) x = FreeAlgebra.lift ℂ (sgen A d q) y := by
  intro x y h
  cases h with
  | K_Kinv i => simpa [X, sgen] using uKiK A d q i
  | Kinv_K i => simpa [X, sgen] using uKKi A d q i
  | K_K i j => obtain rfl := Subsingleton.elim i j; rfl
  | K_E i j =>
    obtain rfl := Subsingleton.elim i j
    simp only [X, map_mul, map_smul, FreeAlgebra.lift_ι_apply, sgen]
    exact g1' (zpow_ne_zero _ hq) (uKiK A d q i) (uKKi A d q i) (uKE A d q i) (uKF A d q i)
  | K_F i j =>
    obtain rfl := Subsingleton.elim i j
    simp only [X, map_mul, map_smul, FreeAlgebra.lift_ι_apply, sgen, zpow_neg]
    exact g2' (zpow_ne_zero _ hq) (uKiK A d q i) (uKKi A d q i) (uKE A d q i) (uKF A d q i)
  | E_F i j =>
    obtain rfl := Subsingleton.elim i j
    simp only [X, map_mul, map_sub, map_smul, FreeAlgebra.lift_ι_apply, sgen, if_true]
    exact g3' (zpow_ne_zero _ hq) (uKiK A d q i) (uKKi A d q i) (uKE A d q i) (uKF A d q i)
      (uEF A d q i)
  | serre_E i j hij => exact absurd (Subsingleton.elim i j) hij
  | serre_F i j hij => exact absurd (Subsingleton.elim i j) hij

noncomputable def Tm (hq : q ≠ 0) : Uq A d q →ₐ[ℂ] Uq A d q :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (tgen A d q), t_rel A d q hq⟩

noncomputable def Sm (hq : q ≠ 0) : Uq A d q →ₐ[ℂ] Uq A d q :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (sgen A d q), s_rel A d q hq⟩

lemma Tm_gen (hq : q ≠ 0) (g : Gen I) : Tm A d q hq (gen A d q g) = tgen A d q g := by
  simp [Tm, gen, X]

lemma Sm_gen (hq : q ≠ 0) (g : Gen I) : Sm A d q hq (gen A d q g) = sgen A d q g := by
  simp [Sm, gen, X]

lemma TS (hq : q ≠ 0) : (Tm A d q hq).comp (Sm A d q hq) = AlgHom.id ℂ _ := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext g
  have hg : ∀ g, RingQuot.mkAlgHom ℂ (Rel A d q) (FreeAlgebra.ι ℂ g) = gen A d q g :=
    fun _ => rfl
  simp only [Function.comp_apply, AlgHom.comp_apply, hg, AlgHom.id_apply, Sm_gen]
  cases g with
  | E j => simp only [sgen, map_neg, map_mul, Tm_gen, tgen]; exact c1 (uKKi A d q j) _
  | F j => simp only [sgen, map_neg, map_mul, Tm_gen, tgen]; exact c2 (uKKi A d q j) _
  | K j => simp only [sgen, Tm_gen, tgen]
  | Kinv j => simp only [sgen, Tm_gen, tgen]

lemma ST (hq : q ≠ 0) : (Sm A d q hq).comp (Tm A d q hq) = AlgHom.id ℂ _ := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext g
  have hg : ∀ g, RingQuot.mkAlgHom ℂ (Rel A d q) (FreeAlgebra.ι ℂ g) = gen A d q g :=
    fun _ => rfl
  simp only [Function.comp_apply, AlgHom.comp_apply, hg, AlgHom.id_apply, Tm_gen]
  cases g with
  | E j => simp only [tgen, map_neg, map_mul, Sm_gen, sgen]; exact c2 (uKKi A d q j) _
  | F j => simp only [tgen, map_neg, map_mul, Sm_gen, sgen]; exact c1 (uKKi A d q j) _
  | K j => simp only [tgen, Sm_gen, sgen]
  | Kinv j => simp only [tgen, Sm_gen, sgen]

noncomputable def Te (hq : q ≠ 0) : Uq A d q ≃ₐ[ℂ] Uq A d q :=
  AlgEquiv.ofAlgHom (Tm A d q hq) (Sm A d q hq) (TS A d q hq) (ST A d q hq)

end Uq

end OMA.S120452H2Aux

open OMA.S_mo_120452 OMA.S120452H2Aux in
theorem OMA.solution : OMA.R_mo_120452_R1.H2 := by
  intro I _ _ A d q _ hs hq _
  have hrel : ∀ r ∈ braidRels A, FreeGroup.lift (fun _ : I => Te A d q hq) r = 1 := by
    rintro r ⟨⟨a, b⟩, rfl⟩
    obtain rfl := Subsingleton.elim a b
    simp
  refine ⟨PresentedGroup.toGroup hrel, fun i => ?_⟩
  rw [PresentedGroup.toGroup.of]
  refine ⟨?_, ?_, ?_, ?_, fun j hj => absurd (Subsingleton.elim j i) hj⟩ <;>
    simp only [Te, AlgEquiv.ofAlgHom_apply, Tm_gen, tgen]

