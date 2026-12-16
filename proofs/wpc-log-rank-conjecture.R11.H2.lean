import OMAReductions.R_wpc_log_rank_conjecture_R11
import Mathlib

open OMA.S_wpc_log_rank_conjecture

namespace AmpW

variable {X Y : Type}

def graft : Protocol X Y → (Bool → Protocol X Y) → Protocol X Y
  | .leaf b, k => k b
  | .alice a p q, k => .alice a (graft p k) (graft q k)
  | .bob b p q, k => .bob b (graft p k) (graft q k)

theorem eval_graft (P : Protocol X Y) (k : Bool → Protocol X Y) (x : X) (y : Y) :
    (graft P k).eval x y = (k (P.eval x y)).eval x y := by
  induction P with
  | leaf b => rfl
  | alice a p q ihp ihq =>
    simp only [graft, Protocol.eval]; split_ifs <;> assumption
  | bob b p q ihp ihq =>
    simp only [graft, Protocol.eval]; split_ifs <;> assumption

theorem depth_graft (P : Protocol X Y) (k : Bool → Protocol X Y) (D : ℕ)
    (hk : ∀ b, (k b).depth ≤ D) : (graft P k).depth ≤ P.depth + D := by
  induction P with
  | leaf b => simpa [graft, Protocol.depth] using hk b
  | alice a p q ihp ihq =>
    simp only [graft, Protocol.depth]; omega
  | bob b p q ihp ihq =>
    simp only [graft, Protocol.depth]; omega

def thr (s : ℕ) : List (Protocol X Y) → ℕ → Protocol X Y
  | [], c => .leaf (decide (s < c))
  | P :: Ps, c => graft P (fun b => thr s Ps (if b then c + 1 else c))

theorem eval_thr (s : ℕ) (Ps : List (Protocol X Y)) (c : ℕ) (x : X) (y : Y) :
    (thr s Ps c).eval x y = decide (s < c + Ps.countP (fun P => P.eval x y)) := by
  induction Ps generalizing c with
  | nil => simp [thr, Protocol.eval]
  | cons P Ps ih =>
    simp only [thr, eval_graft, ih, List.countP_cons]
    cases P.eval x y <;> simp <;> omega

theorem depth_thr (s d : ℕ) (Ps : List (Protocol X Y)) (h : ∀ P ∈ Ps, P.depth ≤ d) (c : ℕ) :
    (thr s Ps c).depth ≤ Ps.length * d := by
  induction Ps generalizing c with
  | nil => simp [thr, Protocol.depth]
  | cons P Ps ih =>
    simp only [thr, List.length_cons]
    have h1 := depth_graft P (fun b => thr s Ps (if b then c + 1 else c)) (Ps.length * d)
      (fun b => ih (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)) _)
    have h2 := h P List.mem_cons_self
    nlinarith

theorem countP_ofFn {α : Type} {m : ℕ} (g : Fin m → α) (p : α → Bool) :
    (List.ofFn g).countP p = (Finset.univ.filter (fun i => p (g i) = true)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.countP_cons, ih, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_succ]
    split_ifs <;> simp_all <;> omega

theorem countP_get {α : Type} (L : List α) (p : α → Bool) :
    L.countP p = (Finset.univ.filter (fun j : Fin L.length => p (L.get j) = true)).card := by
  have := countP_ofFn L.get p
  rwa [List.ofFn_get] at this

theorem weight (n m : ℕ) (B : Finset (Fin n)) :
    ∑ g : Fin m → Fin n, 2 ^ (Finset.univ.filter (fun i => g i ∈ B)).card = (n + B.card) ^ m := by
  have hw : (∑ j : Fin n, (if j ∈ B then 2 else 1 : ℕ)) = n + B.card := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun j => j ∈ B)
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at this
    omega
  rw [← hw, Finset.sum_pow', Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.card_filter, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem main_count (n s t : ℕ) (b : ℕ) (hb : 3 * b ≤ n) (W : ℕ)
    (hW : 2 ^ s * W ≤ (n + b) ^ (2 * s)) (hs : s = 50 * (t + 1)) :
    2 ^ t * W ≤ n ^ (2 * s) := by
  have h1 : (3 * (n + b)) ^ (2 * s) ≤ (4 * n) ^ (2 * s) := Nat.pow_le_pow_left (by omega) _
  have h2 : 2 ^ t * 16 ^ s ≤ 2 ^ s * 9 ^ s := by
    rw [← mul_pow, hs, pow_mul, pow_mul]
    calc 2 ^ t * (16 ^ 50) ^ (t + 1) ≤ 2 ^ (t + 1) * (16 ^ 50) ^ (t + 1) := by
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = (2 * 16 ^ 50) ^ (t + 1) := by rw [mul_pow]
      _ ≤ ((2 * 9) ^ 50) ^ (t + 1) := Nat.pow_le_pow_left (by norm_num) _
  have key : (2 ^ t * W) * (2 ^ s * 9 ^ s) ≤ n ^ (2 * s) * (2 ^ s * 9 ^ s) := by
    calc (2 ^ t * W) * (2 ^ s * 9 ^ s) = (2 ^ t) * (2 ^ s * W) * 9 ^ s := by ring
      _ ≤ 2 ^ t * (n + b) ^ (2 * s) * 9 ^ s := by gcongr
      _ = 2 ^ t * (3 * (n + b)) ^ (2 * s) := by rw [mul_pow, pow_mul 3 2]; norm_num; ring
      _ ≤ 2 ^ t * (4 * n) ^ (2 * s) := by gcongr
      _ = (2 ^ t * 16 ^ s) * n ^ (2 * s) := by rw [mul_pow, pow_mul 4 2]; norm_num; ring
      _ ≤ (2 ^ s * 9 ^ s) * n ^ (2 * s) := by gcongr
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right key (by positivity)

theorem countP_toList {α : Type} (S : Finset α) (p : α → Bool) :
    S.toList.countP p = (S.filter (fun a => p a = true)).card := by
  rw [Finset.card_def, Finset.filter_val, ← Multiset.countP_eq_card_filter,
    ← Finset.coe_toList S, Multiset.coe_countP]
  simp

end AmpW

open AmpW in
theorem OMA.solution : OMA.R_wpc_log_rank_conjecture_R11.H2 := by
  intro X Y f L d t hL hd herr
  classical
  have hn : 0 < L.length := List.length_pos_iff.mpr hL
  let s := 50 * (t + 1)
  let φ : (Fin (2 * s) → Fin L.length) → Protocol X Y :=
    fun g => thr s (List.ofFn (fun i => L.get (g i))) 0
  refine ⟨(Finset.univ : Finset (Fin (2 * s) → Fin L.length)).toList.map φ, ?_, ?_, ?_⟩
  · intro h
    have := congrArg List.length h
    simp only [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, List.length_nil] at this
    exact absurd this (by positivity)
  · intro P hP
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hP
    have := depth_thr s d (List.ofFn (fun i => L.get (g i))) (by
      intro Q hQ
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hQ
      exact hd _ (List.get_mem _ _)) 0
    rw [List.length_ofFn] at this
    refine this.trans (le_of_eq ?_)
    ring
  · intro x y
    rw [List.countP_map, List.length_map, Finset.length_toList, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, countP_toList]
    let B := Finset.univ.filter (fun j : Fin L.length => ((L.get j).eval x y != f x y) = true)
    have hb : 3 * B.card ≤ L.length := by
      have := herr x y
      rwa [countP_get] at this
    apply main_count L.length s t B.card hb _ _ rfl
    let W := Finset.univ.filter
      (fun g : Fin (2 * s) → Fin L.length => ((fun P => P.eval x y != f x y) ∘ φ) g = true)
    have hcnt : ∀ g ∈ W, 2 ^ s ≤ 2 ^ (Finset.univ.filter (fun i => g i ∈ B)).card := by
      intro g hg
      apply Nat.pow_le_pow_right (by norm_num)
      have hw := (Finset.mem_filter.mp hg).2
      simp only [Function.comp_apply, φ, eval_thr, countP_ofFn, zero_add] at hw
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * s))))
        (fun i => (L.get (g i)).eval x y = true)
      rw [Finset.card_univ, Fintype.card_fin] at hsplit
      have hB : ∀ i, g i ∈ B ↔ ((L.get (g i)).eval x y != f x y) = true := by
        intro i; simp [B]
      cases hf : f x y
      · rw [hf] at hw
        have : (Finset.univ.filter (fun i => g i ∈ B)) =
            Finset.univ.filter (fun i => (L.get (g i)).eval x y = true) := by
          apply Finset.filter_congr; intro i _; rw [hB, hf]; simp
        rw [this]
        generalize (Finset.univ.filter (fun i => (L.get (g i)).eval x y = true)).card = T at hw hsplit ⊢
        generalize (Finset.univ.filter (fun i => ¬ (L.get (g i)).eval x y = true)).card = F at hsplit ⊢
        simp at hw
        omega
      · rw [hf] at hw
        have : (Finset.univ.filter (fun i => g i ∈ B)) =
            Finset.univ.filter (fun i => ¬ (L.get (g i)).eval x y = true) := by
          apply Finset.filter_congr; intro i _; rw [hB, hf]; simp
        rw [this]
        generalize (Finset.univ.filter (fun i => (L.get (g i)).eval x y = true)).card = T at hw hsplit ⊢
        generalize (Finset.univ.filter (fun i => ¬ (L.get (g i)).eval x y = true)).card = F at hsplit ⊢
        simp at hw
        omega
    have h1 := Finset.card_nsmul_le_sum W _ _ hcnt
    have h2 : ∑ g ∈ W, 2 ^ (Finset.univ.filter (fun i => g i ∈ B)).card ≤
        ∑ g : Fin (2 * s) → Fin L.length, 2 ^ (Finset.univ.filter (fun i => g i ∈ B)).card :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ W)
    rw [weight] at h2
    rw [smul_eq_mul] at h1
    rw [mul_comm]
    exact h1.trans h2
