import OMAReductions.R_mo_226124_R2

-- Step mo-226124.R2.H1: hypothesis H1 of reduction mo-226124.R2
-- Credit: @survexman
-- Two-row Chomp: (a, b) with b <= a is lost for the mover iff a = b + 1.

open OMA.S_mo_226124

theorem OMA.solution : OMA.R_mo_226124_R2.H1 := by
  unfold OMA.R_mo_226124_R2.H1
  let pos : ℕ → ℕ → Set Cell := fun a b =>
    {p | p.1 = 0 ∧ ((p.2.1 = 0 ∧ p.2.2 < a) ∨ (p.2.1 = 1 ∧ p.2.2 < b))}
  let posInf : ℕ → Set Cell := fun b =>
    {p | p.1 = 0 ∧ (p.2.1 = 0 ∨ (p.2.1 = 1 ∧ p.2.2 < b))}
  have c0 : ∀ a b k, chomp (pos a b) (0, 0, k) = pos (min a k) (min b k) := by
    intro a b k
    ext ⟨i, j, m⟩
    fin_cases i <;> fin_cases j <;> simp [chomp, pos] <;> omega
  have c1 : ∀ a b k, chomp (pos a b) (0, 1, k) = pos a (min b k) := by
    intro a b k
    ext ⟨i, j, m⟩
    fin_cases i <;> fin_cases j <;> simp [chomp, pos] <;> omega
  have cS0 : ∀ k, chomp {p : Cell | p.1 = 0 ∧ p.2.1 ≤ 1} (0, 0, k) = pos k k := by
    intro k
    ext ⟨i, j, m⟩
    fin_cases i <;> fin_cases j <;> simp [chomp, pos] <;> omega
  have cS1 : ∀ k, chomp {p : Cell | p.1 = 0 ∧ p.2.1 ≤ 1} (0, 1, k) = posInf k := by
    intro k
    ext ⟨i, j, m⟩
    fin_cases i <;> fin_cases j <;> simp [chomp, posInf] <;> omega
  have cI : ∀ b k, b ≤ k → chomp (posInf b) (0, 0, k) = pos k b := by
    intro b k hbk
    ext ⟨i, j, m⟩
    fin_cases i <;> fin_cases j <;> simp [chomp, posInf, pos] <;> omega
  -- every reply from the P-position (B+1, B) leads to a winning position
  have reply : ∀ B, (∀ k, 1 ≤ k → k ≤ B → Wins (pos k k)) →
      (∀ k, k < B → Wins (pos (B + 1) k)) →
      ∀ d ∈ pos (B + 1) B, d ≠ (0, 0, 0) → Wins (chomp (pos (B + 1) B) d) := by
    intro B hk hk' d hd hne
    obtain ⟨i, j, m⟩ := d
    obtain ⟨hi, hj⟩ := hd
    simp only at hi hj
    subst hi
    rcases hj with ⟨hj, hm⟩ | ⟨hj, hm⟩
    · subst hj
      rw [c0]
      have hm0 : m ≠ 0 := by rintro rfl; exact hne rfl
      have e1 : min (B + 1) m = m := by omega
      have e2 : min B m = m := by omega
      rw [e1, e2]
      exact hk m (by omega) (by omega)
    · subst hj
      rw [c1]
      have e2 : min B m = m := by omega
      rw [e2]
      exact hk' m hm
  have win : ∀ n a b, a + b < n → b ≤ a → 1 ≤ a → a ≠ b + 1 → Wins (pos a b) := by
    intro n
    induction n with
    | zero => intro a b h; omega
    | succ n ih =>
      intro a b hn hba ha hne
      rcases Nat.lt_or_ge b a with hlt | hge
      · -- a ≥ b + 2 : move (0,0,b+1)
        refine Wins.move (0, 0, b + 1) ⟨rfl, Or.inl ⟨rfl, show b + 1 < a by omega⟩⟩ (by simp) ?_
        rw [c0]
        have e1 : min a (b + 1) = b + 1 := by omega
        have e2 : min b (b + 1) = b := by omega
        rw [e1, e2]
        apply reply
        · intro k hk1 hkb
          exact ih k k (by omega) le_rfl hk1 (by omega)
        · intro k hk
          exact ih (b + 1) k (by omega) (by omega) (by omega) (by omega)
      · -- a = b : move (0,1,a-1)
        have hab : a = b := by omega
        subst hab
        obtain ⟨B, rfl⟩ : ∃ B, a = B + 1 := ⟨a - 1, by omega⟩
        refine Wins.move (0, 1, B) ⟨rfl, Or.inr ⟨rfl, show B < B + 1 by omega⟩⟩ (by simp) ?_
        rw [c1]
        have e2 : min (B + 1) B = B := by omega
        rw [e2]
        apply reply
        · intro k hk1 hkb
          exact ih k k (by omega) le_rfl hk1 (by omega)
        · intro k hk
          exact ih (B + 1) k (by omega) (by omega) (by omega) (by omega)
  have winkk : ∀ k, 1 ≤ k → Wins (pos k k) := fun k hk =>
    win (k + k + 1) k k (by omega) le_rfl hk (by omega)
  intro d hd hne
  obtain ⟨i, j, m⟩ := d
  obtain ⟨hi, hj⟩ := hd
  simp only at hi hj
  subst hi
  fin_cases j
  · simp only [Fin.zero_eta] at hne ⊢
    rw [cS0]
    have hm0 : m ≠ 0 := by rintro rfl; exact hne rfl
    exact winkk m (by omega)
  · simp only [Fin.mk_one] at hne ⊢
    rw [cS1]
    refine Wins.move (0, 0, m + 1) ⟨rfl, Or.inl rfl⟩ (by simp) ?_
    rw [cI m (m + 1) (by omega)]
    apply reply
    · intro k hk1 _
      exact winkk k hk1
    · intro k hk
      exact win (m + 1 + k + 1) (m + 1) k (by omega) (by omega) (by omega) (by omega)
  · exact absurd hj (by decide)
