import OMAReductions.R_oeis_a357449_R1

-- Step oeis-a357449.R1.H1: hypothesis H1 of reduction oeis-a357449.R1
-- Credit: @survexman
-- H1 := ∀ m : ℕ, 0 < m → m ≤ 20 → ∃ n : ℕ, a (n + 1) = m
-- The first 42 terms are computed explicitly: each `a(n)` is pinned down as `sInf` of the
-- admissible set (it is admissible and nothing smaller is), checked by `decide +kernel`.

open OMA.S_oeis_a357449 in
theorem OMA.solution : OMA.R_oeis_a357449_R1.H1 := by
  have hnext : ∀ (l : List ℕ) (m : ℕ), l ≠ [] →
      (0 < m ∧ m ∉ l ∧ ¬ (bin (m + l.foldr max 0)).IsInfix (l.flatMap bin)) →
      (∀ k < m, ¬ (0 < k ∧ k ∉ l ∧ ¬ (bin (k + l.foldr max 0)).IsInfix (l.flatMap bin))) →
      next l = m := by
    intro l m hl hm hk
    unfold next
    rw [if_neg hl]
    apply le_antisymm (Nat.sInf_le hm)
    apply le_csInf ⟨m, hm⟩
    intro k hk'
    by_contra h
    exact hk k (not_le.mp h) hk'
  have hbin : ∀ x, bin x = if x = 0 then [0] else (Nat.digits 2 x).reverse := fun x => rfl
  let L : List ℕ := [0, 1, 2, 3, 4, 5, 10, 6, 7, 9, 14, 15, 16, 17, 18, 20, 12, 24, 8, 28, 26,
    30, 22, 33, 11, 21, 31, 32, 36, 37, 27, 35, 41, 13, 23, 40, 44, 38, 62, 46, 66, 19]
  have hcheck : ∀ n < 41, ∀ k ≤ L.getD (n + 1) 0,
      ((0 < k ∧ k ∉ L.take (n + 1) ∧
        ¬ (bin (k + (L.take (n + 1)).foldr max 0)).IsInfix ((L.take (n + 1)).flatMap bin)) ↔
        k = L.getD (n + 1) 0) := by
    decide +kernel
  have hstep : ∀ n < 41, next (L.take (n + 1)) = L.getD (n + 1) 0 := by
    intro n hn
    apply hnext
    · simp [L]
    · exact (hcheck n hn _ le_rfl).mpr rfl
    · intro k hk hP
      have := (hcheck n hn k hk.le).mp hP
      omega
  have htake : ∀ n < 42, L.take (n + 1) = L.take n ++ [L.getD n 0] := by
    decide
  have hpre : ∀ n ≤ 42, pre n = L.take n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      have ih := ih (by omega)
      show pre n ++ [next (pre n)] = _
      rw [ih, htake n (by omega)]
      congr 2
      rcases n with _ | n
      · simp [next, L]
      · exact hstep n (by omega)
  have hval' : ∀ m < 21, 0 < m → ∃ n < 41, L.getD (n + 1) 0 = m := by
    decide
  have hval : ∀ m : ℕ, 0 < m → m ≤ 20 → ∃ n < 41, L.getD (n + 1) 0 = m :=
    fun m hm hm20 => hval' m (by omega) hm
  intro m hm hm20
  obtain ⟨n, hn, hnm⟩ := hval m hm hm20
  refine ⟨n, ?_⟩
  show next (pre (n + 1)) = m
  rw [hpre (n + 1) (by omega), hstep n hn, hnm]
