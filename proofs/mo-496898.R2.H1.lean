import OMAReductions.R_mo_496898_R2

-- Step mo-496898.R2.H1: hypothesis H1 of reduction mo-496898.R2
-- Credit: @survexman
-- H1 := ∀ (n x m : ℕ) (b : ℕ → ℕ), 0 < m →     (∀ j < n, 1 < x + b j) →     ∃ d : ℕ, 0 < d ∧ m ∣ d ∧       ∀ t : ℕ, 0 < t → ∀ j < n,         1 < (x + t * d) + b j ∧ ¬ Nat.Prime ((x + t * d) + b j)

theorem OMA.solution : OMA.R_mo_496898_R2.H1 := by
  intro n x m b hm hb
  refine ⟨m * ∏ j ∈ Finset.range n, (x + b j), Nat.mul_pos hm (Finset.prod_pos fun j hj =>
    lt_trans Nat.zero_lt_one (hb j (Finset.mem_range.mp hj))), dvd_mul_right _ _, ?_⟩
  intro t ht j hj
  have hP : 0 < ∏ j ∈ Finset.range n, (x + b j) := Finset.prod_pos fun j hj =>
    lt_trans Nat.zero_lt_one (hb j (Finset.mem_range.mp hj))
  have hdiv : (x + b j) ∣ t * (m * ∏ j ∈ Finset.range n, (x + b j)) :=
    Dvd.dvd.mul_left (Dvd.dvd.mul_left
      (Finset.dvd_prod_of_mem (fun k => x + b k) (Finset.mem_range.mpr hj)) _) _
  have hproper : x + b j < (x + t * (m * ∏ j ∈ Finset.range n, (x + b j))) + b j := by
    have := Nat.mul_pos ht (Nat.mul_pos hm hP)
    omega
  refine ⟨(hb j hj).trans hproper, fun hp => ?_⟩
  have hsum : (x + b j) ∣ (x + t * (m * ∏ j ∈ Finset.range n, (x + b j))) + b j := by
    have := dvd_add (dvd_refl (x + b j)) hdiv
    rwa [show x + b j + t * (m * ∏ j ∈ Finset.range n, (x + b j)) =
      (x + t * (m * ∏ j ∈ Finset.range n, (x + b j))) + b j by ring] at this
  exact hproper.ne ((Nat.dvd_prime_two_le hp (hb j hj)).mp hsum)
