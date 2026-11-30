import OMAStatements.S_oeis_a374379

-- Reduction oeis-a374379.R1 of A374379: a(1) = 1, a(2) = 2. Let i = a(n-2), j = a(n-1), then for n > 2 a(n) is the least novel k such that rad(k) !| rad(i*j) whereas rad(
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Injectivity on n ≥ 1 and the value 1 are proved here; what is left is that every prime and
-- every composite number occurs, and that the primes occur in increasing order.

namespace OMA.R_oeis_a374379_R1

open OMA.S_oeis_a374379

/-- Every prime occurs in A374379. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA374379 a → ∀ p : ℕ, p.Prime → ∃ n, 1 ≤ n ∧ a n = p

/-- Every composite number occurs in A374379. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA374379 a → ∀ m : ℕ, 1 < m → ¬ m.Prime → ∃ n, 1 ≤ n ∧ a n = m

/-- The primes occur in A374379 in increasing order. -/
def H3 : Prop :=
  ∀ a : ℕ → ℕ, IsA374379 a →
    ∀ i j : ℕ, 1 ≤ i → i < j → (a i).Prime → (a j).Prime → a i < a j

theorem inj (a : ℕ → ℕ) (ha : IsA374379 a) : Set.InjOn a {n | 1 ≤ n} := by
  obtain ⟨h1, h2, hrec⟩ := ha
  have key : ∀ x y : ℕ, 1 ≤ x → x < y → a x ≠ a y := by
    intro x y hx hxy
    by_cases hy : 3 ≤ y
    · exact ((hrec y hy).1.2.1 x hx hxy)
    · have hy2 : y = 2 := by omega
      have hx1 : x = 1 := by omega
      subst hy2; subst hx1
      rw [h1, h2]; decide
  intro x hx y hy hxy
  simp only [Set.mem_setOf_eq] at hx hy
  rcases lt_trichotomy x y with h | h | h
  · exact absurd hxy (key x y hx h)
  · exact h
  · exact absurd hxy.symm (key y x hy h)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a374379.main := by
  intro hP hC hO a ha
  refine ⟨⟨inj a ha, ?_⟩, hO a ha⟩
  intro m hm
  by_cases h1 : m = 1
  · exact ⟨1, le_refl 1, by rw [ha.1, h1]⟩
  · by_cases hp : m.Prime
    · exact hP a ha m hp
    · exact hC a ha m (by omega) hp

end OMA.R_oeis_a374379_R1
