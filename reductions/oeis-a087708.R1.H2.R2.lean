import OMAReductions.R_oeis_a087708_R1

-- Reduction oeis-a087708.R1.H2.R2 of step oeis-a087708.R1.H2
-- Credit: @survexman

/-!
# The four classes 22, 26, 29, 38 (mod 81), refined to residues mod 3^8 = 6561

On the orbit of `x ↦ (5/3)·⌈x⌉` the ceilings follow `c ↦ (5c + 2)/3` in `ℕ`, and the next
iterate is an integer exactly when the current ceiling is a multiple of 3. Writing
`n = 3^8·q + r` with `r = n % 6561`, the part `5^k·3^(8-k)·q` of the `k`-th iterate stays an
integer for `k ≤ 8`, so the first eight steps depend only on `r`:
`iter n k = 5^k·3^(8-k)·q + iter r k`. Hence if one of the first eight ceilings of the
orbit of `r` is divisible by 3, every `n ≡ r (mod 6561)` reaches an integer, and that integer
exceeds `n` because `iter n k ≥ (5/3)^k·n`.

Of the `4·81 = 324` residues mod 6561 lying over the classes 22, 26, 29, 38 (mod 81), this settles
260 (checked by `decide`). The 64 residues that survive eight steps are left, sixteen per class:

* `H1`: the sixteen surviving residues over `n ≡ 22 (mod 81)`;
* `H2`: the sixteen over `n ≡ 26 (mod 81)`;
* `H3`: the sixteen over `n ≡ 29 (mod 81)`;
* `H4`: the sixteen over `n ≡ 38 (mod 81)`.

Each hypothesis is the original statement on a set of density `16/6561`, a quarter of the
remaining density of the step. Numerically (`n < 30000`) every `n` in these classes reaches an
integer within 21 steps; the number of steps needed is unbounded, so no fixed modulus settles
the step on its own.
-/

namespace OMA.R_oeis_a087708_R1_H2_R2

/-- The residues mod 6561 over `n ≡ 22 (mod 81)` that survive the first eight steps. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
  n % 6561 ∈ ([346, 589, 670, 1318, 1399, 1642, 2776, 2857, 3100, 3262, 3829, 4720, 5287, 5449,
    5692, 5773] : List ℕ) →
  ∃ k : ℕ, (OMA.S_oeis_a087708.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087708.iter n k

/-- The residues mod 6561 over `n ≡ 26 (mod 81)` that survive the first eight steps. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n →
  n % 6561 ∈ ([107, 188, 1322, 1565, 1646, 2294, 2375, 2618, 3752, 3833, 4076, 4238, 4805, 5696,
    6263, 6425] : List ℕ) →
  ∃ k : ℕ, (OMA.S_oeis_a087708.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087708.iter n k

/-- The residues mod 6561 over `n ≡ 29 (mod 81)` that survive the first eight steps. -/
def H3 : Prop := ∀ n : ℕ, 1 ≤ n →
  n % 6561 ∈ ([353, 515, 758, 839, 1973, 2216, 2297, 2945, 3026, 3269, 4403, 4484, 4727, 4889,
    5456, 6347] : List ℕ) →
  ∃ k : ℕ, (OMA.S_oeis_a087708.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087708.iter n k

/-- The residues mod 6561 over `n ≡ 38 (mod 81)` that survive the first eight steps. -/
def H4 : Prop := ∀ n : ℕ, 1 ≤ n →
  n % 6561 ∈ ([38, 200, 443, 524, 1658, 1901, 1982, 2630, 2711, 2954, 4088, 4169, 4412, 4574,
    5141, 6032] : List ℕ) →
  ∃ k : ℕ, (OMA.S_oeis_a087708.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087708.iter n k

lemma ceil_ft (c : ℕ) : ⌈(5 / 3 : ℚ) * (c : ℚ)⌉ = (((5 * c + 2) / 3 : ℕ) : ℤ) := by
  rw [Int.ceil_eq_iff]
  have h1 : 3 * ((5 * c + 2) / 3) ≤ 5 * c + 2 := Nat.mul_div_le _ _
  have h2 : 5 * c ≤ 3 * ((5 * c + 2) / 3) := by omega
  generalize (5 * c + 2) / 3 = m at h1 h2 ⊢
  have h1' : (3 : ℚ) * (m : ℚ) ≤ 5 * c + 2 := by exact_mod_cast h1
  have h2' : (5 : ℚ) * c ≤ 3 * (m : ℚ) := by exact_mod_cast h2
  have e : (((m : ℕ) : ℤ) : ℚ) = (m : ℚ) := by norm_cast
  rw [e]
  constructor <;> linarith

lemma ceil_iter (r k : ℕ) :
    ⌈OMA.S_oeis_a087708.iter r k⌉ = ((((fun c : ℕ => (5 * c + 2) / 3)^[k] r : ℕ)) : ℤ) := by
  induction k with
  | zero => simp [OMA.S_oeis_a087708.iter]
  | succ k ih =>
    simp only [OMA.S_oeis_a087708.iter]
    rw [ih, Function.iterate_succ_apply']
    have := ceil_ft ((fun c : ℕ => (5 * c + 2) / 3)^[k] r)
    simpa using this

lemma iter_succ_cc (r k : ℕ) : OMA.S_oeis_a087708.iter r (k + 1)
    = (5 / 3 : ℚ) * ((((fun c : ℕ => (5 * c + 2) / 3)^[k] r : ℕ)) : ℚ) := by
  simp only [OMA.S_oeis_a087708.iter]
  rw [ceil_iter]
  simp

lemma iter_shift (J q r : ℕ) : ∀ k, k ≤ J →
    OMA.S_oeis_a087708.iter (3 ^ J * q + r) k
      = (((5 ^ k * 3 ^ (J - k) * q : ℕ)) : ℚ) + OMA.S_oeis_a087708.iter r k := by
  intro k
  induction k with
  | zero => intro _; simp [OMA.S_oeis_a087708.iter]
  | succ k ih =>
    intro hk
    have h := ih (by omega)
    obtain ⟨j, rfl⟩ : ∃ j, J = k + 1 + j := ⟨J - (k + 1), by omega⟩
    have e1 : k + 1 + j - k = j + 1 := by omega
    have e2 : k + 1 + j - (k + 1) = j := by omega
    rw [e1] at h
    rw [e2]
    simp only [OMA.S_oeis_a087708.iter]
    rw [h]
    have : ⌈(((5 ^ k * 3 ^ (j + 1) * q : ℕ)) : ℚ) + OMA.S_oeis_a087708.iter r k⌉
        = ((5 ^ k * 3 ^ (j + 1) * q : ℕ) : ℤ) + ⌈OMA.S_oeis_a087708.iter r k⌉ := by
      rw [add_comm, Int.ceil_add_natCast, add_comm]
    rw [this]
    push_cast
    ring

lemma iter_ge (n : ℕ) : ∀ k, (n : ℚ) * (5 / 3 : ℚ) ^ k ≤ OMA.S_oeis_a087708.iter n k := by
  intro k
  induction k with
  | zero => simp [OMA.S_oeis_a087708.iter]
  | succ k ih =>
    simp only [OMA.S_oeis_a087708.iter]
    have := Int.le_ceil (OMA.S_oeis_a087708.iter n k)
    rw [pow_succ]
    nlinarith

lemma reach_of_cert (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : k < 8)
    (hd : 3 ∣ (fun c : ℕ => (5 * c + 2) / 3)^[k] (n % 6561)) :
    ∃ k : ℕ, (OMA.S_oeis_a087708.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087708.iter n k := by
  refine ⟨k + 1, ?_, ?_⟩
  · have hsplit : n = 3 ^ 8 * (n / 6561) + n % 6561 := by
      have := Nat.div_add_mod n 6561; norm_num; omega
    obtain ⟨t, ht⟩ := hd
    have e := iter_shift 8 (n / 6561) (n % 6561) (k + 1) (by omega)
    rw [← hsplit, iter_succ_cc (n % 6561), ht] at e
    have e' : OMA.S_oeis_a087708.iter n (k + 1)
        = ((5 ^ (k + 1) * 3 ^ (8 - (k + 1)) * (n / 6561) + 5 * t : ℕ) : ℚ) := by
      rw [e]; push_cast; ring
    rw [e']
    exact Rat.den_natCast _
  · have h := iter_ge n (k + 1)
    have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
    have hp : (1 : ℚ) < (5 / 3 : ℚ) ^ (k + 1) := one_lt_pow₀ (by norm_num) (by omega)
    nlinarith

lemma cert22 : ∀ t < 81, 22 + 81 * t ∈ ([346, 589, 670, 1318, 1399, 1642, 2776, 2857, 3100,
    3262, 3829, 4720, 5287, 5449, 5692, 5773] : List ℕ) ∨
    ∃ k < 8, 3 ∣ (fun c : ℕ => (5 * c + 2) / 3)^[k] (22 + 81 * t) := by decide

lemma cert26 : ∀ t < 81, 26 + 81 * t ∈ ([107, 188, 1322, 1565, 1646, 2294, 2375, 2618, 3752,
    3833, 4076, 4238, 4805, 5696, 6263, 6425] : List ℕ) ∨
    ∃ k < 8, 3 ∣ (fun c : ℕ => (5 * c + 2) / 3)^[k] (26 + 81 * t) := by decide

lemma cert29 : ∀ t < 81, 29 + 81 * t ∈ ([353, 515, 758, 839, 1973, 2216, 2297, 2945, 3026,
    3269, 4403, 4484, 4727, 4889, 5456, 6347] : List ℕ) ∨
    ∃ k < 8, 3 ∣ (fun c : ℕ => (5 * c + 2) / 3)^[k] (29 + 81 * t) := by decide

lemma cert38 : ∀ t < 81, 38 + 81 * t ∈ ([38, 200, 443, 524, 1658, 1901, 1982, 2630, 2711,
    2954, 4088, 4169, 4412, 4574, 5141, 6032] : List ℕ) ∨
    ∃ k < 8, 3 ∣ (fun c : ℕ => (5 * c + 2) / 3)^[k] (38 + 81 * t) := by decide

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087708_R1.H2 := by
  intro h1 h2 h3 h4 n hn hcls
  have ht : n % 6561 / 81 < 81 := by omega
  rcases hcls with h | h | h | h
  · have hr : n % 6561 = 22 + 81 * (n % 6561 / 81) := by omega
    rcases cert22 _ ht with hm | ⟨k, hk, hd⟩
    · exact h1 n hn (hr ▸ hm)
    · exact reach_of_cert n hn k hk (hr ▸ hd)
  · have hr : n % 6561 = 26 + 81 * (n % 6561 / 81) := by omega
    rcases cert26 _ ht with hm | ⟨k, hk, hd⟩
    · exact h2 n hn (hr ▸ hm)
    · exact reach_of_cert n hn k hk (hr ▸ hd)
  · have hr : n % 6561 = 29 + 81 * (n % 6561 / 81) := by omega
    rcases cert29 _ ht with hm | ⟨k, hk, hd⟩
    · exact h3 n hn (hr ▸ hm)
    · exact reach_of_cert n hn k hk (hr ▸ hd)
  · have hr : n % 6561 = 38 + 81 * (n % 6561 / 81) := by omega
    rcases cert38 _ ht with hm | ⟨k, hk, hd⟩
    · exact h4 n hn (hr ▸ hm)
    · exact reach_of_cert n hn k hk (hr ▸ hd)

end OMA.R_oeis_a087708_R1_H2_R2
