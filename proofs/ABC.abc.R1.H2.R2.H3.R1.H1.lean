import OMAReductions.R_ABC_abc_R1_H2_R2_H3_R1

theorem OMA.solution : OMA.R_ABC_abc_R1_H2_R2_H3_R1.H1 := by
  intro u v hu huv hcop
  show Nat.gcd (2 * u * v) (v ^ 2 - u ^ 2) ∣ 2 ∧
    Nat.gcd (2 * u * v) (v ^ 2 - u ^ 2) ∣ v ^ 2 + u ^ 2
  have hle : u ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left huv.le 2
  have hsum : v ^ 2 = (v ^ 2 - u ^ 2) + u ^ 2 := (Nat.sub_add_cancel hle).symm
  have hsum' : v ^ 2 + u ^ 2 = (v ^ 2 - u ^ 2) + 2 * u ^ 2 := by omega
  have hdiff : u ^ 2 = v ^ 2 - (v ^ 2 - u ^ 2) := by omega
  have h1 : Nat.gcd (2 * u * v) (v ^ 2 - u ^ 2) ∣ 2 * u * v := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (2 * u * v) (v ^ 2 - u ^ 2) ∣ v ^ 2 - u ^ 2 := Nat.gcd_dvd_right _ _
  generalize Nat.gcd (2 * u * v) (v ^ 2 - u ^ 2) = g at h1 h2 ⊢
  have cu : Nat.Coprime g u := by
    apply Nat.Coprime.symm
    have du : Nat.gcd u g ∣ u := Nat.gcd_dvd_left _ _
    have dg : Nat.gcd u g ∣ g := Nat.gcd_dvd_right _ _
    have dv2 : Nat.gcd u g ∣ v ^ 2 := by
      rw [hsum]
      exact dvd_add (dg.trans h2) (du.trans (Dvd.intro_left _ (by ring)))
    have : Nat.Coprime u (v ^ 2) := Nat.Coprime.pow_right 2 hcop
    exact Nat.eq_one_of_dvd_coprimes this du dv2
  have cv : Nat.Coprime g v := by
    apply Nat.Coprime.symm
    have dv : Nat.gcd v g ∣ v := Nat.gcd_dvd_left _ _
    have dg : Nat.gcd v g ∣ g := Nat.gcd_dvd_right _ _
    have du2 : Nat.gcd v g ∣ u ^ 2 := by
      rw [hdiff]
      exact Nat.dvd_sub (dv.trans (Dvd.intro_left _ (by ring))) (dg.trans h2)
    have : Nat.Coprime v (u ^ 2) := Nat.Coprime.pow_right 2 hcop.symm
    exact Nat.eq_one_of_dvd_coprimes this dv du2
  have g2 : g ∣ 2 := by
    have h3 : g ∣ 2 * u := cv.dvd_of_dvd_mul_right h1
    exact cu.dvd_of_dvd_mul_right h3
  refine ⟨g2, ?_⟩
  rw [hsum']
  exact dvd_add h2 (Dvd.dvd.mul_right g2 _)
