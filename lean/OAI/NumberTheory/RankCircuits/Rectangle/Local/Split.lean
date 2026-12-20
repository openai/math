module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Axes

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

lemma X_in (j) : P.X j ∈ box P.pi (P.U ^ (P.e j)) := by
  obtain ⟨a,b,_,_,e⟩ := P.X_eq j
  exact mem_box.mpr ⟨a,-b,by rw [e]; ring⟩

lemma pi_in (j) : P.pi ∈ box (P.X j) (P.U ^ (P.e j)) := by
  rw [← P.box_switch (dvd_refl (P.X j))]
  exact box_right _ _

lemma U_in (j) : P.U ^ (P.e j) ∈ box (P.X j) P.pi := by
  rw [P.box_switch (dvd_refl (P.X j))]
  exact box_right _ _


variable {j k : Shift J}

lemma e_scale (i : ℕ) (e : k.val = j.val + i) :
    P.e j = P.e k * p.val^i := by
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  apply_fun (fun n : ℕ => (n:ℝ))
  · push_cast
    apply mul_right_cancel₀ P.μ_pos.ne'
    rw [P.e_mul, mul_right_comm (P.e k:ℝ), P.e_mul,
      show -j.val = -k.val + i by omega, zpow_add₀ hp, zpow_natCast]
    ring
  · exact_mod_cast Nat.cast_injective

lemma e_anti : Antitone P.e := by
  intro j k h
  change j.val ≤ k.val at h
  rw [P.e_scale (j := j) (k.val-j.val).toNat (show k.val = _ from by omega)]
  exact Nat.le_mul_of_pos_right _ (pow_pos p.property.pos _)

lemma mult_beta_X {i} (h : i.1 ≠ k) :
    mult (P.β i) (P.X k) = P.q ^ (P.e (max i.1 k)) := by
  have ne (σ) : i ≠ (k,σ) := fun e => h (congrArg Prod.fst e)
  rw [P.X_prod,mult_prod (fun σ _ => P.beta_beta (ne σ)),
      ← P.c_sum_ne i.1 i.2 k h, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl (fun σ _ => P.mult_beta_beta (ne σ))

variable [IsGalois ℚ K]

lemma mult_X_X (h : j < k) :
    mult (P.X j) (P.X k) = P.q ^ (Module.finrank ℚ K * P.e k) := by
  rw [P.X_prod,mult_comm,mult_prod (fun _ _ => (P.beta_X h.ne).symm)]
  calc
    _ = ∏ _ : Gal(K/ℚ), P.q ^ (P.e k) := Finset.prod_congr rfl (fun σ _ => by
      rw [mult_comm, P.mult_beta_X h.ne]
      simp [max_eq_right h.le])
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank, ← pow_mul, mul_comm]

lemma box_ext {R : Type} [CommRing R] {x y z : R} (h : y ∈ box x z)
    (e : mult x y = mult x z) (ne : mult x z ≠ 0) : box x y = box x z := by
  have le := box_le (box_left x z) h
  exact le_antisymm le (rix_one.mp (mul_right_cancel₀ ne (by
    rw [one_mul]; exact (rix_mul le le_top).trans e)))

/-- On the low shift, high factor measured in powers of u. -/
lemma box_lo (h : j < k) :
    box (P.X j) (P.X k) = box (P.X j) (P.U ^ (P.e k)) := by
  apply box_ext
  · exact box_le (box_mono dvd_rfl (pow_dvd_pow P.U (P.e_anti h.le)) (P.pi_in j))
      (box_right _ _) (P.X_in k)
  · rw [P.mult_X_X h, (P.X_U j).mult_pow, P.mult_X_U, pow_mul]
  · rw [(P.X_U j).mult_pow, P.mult_X_U]
    exact pow_ne_zero _ (pow_ne_zero _ P.q_ne)

/-- On a fat high shift, low factor measured in powers of p. -/
lemma box_hi (h : j < k) (N : ℕ) (hn : P.e k * N ≤ P.e j) :
    box (P.X k ^ N) (P.X j) = box (P.X k ^ N) P.pi := by
  have v := box_pow (P.U_in k) (show N+1 ≤ N+1 from le_rfl)
  rw [← pow_mul, pow_one] at v
  apply box_ext
  · exact box_le (box_right _ _) (Ideal.mem_of_dvd _ (pow_dvd_pow P.U hn) v) (P.X_in j)
  · rw [mult_comm, (P.X_X h.ne).mult_pow, P.mult_X_X h, mult_comm,
      (P.X_pi k).symm.mult_pow, mult_comm, P.mult_X_pi]
  · rw [mult_comm, (P.X_pi k).symm.mult_pow, mult_comm, P.mult_X_pi]
    exact pow_ne_zero _ (pow_ne_zero _ P.q_ne)

end OAI.NumberTheory.RankCircuits.WPrism
