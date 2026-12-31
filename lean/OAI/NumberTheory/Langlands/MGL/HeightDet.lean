module

public import OAI.NumberTheory.Langlands.MGL.Height
public import OAI.NumberTheory.Langlands.MGL.LocalDefs

/-!
# Local determinant-height bounds
-/

public section

namespace OAI.NumberTheory.Langlands.MGL

open scoped Matrix.Norms.Elementwise
set_option autoImplicit false

variable {K : Type} [NontriviallyNormedField K]

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K)

lemma det_norm_bound {x : ℝ} (hx : ∀ i j, ‖A i j‖ ≤ x) :
    ‖A.det‖ ≤ (Fintype.card ι).factorial * x ^ (Fintype.card ι) := by
  rw [Matrix.det_apply, ← Fintype.card_perm, ← nsmul_eq_mul, ← Finset.card_univ]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_card_nsmul
  intro σ _
  have e (c : K) : ‖Equiv.Perm.sign σ • c‖ = ‖c‖ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
  rw [e, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (by intros; positivity) (fun _ _ => hx ..)

lemma adjugate_norm_bound {x : ℝ} (hone : 1 ≤ x) (hx : ∀ i j, ‖A i j‖ ≤ x) :
    ‖A.adjugate‖ ≤ (Fintype.card ι).factorial * x ^ (Fintype.card ι) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hone
  refine (Matrix.norm_le_iff (by positivity)).mpr (fun i j ↦ ?_)
  rw [Matrix.adjugate_apply]
  apply det_norm_bound
  intro a b
  rw [Matrix.updateRow_apply]
  split
  · by_cases hb : b = i <;> simp [hb, hone, hx0]
  · exact hx ..

end

variable {n : ℕ} (g : MGL n K)

lemma height_mul_det_le :
    localHeight g * ‖g.val.det‖ ≤ n.factorial * (1 + ‖g.val‖) ^ (n+1) := by
  have hone : 1 ≤ 1 + ‖g.val‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hv : ‖g.val‖ ≤ 1 + ‖g.val‖ := le_add_of_nonneg_left zero_le_one
  have hd i j : ‖g.val i j‖ ≤ 1 + ‖g.val‖ := g.val.norm_entry_le_entrywise_sup_norm.trans hv
  have hm := det_norm_bound g.val hd
  have ha := adjugate_norm_bound g.val hone hd
  rw [Fintype.card_fin] at hm ha
  rw [pow_succ', mul_left_comm ((n.factorial : ℝ))]
  have e : g.val.det • (g⁻¹).val = g.val.adjugate := by
    have h := congrArg ((g⁻¹).val * ·) (g.val.mul_adjugate)
    simpa [← mul_assoc] using h.symm
  rw [localHeight, max_mul_of_nonneg _ _ (norm_nonneg _),
    max_mul_of_nonneg _ _ (norm_nonneg _)]
  refine max_le (mul_le_mul hone hm (norm_nonneg _) (by positivity)) (max_le
    (mul_le_mul hv hm (norm_nonneg _) (by positivity)) ?_)
  rw [mul_comm, ← norm_smul, e]
  exact ha.trans (le_mul_of_one_le_left (by positivity) hone)

variable [LocalFld K]

lemma height_mul_detNorm_le :
    localHeight g * detNorm g ≤
      n.factorial ^ absDegree K * (1 + ‖g.val‖) ^ ((n+1)*absDegree K) := by
  have hpow := pow_le_pow_left₀ (mul_nonneg (localHeight_nonneg g) (norm_nonneg _))
    (height_mul_det_le g) (absDegree K)
  rw [mul_pow, mul_pow, ← pow_mul, ← coe_modulus] at hpow
  exact (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (one_le_localHeight _) (absDegree_pos K).ne') (detNorm_pos g).le).trans hpow

/-- Trade determinant powers against height growth, producing polynomial
growth in the underlying matrix. -/
lemma height_detNorm_bound (n : ℕ) (K : Type) [NontriviallyNormedField K] [LocalFld K]
    (d : ℕ) {t : ℝ} (ht : d ≤ t) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ g : MGL n K,
      localHeight g ^ d * detNorm g ^ t ≤ C * (1 + ‖g.val‖) ^ k := by
  refine ⟨((n+1)*absDegree K) * ⌈t⌉₊, (n.factorial ^ absDegree K) ^ ⌈t⌉₊, by positivity,
    fun g ↦ ?_⟩
  have hh := localHeight_nonneg g
  have hd := (detNorm_pos g).le
  have ht0 : 0 ≤ t := (Nat.cast_nonneg _).trans ht
  rw [pow_mul _ _ ⌈t⌉₊, ← mul_pow, ← Real.rpow_natCast _ d]
  apply (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_localHeight g) ht)
    (Real.rpow_nonneg hd _)).trans
  rw [← Real.mul_rpow hh hd]
  apply (Real.rpow_le_rpow (mul_nonneg hh hd) (height_mul_detNorm_le g) ht0).trans
  rw [← Real.rpow_natCast _ ⌈t⌉₊]
  apply Real.rpow_le_rpow_of_exponent_le _ (Nat.le_ceil t)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by exact_mod_cast n.factorial_pos))
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))

end OAI.NumberTheory.Langlands.MGL
