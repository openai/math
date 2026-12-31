module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.BlueprintGrowth
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.MatrixBase

/-!
# Equal-weight isometric repetition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix

variable (M : ModeAlg) {ι κ : Type} {n : ℕ} (e : ι ≃ κ × Fin n)

lemma fan_apply (i j) :
    M.fan e i j = (Real.sqrt n)⁻¹ • M.eye _ (e i).1 j := by
  classical
  rw [ModeAlg.fan, Matrix.smul_apply, conjTranspose_apply, M.entry_apply, M.eye_apply]
  by_cases h : (e i).1 = j
  · subst j; simp
  · simp [h,Ne.symm h]

lemma fan_isometry [Fintype ι] [Fintype κ] (hn : 0 < n) :
    (M.fan e)ᴴ * M.fan e = M.eye _ := by
  have he : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ := by
    rw [← _root_.mul_inv_rev, Real.mul_self_sqrt (by positivity)]
  ext i j : 1
  rw [mul_apply, ← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, M.fan_apply, Equiv.apply_symm_apply, star_smul, star_trivial,
    smul_mul_assoc, mul_smul_comm, smul_smul, he,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, mul_inv_cancel₀ (by positivity : (n : ℝ) ≠ 0), one_smul]
  change ((M.eye κ)ᴴ * M.eye κ) i j = _
  rw [M.conjTranspose_eye, M.mul_eye]

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg
