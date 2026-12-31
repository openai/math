module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Branch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Positive

/-!
Covariance of the matrix cost under averaging.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Pin

variable {M : ModeAlg} {ι : Type} [Fintype ι] {D : ℝ}

def diffCost (g X Y : M.Sq ι) : M.Sq ι →ₗ[ℝ] ℝ where
  toFun h :=
    M.eval g X * M.eval h Y + M.eval h X * M.eval g Y -
    M.a⁻¹ * (M.tr (g*X*h*Y) + M.tr (h*X*g*Y))
  map_add' := by
    intro h k
    simp [M.add_eval, Matrix.mul_add, Matrix.add_mul]
    ring
  map_smul' := by
    intro r h
    simp [M.smul_eval]
    ring

lemma cost_expand (g h X Y : M.Sq ι) :
    M.cost (g+h) X Y = M.cost g X Y + diffCost g X Y h + M.cost h X Y := by
  simp [diffCost, ModeAlg.cost, M.add_eval, Matrix.mul_add, Matrix.add_mul]
  ring

lemma covar (hD : M.a ≤ D) {x} {Y : M.Sq ι} (hy : M.PSD (Y-M.square x))
    {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (u : I → M.Sq ι) (g : M.Sq ι)
    (hu : ∀ i, (u i - g).IsHermitian)
    (hz : ∑ i, w i • (u i - g) = 0) :
    ∑ i, w i * M.cost (u i) (M.square x) Y ≤
      (∑ i, w i) * M.cost g (M.square x) Y -
      ∑ i, toll D (w i) (M.eval (u i - g) (M.square x)) (M.eval (u i - g) Y) := by
  let X := M.square x
  let d := diffCost g X Y
  have hd : ∑ i, w i * d (u i - g) = 0 := by
    simpa using congrArg d hz
  conv_rhs =>
    lhs
    rw [← add_zero ((∑ i, w i) * _), ← hd, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [toll, ← mul_add, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  have hi := cost_expand g (u i - g) (M.square x) Y
  rw [add_sub_cancel] at hi
  rw [hi, sub_eq_add_neg]
  apply add_le_add (le_refl _)
  rw [ModeAlg.cost, neg_sub, div_eq_inv_mul]
  apply sub_le_sub_left
  exact mul_le_mul (inv_anti₀ M.a_pos hD) (M.eval_sq_le_tr (hu i) hy)
    (sq_nonneg _) (inv_nonneg.mpr M.a_pos.le)

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin
