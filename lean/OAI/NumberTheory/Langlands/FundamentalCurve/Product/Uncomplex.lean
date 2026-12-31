module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! Embed complex tensors into real tensors. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Product

open TensorProduct Complex

section
variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

private def iMap (X : Type*) [AddCommGroup X] [Module ℂ X] : X →ₗ[ℝ] X :=
  I • LinearMap.id

private def projT : X →ₗ[ℝ] Y →ₗ[ℝ] X ⊗[ℝ] Y :=
  TensorProduct.mk ℝ X Y - (TensorProduct.mk ℝ X Y).compl₁₂ (iMap X) (iMap Y)

private theorem projTi (x : X) (y : Y) : projT (I • x) y = projT x (I • y) := by
  change _ ⊗ₜ[ℝ] _ - (I • I • x) ⊗ₜ _ = _ ⊗ₜ[ℝ] _ - _ ⊗ₜ (I • I • y)
  simp only [smul_smul, I_mul_I, neg_smul, one_smul, neg_tmul, tmul_neg, sub_neg_eq_add]
  exact add_comm _ _

private theorem projTz (z : ℂ) (x : X) (y : Y) : projT (z • x) y = projT x (z • y) := by
  rw [← re_add_im z]
  simp only [add_smul, mul_smul, ← coe_algebraMap, algebraMap_smul, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, projTi]

/-- Real component embedding, without normalization (scales squared lengths by two). -/
def uncomplex : X ⊗[ℂ] Y →+ X ⊗[ℝ] Y :=
  TensorProduct.liftAddHom {
    toFun x := (projT x).toAddMonoidHom
    map_zero' := by rw [map_zero]; rfl
    map_add' x y := by rw [map_add]; rfl
  } projTz

theorem uncomplex_tmul (x : X) (y : Y) :
    uncomplex (x ⊗ₜ y) =
      (x ⊗ₜ[ℝ] y - (I • x) ⊗ₜ[ℝ] (I • y)) := by rfl

variable {X' Y' : Type*} [AddCommGroup X'] [Module ℂ X'] [AddCommGroup Y'] [Module ℂ Y']

theorem map_uncomplex (f : X →ₗ[ℂ] X') (g : Y →ₗ[ℂ] Y') (z) :
    TensorProduct.map (f.restrictScalars ℝ) (g.restrictScalars ℝ) (uncomplex z) =
      uncomplex (TensorProduct.map f g z) := by
  induction z with
  | tmul x y => simp [uncomplex_tmul]
  | add _ _ hx hy => simp only [map_add, hx, hy]

end

attribute [local instance low] InnerProductSpace.complexToReal
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

private theorem compute (x x' : X) (y y' : Y) :
    inner ℝ (x ⊗ₜ[ℝ] y - (I • x) ⊗ₜ[ℝ] (I • y))
      (x' ⊗ₜ[ℝ] y' - (I • x') ⊗ₜ[ℝ] (I • y')) =
        2 * (inner ℂ x x' * inner ℂ y y').re := by
  have reℂ (z : ℂ) : RCLike.re z = z.re := rfl
  simp only [reℂ, inner_sub_left, inner_sub_right, inner_tmul, real_inner_eq_re_inner,
    inner_smul_left, inner_smul_right, mul_re, mul_im, conj_re, conj_im, I_re, I_im]
  ring

theorem inner_uncomplex (z z' : X ⊗[ℂ] Y) :
    inner ℝ (uncomplex z) (uncomplex z') = 2 * (inner ℂ z z').re := by
  induction z with
  | add _ _ h h' => rw [map_add, inner_add_left, inner_add_left, add_re, mul_add, h, h']
  | tmul x y =>
    induction z' with
    | add _ _ h h' => rw [map_add, inner_add_right, inner_add_right, add_re, mul_add, h, h']
    | tmul x' y' =>
      rw [inner_tmul, uncomplex_tmul, uncomplex_tmul]
      exact compute ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Product
