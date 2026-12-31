module

public import OAI.NumberTheory.Langlands.UDiff
public import OAI.NumberTheory.Langlands.CompactLieBasic
import OAI.NumberTheory.Langlands.MatLie.Graph
import OAI.Analysis.Langlands.Frobenius

/-!
# Differentiating unitary representations
-/

open scoped InnerProductSpace Matrix ContDiff

public section

namespace OAI.NumberTheory.Langlands.URep

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G] (X : URep G)

open LieAlg
attribute [local instance 100] LieRing.ofAssociativeRing

open scoped Analysis.Langlands.Frobenius
open MatLie

lemma ρ_exp (x : LieAlg G) : X.ρ (exp x) = NormedSpace.exp (X.diff x) := by
  refine Classical.epsilon_spec (p := fun d :
      LieAlg G →ₗ⁅ℝ⁆ Matrix (Fin X.dim) (Fin X.dim) ℂ ↦
    ∀ y, X.ρ (exp y) = NormedSpace.exp (d y)) ?_ x
  let f : G →ₜ* Matrix (Fin X.dim) (Fin X.dim) ℂ := ⟨X.ρ, X.continuous_ρ⟩
  exact exists_lift LieHom.id Function.injective_id f
    (fun y ↦ one_parameter (f.comp (expParam y)))

lemma diff_skew (x : LieAlg G) : (X.diff x)ᴴ = -X.diff x := by
  change star _ = _
  apply curve_injective
  intro t
  rw [smul_neg, show t • star (X.diff x) = star (t • X.diff x) by rw [star_smul, star_trivial t],
    ← NormedSpace.star_exp]
  rw [← map_smul, ← map_neg, ← X.ρ_exp, ← X.ρ_exp, exp_neg, X.ρ_inv]
  rfl

lemma diff_Ad (g : G) (x : LieAlg G) :
    X.diff (Ad g x) = X.ρ g * X.diff x * X.ρ g⁻¹ :=
  differential_Ad X.ρ X.diff X.ρ_exp g x

lemma act_exp (x : LieAlg G) (v : X.Space) :
    X.act (exp x) v = NormedSpace.exp (X.diffAct x) v := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin X.dim)
  have h : Continuous L :=
    L.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  change L (X.ρ (exp x)) v = NormedSpace.exp (L (X.diff x)) v
  rw [X.ρ_exp, NormedSpace.map_exp L h]

lemma diffAct_skew (x : LieAlg G) : star (X.diffAct x) = -X.diffAct x := by
  have h : star (X.diff x) = -X.diff x := X.diff_skew x
  rw [diffAct_apply, ← map_star, h, map_neg]

lemma inner_diffAct (x : LieAlg G) (v w : X.Space) :
    ⟪X.diffAct x v, w⟫_ℂ = -⟪v, X.diffAct x w⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, diffAct_skew,
    neg_apply, inner_neg_right]

lemma diffAct_Ad (g : G) (x : LieAlg G) (v : X.Space) :
    X.diffAct (Ad g x) v = X.act g (X.diffAct x (X.act g⁻¹ v)) := by
  rw [diffAct_apply, diff_Ad, map_mul, map_mul]
  rfl

private lemma cd_rho (g : G) :
    ContDiff ℝ ω (fun x ↦ X.ρ (g * exp x)) := by
  simp only [map_mul, ρ_exp]
  exact contDiff_const.mul
    (contDiff_exp.comp X.diff.toLinearMap.toContinuousLinearMap.contDiff)

private lemma deriv_rho (g : G) (x : LieAlg G) :
    HasDerivAt (fun t : ℝ ↦ X.ρ (g * exp (t • x))) (X.ρ g * X.diff x) 0 := by
  simp only [map_mul, ρ_exp, map_smul]
  exact (hasDerivAt_curve _).const_mul _

lemma contDiff_coeff (i j : Fin X.dim) (g : G) :
    ContDiff ℝ ω (fun x ↦ X.coeff i j (g * exp x)) :=
  (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.comp (X.cd_rho g)

lemma hasDerivAt_coeff (i j : Fin X.dim) (g : G) (x : LieAlg G) :
    HasDerivAt (fun t : ℝ ↦ X.coeff i j (g * exp (t • x)))
      ((X.ρ g * X.diff x) i j) 0 :=
  (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    0 (X.deriv_rho g x)

private noncomputable def eval (v : X.Space) :
    Matrix (Fin X.dim) (Fin X.dim) ℂ →L[ℝ] X.Space :=
  (((LinearMap.applyₗ v).comp Matrix.toEuclideanLin.toLinearMap).restrictScalars ℝ)
    |>.toContinuousLinearMap

lemma contDiff_act (g : G) (v : X.Space) :
    ContDiff ℝ ω (fun x ↦ X.act (g * exp x) v) :=
  (X.eval v).contDiff.comp (X.cd_rho g)

lemma hasDerivAt_act (g : G) (x : LieAlg G) (v : X.Space) :
    HasDerivAt (fun t : ℝ ↦ X.act (g * exp (t • x)) v)
      (X.act g (X.diffAct x v)) 0 := by
  have h := (X.eval v).hasFDerivAt.comp_hasDerivAt 0 (X.deriv_rho g x)
  change HasDerivAt _ (Matrix.toEuclideanCLM (𝕜 := ℂ) (X.ρ g * X.diff x) v) 0 at h
  rw [map_mul] at h
  exact h

end OAI.NumberTheory.Langlands.URep
