module
public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.Analysis.Calculus.FDeriv.Affine
public import Mathlib.Topology.Algebra.ContinuousAffineEquiv

namespace OAI

/-!
# Elementary affine lemmas for change of coordinates
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe.Degree.ChangeOfVariables

open scoped ContDiff
open Function

variable {X X' Y Y' : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']

def linearPart (e : X ≃ᴬ[ℝ] Y) : X ≃L[ℝ] Y where
  __ := e.linear
  continuous_toFun := e.toContinuousAffineMap.contLinear.continuous
  continuous_invFun := e.symm.toContinuousAffineMap.contLinear.continuous

theorem hasFDerivAt_linearPart (e : X ≃ᴬ[ℝ] Y) (x : X) :
    HasFDerivAt e (linearPart e : X →L[ℝ] Y) x :=
  e.toContinuousAffineMap.hasFDerivAt

theorem contDiff_affineEquiv (e : X ≃ᴬ[ℝ] Y) : ContDiff ℝ ∞ e :=
  e.toContinuousAffineMap.contDiff

theorem linearPart_sub (e : X ≃ᴬ[ℝ] Y) (x y : X) :
    linearPart e (x - y) = e x - e y :=
  e.toContinuousAffineMap.contLinear_map_vsub x y

theorem fderiv_square {f : X → Y} {f' : X' → Y'}
    (u : X ≃ᴬ[ℝ] X') (v : Y ≃ᴬ[ℝ] Y')
    (h : ∀ x, v (f x) = f' (u x))
    (x z : X) :
    linearPart v (fderiv ℝ f x z) = fderiv ℝ f' (u x) (linearPart u z) := by
  have hdiff : DifferentiableAt ℝ f x ↔ DifferentiableAt ℝ f' (u x) := by
    constructor
    · intro hf
      rw [show f' = v ∘ f ∘ u.symm from funext fun y => by
        simp only [comp_apply, h, ContinuousAffineEquiv.apply_symm_apply]]
      refine DifferentiableAt.comp _ (hasFDerivAt_linearPart _ _).differentiableAt ?_
      refine DifferentiableAt.comp _ ?_ (hasFDerivAt_linearPart _ _).differentiableAt
      simpa using hf
    · intro hf'
      rw [show f = v.symm ∘ f' ∘ u from funext fun y => by
        simp only [comp_apply, ← h, ContinuousAffineEquiv.symm_apply_apply]]
      exact DifferentiableAt.comp _ (hasFDerivAt_linearPart _ _).differentiableAt
        (hf'.comp _ (hasFDerivAt_linearPart _ _).differentiableAt)
  by_cases hf : DifferentiableAt ℝ f x
  · have hl := (hasFDerivAt_linearPart v _).comp x hf.hasFDerivAt
    rw [show v ∘ f = f' ∘ u from funext h] at hl
    exact DFunLike.congr_fun (hl.unique
      ((hdiff.mp hf).hasFDerivAt.comp x (hasFDerivAt_linearPart u x))) z
  · simp [fderiv_zero_of_not_differentiableAt hf,
      fderiv_zero_of_not_differentiableAt (hdiff.not.mp hf)]

lemma linear_leftInverse {u : X →ᴬ[ℝ] Y} {v : Y →ᴬ[ℝ] X}
    (h : LeftInverse v u) :
    LeftInverse v.contLinear u.contLinear := by
  intro x
  rw [show x = x -ᵥ (0 : X) by simp]
  rw [u.contLinear_map_vsub, v.contLinear_map_vsub, h, h]

def affineOfInverse (u : X →ᴬ[ℝ] Y) (v : Y →ᴬ[ℝ] X)
    (hl : LeftInverse v u) (hr : RightInverse v u) : X ≃ᴬ[ℝ] Y where
  toEquiv := ⟨u, v, hl, hr⟩
  linear := (ContinuousLinearEquiv.equivOfInverse u.contLinear v.contLinear
    (linear_leftInverse hl) (linear_leftInverse hr)).toLinearEquiv
  map_vadd' := u.toAffineMap.map_vadd'
  continuous_toFun := u.continuous
  continuous_invFun := v.continuous

end Yamabe.Degree.ChangeOfVariables

end

end

end OAI
