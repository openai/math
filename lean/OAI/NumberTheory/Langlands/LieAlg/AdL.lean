module

public import OAI.NumberTheory.Langlands.MatrixLieAlgebra
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import OAI.NumberTheory.Langlands.CompactLieBasic

/-!
# CLM aliases on the Lie algebra
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LieAlg

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- CLM avatar of the Lie algebra map. -/
def mapL (φ : G →ₜ* H) : LieAlg G →L[ℝ] LieAlg H :=
  (map φ).toLinearMap.toContinuousLinearMap

/-- Adjoint action as a CLM. -/
def AdL (g : G) : LieAlg G →L[ℝ] LieAlg G :=
  (Ad g).toLinearEquiv.toLinearMap.toContinuousLinearMap

lemma mapL_apply (φ : G →ₜ* H) (X : LieAlg G) :
    mapL φ X = map φ X := rfl

lemma AdL_apply (g : G) (X : LieAlg G) :
    AdL g X = Ad g X := rfl

lemma continuous_AdL [IsMatrixLie G] : Continuous (AdL (G := G)) :=
  continuous_clm_apply.mpr fun _ => continuous_Ad.comp (continuous_id.prodMk continuous_const)

end OAI.NumberTheory.Langlands.LieAlg
