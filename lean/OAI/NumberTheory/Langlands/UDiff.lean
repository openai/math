module

public import OAI.NumberTheory.Langlands.MatrixLieAlgebra
public import OAI.NumberTheory.Langlands.CompactURep
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Differentiating unitary representations

The Lie algebra action is characterized by compatibility with exponential.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G]

attribute [local instance 100] LieRing.ofAssociativeRing

namespace URep

variable (X : URep G)

/-- Differentiation (matrices). -/
def diff : LieAlg G →ₗ⁅ℝ⁆ Matrix (Fin X.dim) (Fin X.dim) ℂ :=
  Classical.epsilon fun d ↦ ∀ x, X.ρ (LieAlg.exp x) = NormedSpace.exp (d x)

/-- Differentiation (continuous linear maps). -/
def diffAct : LieAlg G →ₗ⁅ℝ⁆ X.Space →L[ℂ] X.Space :=
  ((Matrix.toEuclideanCLM (𝕜 := ℂ)).toAlgEquiv.toAlgHom.restrictScalars ℝ).toLieHom.comp X.diff

lemma diffAct_apply (x : LieAlg G) :
    X.diffAct x = Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin X.dim) (X.diff x) := rfl

end URep

namespace UDual

abbrev diff (X : UDual G) := X.urep.diff
abbrev diffAct (X : UDual G) := X.urep.diffAct

end UDual

end OAI.NumberTheory.Langlands
