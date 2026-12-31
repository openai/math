module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Matrix
public import OAI.NumberTheory.Langlands.MGL.MatrixGroupDefs

/-!
# Determinant homomorphism bundled with continuity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.MGL

variable {n : ℕ} {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- Determinant as a continuous homomorphism. -/
def detC : MGL n R →ₜ* Rˣ :=
  ⟨det, Matrix.GeneralLinearGroup.continuous_det⟩

lemma detC_apply (g : MGL n R) : detC g = det g := rfl

end OAI.NumberTheory.Langlands.MGL
