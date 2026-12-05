module

public import OAI.Yamabe.Elliptic.FirstOrderDef
public import OAI.Yamabe.Manifolds.Bundle.SobolevSpace

namespace OAI

/-!
The Sobolev realization of a first-order differential operator lowers the regularity order by
one.
-/

public section
noncomputable section

set_option maxSynthPendingDepth 8

namespace Yamabe.Elliptic

open Manifolds
open scoped NormedInstances

variable {X : Type} [TopologicalSpace X] [Space X]
variable {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Sobolev realization on a compact manifold. -/
def sobolevOperator (m : ℕ) (P : VectorBundle X V) (Q : VectorBundle X W) (D : (X → V) → X → W) :
    P.SobolevSections (m+1) →L[ℝ] Q.SobolevSections m :=
  fderiv ℝ (fun u : P.SobolevSections (m+1) => Q.toSobolev m (D u.val)) 0

theorem sobolevOperator_def (m : ℕ) (P : VectorBundle X V) (Q : VectorBundle X W)
    (D : (X → V) → X → W) :
    sobolevOperator m P Q D = fderiv ℝ (fun u : P.SobolevSections (m+1) => Q.toSobolev m (D u.val)) 0 := by rfl

end Yamabe.Elliptic

end

end

end OAI
