module

public import OAI.Yamabe.Surgery.ProductGeometry.ShearForm
import OAI.Yamabe.Surgery.ProductGeometry.ShearMap

namespace OAI

/-!
# Symplectic seam shears
-/

namespace Yamabe.Surgery.ProductGeometry
open Manifolds

public instance instShearGeometry (X : Type*) [TopologicalSpace X] [Space X] [Model X (ℝ × ℝ)]
    [RegularModel X ⊤] [T2Space X] : Shear.Geometry X :=
  Shear.geometry X

end Yamabe.Surgery.ProductGeometry

end OAI
