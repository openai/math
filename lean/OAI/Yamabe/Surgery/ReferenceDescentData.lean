module

public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Surgery.BlockAssembly
public import OAI.Yamabe.Surgery.CalibrationFamilies

namespace OAI

/-! # Geometry descends -/

set_option autoImplicit false

@[expose] public section
namespace Yamabe.Surgery

open Manifolds Filter Topology
open scoped Yamabe.NormedInstances

/-- Geometry on `blockManifold` whose pullback agrees with the raw signed block data,
up to sign, on a neighbourhood of the closed blocks. -/
def Descends
    (w : ℝ → BlockPoint → SignedCalibration (TangentFiber BlockPoint))
    (v : ℝ → blockManifold → CalibrationClass (TangentFiber blockManifold)) : Prop :=
  ∀ x ∈ BlockPoint.core, ∀ᶠ y in 𝓝 x, ∀ D,
    CalibrationClass.pullFamily blockMap v D y = (w D y).forgetSign

end Yamabe.Surgery

end

end OAI
