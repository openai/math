module

public import OAI.Yamabe.Surgery.ProductGeometry.ShearCylinder
public import OAI.Yamabe.Manifolds.Alternating.Forms

namespace OAI

/-! # Standard forms on the cylinder -/

@[expose] public section
noncomputable section
namespace Yamabe.Surgery.ProductGeometry

open Manifolds

namespace Cyl

def dp : Alternating (ℝ×ℝ) ℝ 1 := Alternating.of1 (ContinuousLinearMap.fst ℝ ℝ ℝ)

def dt : Alternating (ℝ×ℝ) ℝ 1 := Alternating.of1 (ContinuousLinearMap.snd ℝ ℝ ℝ)

def area : Alternating (ℝ×ℝ) ℝ 2 := Alternating.scalarWedge dp dt

end Cyl

end Yamabe.Surgery.ProductGeometry

end

end

end OAI
