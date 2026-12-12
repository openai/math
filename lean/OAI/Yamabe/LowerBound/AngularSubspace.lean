module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Prod

/-!
The vertical subspace in a cusp chart consists of angular tangent vectors.
-/

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.LowerBound

/-- Vertical (angular) directions in collar coordinates. -/
abbrev angularSubspace : Submodule ℝ (ℝ × ℝ) := LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)

lemma mem_angularSubspace {z : ℝ × ℝ} : z ∈ angularSubspace ↔ z.1 = 0 := Iff.rfl

end Yamabe.LowerBound

end

end

end OAI
