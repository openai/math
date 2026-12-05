module

public import OAI.Yamabe.Manifolds.Bundle.VectorBundle

namespace OAI

set_option autoImplicit false

@[expose] public section

namespace Yamabe.Manifolds.Bundle

open Filter Topology

variable {X F : Type} [TopologicalSpace X] [Space X]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Real projective section, specified via local sections spanning the lines. -/
def HasLineSubbundle (V : VectorBundle X F) : Prop :=
  ∃ l : X → Submodule ℝ F, ∀ x, ∃ s : X → F, s x ≠ 0 ∧
    ∀ᶠ y in 𝓝 x, V.SmoothSectionAt 0 s y ∧ l y = Submodule.span ℝ {s y}

end Yamabe.Manifolds.Bundle

end

end OAI
