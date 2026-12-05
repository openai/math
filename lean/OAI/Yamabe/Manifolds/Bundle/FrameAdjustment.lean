module
public import OAI.Yamabe.Manifolds.Bundle.LocalFrames

namespace OAI

/-!
# Adjusting frames to lift a prescribed bundle

Given a homomorphism with a section and an isomorphism from the projected
bundle to a target bundle, adjust the frames so that the projection equals
the target. The section need only be smooth at the identity.
-/

@[expose] public section

namespace Yamabe.Manifolds.Bundle
variable {X G H : Type*} [Group G] [Group H]

/-- Refit `B` to project strictly to `P`, along a chosen `u`. -/
def refit (B : Bundle X G) (ρ : G → H) (σ : H → G) (P : Bundle X H) (u : X → G) : Bundle X G :=
  ⟨fun x y =>
    let g := (B.rebase u).frame x y
    g * σ ((ρ g)⁻¹ * P.frame x y)⟩

end Yamabe.Manifolds.Bundle

end

end OAI
