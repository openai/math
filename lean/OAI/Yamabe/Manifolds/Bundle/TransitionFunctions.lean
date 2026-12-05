module

public import OAI.Yamabe.Manifolds.Bundle.LocalFrames

namespace OAI

set_option autoImplicit false

/-! Two-chart principal bundles from a transition function. -/

@[expose] public section
noncomputable section

namespace Yamabe.Manifolds.Bundle

variable {X G : Type*} [Group G]

open Classical in
/-- Transition u on the overlap of s with a second open t.

The s frame is our raw (generally discontinuous) reference frame 1.
The t frame is the function u⁻¹. Our transition convention is thus

    s frame = t frame * u

where the multiplication is in G (geometrically the right action on frames). -/
def clutch (s : Set X) (u : X → G) : Bundle X G :=
  ⟨fun x y => if x ∈ s then 1 else (u y)⁻¹ * u x⟩

end Yamabe.Manifolds.Bundle

end

end

end OAI
