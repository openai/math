module

public import OAI.Yamabe.Manifolds.Tube.Identification
public import OAI.Yamabe.Manifolds.Model

namespace OAI

@[expose] public section

namespace Yamabe.Manifolds

variable {X Y E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E]

/-- The seam covers the boundary. -/
def Tube.Covers (t : Tube X Y) : Prop := ∀ x, Inside x ∨ x ∈ t.seam

end Yamabe.Manifolds

end

end OAI
