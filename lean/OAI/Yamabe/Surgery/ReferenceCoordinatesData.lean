module

public import OAI.Yamabe.Surgery.ExceptionalChart
public import OAI.Yamabe.Surgery.Drilling.CapChart

namespace OAI

/-! # Converting rectangular corner coordinates -/

set_option autoImplicit false

@[expose] public noncomputable section
namespace Yamabe.Surgery

open Manifolds Drilling

/-- Raw cap coordinates to rectangular corner coordinates. -/
def rectangularCoordinates (z : AmbientCapPoint) : CornerCoord :=
  ((z.1.re, z.2.1), (z.1.im, z.2.2))

def ExceptionalChart.raw {X : Type} [TopologicalSpace X] [Space X]
    (e : ExceptionalChart X) : AmbientCapPoint → X :=
  e ∘ rectangularCoordinates

end Yamabe.Surgery

end

end OAI
