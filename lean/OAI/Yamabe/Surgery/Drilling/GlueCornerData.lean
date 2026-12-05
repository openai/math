module

public import OAI.Yamabe.Surgery.Drilling.CapChart
public import OAI.Yamabe.Surgery.TorusSurgery.OperationData
public import OAI.Yamabe.TorusCap.DiskBundle.Tube

namespace OAI

/-!
Change the old corner to the new one of multiplicity three.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Yamabe.Surgery.Drilling

open TorusCap

def cornerTwist (w : AmbientCapPoint) : AmbientCapPoint := (w.1, w.2.1 + DiskBundle.arg w.1, w.2.2)

/-- Longitude twist on the exceptional corner chart in adapted coordinates. -/
def cornerSurgery {X : Type} (r : ℝ) (c : AmbientCapPoint → X) : TorusSurgery X AmbientCapPoint where
  zone := {w | ‖w.1‖ < r}
  axis := {w | w.1 = 0}
  tube := c
  twist := cornerTwist

end Yamabe.Surgery.Drilling

end

end OAI
