module

public import OAI.Yamabe.Surgery.Drilling.CapChart
public import OAI.Yamabe.Surgery.TorusSurgery.OperationData
public import OAI.Yamabe.TorusCap.DiskBundle.Tube

/-!
Change the old corner to the new one of multiplicity `8j + 3`.
-/

namespace OAI

@[expose] public noncomputable section

namespace Yamabe.Surgery.Drilling

open TorusCap

/-- Transition from the new cap chart to the old one.
Only smooth off the core; defined as the identity on the core. -/
def cornerTwist (j : ℕ) (w : AmbientCapPoint) : AmbientCapPoint :=
  (w.1, w.2.1 + (8 * j + 1) • DiskBundle.arg w.1, w.2.2 + j • DiskBundle.arg w.1)

/-- Longitude twist on the exceptional corner chart in adapted coordinates. -/
def cornerSurgery {X : Type} (j : ℕ) (r : ℝ) (c : AmbientCapPoint → X) :
    TorusSurgery X AmbientCapPoint where
  zone := {w | ‖w.1‖ < r}
  axis := {w | w.1 = 0}
  tube := c
  twist := cornerTwist j

end Yamabe.Surgery.Drilling

end

end OAI
