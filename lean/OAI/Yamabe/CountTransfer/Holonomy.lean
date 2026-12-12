module

public import OAI.Yamabe.CountTransfer.Sectors
public import OAI.Yamabe.TorusCap.Marking.Marker
public import OAI.Yamabe.Monopole.Operator

/-!
Lifted cap holonomy selects a marking region for solutions of the filling equation.
-/

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.CountTransfer

open Yamabe.Manifolds Yamabe.Monopole Yamabe.TorusCap Yamabe.Clutching
open Yamabe.TorusCap.Marking

/-- At either slope, in every marking of a target bundle, solutions have
core holonomies in the window. -/
def HolonomyBound (s : CountTransfer) : Prop :=
  ∀ p B v, s.Mark p B v → ∀ c, B.SmoothConfig ⊤ c → (s.equation p).operator B c = 0 →
    Label.holonomyPair (restriction (s.glue p).right B v c) ∈ Label.window (s.slope p)

end Yamabe.CountTransfer

end

end

end OAI
