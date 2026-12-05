module

public import OAI.Yamabe.CountTransfer.Sectors
public import OAI.Yamabe.TorusCap.Marking.Marker
public import OAI.Yamabe.Monopole.Operator

namespace OAI

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace Yamabe.CountTransfer
open Yamabe.Manifolds Yamabe.Monopole Yamabe.TorusCap Yamabe.Clutching

open Yamabe.TorusCap.Marking

/-- At either slope every target solution's core holonomies are in the
window giving discrete, locally constant lifted holonomy labels. -/
def HolonomyBound (s : CountTransfer) : Prop :=
  ∀ p B v, s.Mark p B v → ∀ c, B.SmoothConfig ⊤ c → (s.equation p).operator B c = 0 →
    Label.holonomyPair (restriction (s.glue p).right B v c) ∈ Label.window p

end Yamabe.CountTransfer

end

end

end OAI
