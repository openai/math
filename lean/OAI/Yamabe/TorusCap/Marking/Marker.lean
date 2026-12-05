module

public import OAI.Yamabe.TorusCap.Marking.Restriction
public import OAI.Yamabe.TorusCap.Marking.LabelData

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap.Marking

open Yamabe.Manifolds Yamabe.Monopole Yamabe.Clutching.MarkedFillings
open scoped Yamabe.NormedInstances
set_option autoImplicit false
set_option maxSynthPendingDepth 8

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

def marked (p : Slope) (t : TorusAngles) (j : DiskBundle → X) (B : Bundle X SpinGaugeGroup)
    (v : DiskBundle → SpinGaugeGroup)
    (W : Configuration X → Prop) (z : Configuration X) : Prop :=
  W z ∧ Label.MarkedConfiguration p t (restriction j B v z)

end Yamabe.TorusCap.Marking

end

end

end OAI
