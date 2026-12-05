module

public import OAI.Yamabe.TorusCap.LowModes.Flag
public import OAI.Yamabe.Monopole.TorusCharacters
public import OAI.Yamabe.TorusCap.DivisorCharacter

namespace OAI

set_option autoImplicit false

public noncomputable section

namespace Yamabe.TorusCap.LowModes
open Yamabe.Manifolds Yamabe.Monopole Yamabe.Gauge Chambers

abbrev transverseCharacter (t : TorusAngles) (i : ↥t.roots) : CentralizerGroup ∅ →G Circle :=
  Axis.tchar (lowerAxis t i)

abbrev spinorCharacter (c : Chamber) (t : TorusAngles) (i : ↥(t.res \ c.plus t)) :
    CentralizerGroup ∅ →G Circle :=
  Weight.tchar i

abbrev lowTransverseRepresentation (t : TorusAngles) : SmoothRepresentation (CentralizerGroup ∅)
    (LowTransverse t) :=
  diagonalRepresentation (transverseCharacter t)

abbrev lowSpinorRepresentation (c : Chamber) (t : TorusAngles) : SmoothRepresentation
    (CentralizerGroup ∅) (LowSpinor c t) :=
  diagonalRepresentation (spinorCharacter c t)

end Yamabe.TorusCap.LowModes

end

end OAI
