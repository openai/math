module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.GammaAlgorithm
public import OAI.NumberTheory.Transcendence.Eff.Exact

/-!
# Arithmetic input
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ.Gamma

open Effective


theorem assemblyStepGammaArith [ESATheory] :
    QbarRing := ⟨by eff⟩

end OAI.NumberTheory.Transcendence.KZ.Gamma
