module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.EffSpec
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison

/-!
# Effective measurement theorem (P1 thm:M)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Algorithm

def EffectiveTheorem : Prop :=
  Result Deep.comparisonPP

end OAI.NumberTheory.Transcendence.MumfordTate.M.Algorithm
