module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Read
public import OAI.NumberTheory.Transcendence.Eff.Exact

/-!
# Arithmetic input
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ.Relations

open Effective


theorem assemblyStepReadArith [ESATheory] :
    ReadArith where
  real := by eff
  ops := by eff
  complex := can_esa_of_exactC

end OAI.NumberTheory.Transcendence.KZ.Relations
