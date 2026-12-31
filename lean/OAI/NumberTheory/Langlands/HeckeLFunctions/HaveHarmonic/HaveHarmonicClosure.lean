module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.HaveHarmonic
import OAI.NumberTheory.Langlands.HeckeLFunctions.SpineProof
import OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra.EnoughSpectraClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCharacter.HaveCharacterClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveFlow.Flow
import OAI.NumberTheory.Langlands.LocalReciprocityClosure
import OAI.NumberTheory.Langlands.RamificationClosure

/-!
# Harmonic spine: final assembly
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open FundamentalCurve

theorem HaveHarmonic.proved : HaveHarmonic := by
  let := EnoughSpectra.proved
  let := HaveCharacter.proved
  let := HaveFlow.proved
  let := localReciprocity
  let := localRamificationLaw
  exact harmonic_spine

end OAI.NumberTheory.Langlands.HeckeLFunctions
