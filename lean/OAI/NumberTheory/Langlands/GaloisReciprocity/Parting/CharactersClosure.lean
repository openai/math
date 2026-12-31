module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Parting.Characters

import OAI.NumberTheory.Langlands.GaloisReciprocity.Parting.CharactersProof
import OAI.NumberTheory.Langlands.SUnit
import OAI.NumberTheory.Langlands.PNT.ClosureDensity

/-! Closure of Grunwald–Wang (circle form). -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Parting

public theorem characters : Characters := by
  have := PNT.frobeniusDensity
  apply prescription
  intro K _ _ S hS h
  let := hS.fintype
  rw [GroupFG.iff_add_fg, ← Module.Finite.iff_addGroup_fg]
  exact sUnits.finite h

end OAI.NumberTheory.Langlands.GaloisReciprocity.Parting
