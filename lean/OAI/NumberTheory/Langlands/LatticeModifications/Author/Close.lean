module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.CisternLaw.FountainLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Tape.Slot.Serves.Well

import OAI.NumberTheory.Langlands.LatticeModifications.BoothAPI.BoothClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Closure.LinkClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.VigilClose
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloseAlbum

/-!
# Closure: Cistern

Depends on upstream closures.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Author

attribute [local instance]
  BoothAPI.proved Closure.linkKit Emission.bareDepotLaw
  DayLaw.proved Lab.BookLaw.proved Price.InitialAPI.proved
  sealLaw VigilAPI.done Emission.haveAlbumLaw

theorem cisternLaw : CisternLaw := by
  exact { annual o mail M := (BoothAPI.serve o mail).annual mail M }

end OAI.NumberTheory.Langlands.LatticeModifications.Author
