module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Horizontal
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.HorizontalProof
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.WidthClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloseHall
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloseAlbum

/-!
# Closure for bare horizontality
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears

theorem horizontalLaw : HorizontalLaw := by
  let := haveAlbumLaw
  refine @horizontalOfClipping spanLaw DayLaw.proved sealLaw Lab.BookLaw.proved bareDepotLaw
    Price.InitialAPI.proved haveHallLaw cableKit themeGrow ?_
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  exact ⟨(AlbumLaw.archive .full h).valid, fun c => (AlbumLaw.archive c h).dense⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears
