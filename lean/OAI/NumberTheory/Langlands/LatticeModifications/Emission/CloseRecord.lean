module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.RecordLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.AlbumBuild
import OAI.NumberTheory.Langlands.LatticeModifications.ZenithLaw.CloseNoon
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseEden
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloseAlbum
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.SplitClosure

/-! # Closure obligation (Record) -/

@[expose] public section

noncomputable section



namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

attribute [local instance]
  DayLaw.proved ZenithLaw.proved haveEdenLaw haveCastLaw haveCanvasLaw
  haveAlbumLaw Lab.BookLaw.proved Price.InitialAPI.proved Lab.splitLaw

theorem haveRecordLaw (K : Ac.{0}) [Tensor K] [Serre.Available.{0}] (c : Seal.Mode) :
    RecordLaw K c := by
  exact makeRecord _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
