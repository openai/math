module

public import OAI.NumberTheory.Langlands.LatticeModifications.EntryMorning
import OAI.NumberTheory.Langlands.LatticeModifications.EntrySunrise
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.CloseVacuum
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.WeaveWriteClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Fire.ArcGap
import OAI.NumberTheory.Langlands.LatticeModifications.BareRun

/-!
# MorningLaw closure
Via Sunrise + Vacuum closure + WeaveWrite closure.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

theorem MorningLaw.proved : MorningLaw := by
  have := PIT.bareHand
  have := bareRunLaw
  have := Supply.Vacuum.VacuumKit.proved
  have := Fire.gapKit
  have := weaveWriteLaw
  exact morningLaw

end OAI.NumberTheory.Langlands.LatticeModifications
