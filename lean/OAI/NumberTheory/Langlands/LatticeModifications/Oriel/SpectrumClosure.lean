module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Spectrum.API
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.EarlyBird
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.HoodClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.IrisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePack
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Result
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseStone
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Close
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure

/-! # Wiring: Spectrum -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

attribute [local instance]
  PIT.bareHand
  PIT.Forge.burstLaw
  PIT.openWater
  PIT.keystoneLaw
  PIT.Upper.close
  haveCastLaw
  XP.haveService
  Oriel.monocleAPI
  haveCanvasLaw
  Oriel.hoodAPI
  Oriel.irisAPI
  havePackLaw

theorem spectrum : Spectrum := by
  exact Oriel.fullSpectrum

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
