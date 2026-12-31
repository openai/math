module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.RF
public import OAI.NumberTheory.Langlands.Probe.RFAPI.ProbeRF
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Tilt
import OAI.NumberTheory.Langlands.LatticeModifications.Test.PricingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof.Face
import OAI.NumberTheory.Langlands.LatticeModifications.Test.PowerSupplyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Tilt.TiltProof
import OAI.NumberTheory.Langlands.Probe.ProbeRFProof
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.Price.RelationClosure

/-! Tester boundary closure
-/

public section

namespace OAI.NumberTheory.Langlands

open LatticeModifications

attribute [local instance]
  DG.roofLaw
  Price.InitialAPI.proved Lab.BookLaw.proved
  BUP.Law.proved Price.relationAPI_closed
  Test.pianoLaw Test.tariffLaw Test.powerSupply

theorem LatticeModifications.Lab.tiltLaw : Lab.TiltLaw := by
  exact Lab.Tilt.law

attribute [local instance] Lab.tiltLaw

theorem Probe.rfAPI [Probe.PricingAPI] : Probe.RFAPI := by
  exact Probe.RFProof.closure

attribute [local instance] Probe.rfAPI

namespace LatticeModifications.Test

theorem rfLaw [Probe.PricingAPI] : RFLaw := by
  exact TariffProof.rf

end LatticeModifications.Test
end OAI.NumberTheory.Langlands
