module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.KiteAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.WeirAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.KiteProof
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Weir
import OAI.NumberTheory.Langlands.Price.BrodyProof
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.RFClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Test.PricingClosure
import OAI.NumberTheory.Langlands.BUP.UltraClosure

/-!
# Kite closures.

Activation spine; depends on upstream closure files.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

attribute [local instance]
  Price.brody_closed BUP.law_closed Probe.rfAPI
  Test.rfLaw Test.tariffLaw Test.pianoLaw


variable [Probe.PricingAPI] [RoofLaw]

theorem kite_closed : KiteAPI := by
  exact kiteAPI

theorem weir_closed : WeirAPI := by
  have := kite_closed
  exact WeirAPI.weir

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
