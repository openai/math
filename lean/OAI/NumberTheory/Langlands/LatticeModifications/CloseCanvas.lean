module

public import OAI.NumberTheory.Langlands.LatticeModifications.Look
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.CloseMint
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePrism
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Test.PricingClosure

/-! # Closure obligation (Canvas) -/

@[expose] public section

noncomputable section


/-!
Activation of studio display and geometry via seal and pricing.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications

theorem haveCanvasLaw : CanvasLaw := by
  exact
    { roof := DG.roofLaw
      sealLaw := sealLaw
      coin := haveCoinLaw
      mint := haveMintLaw
      prism := havePrismLaw
      pricing := inferInstance
      comparison := inferInstance
      tariff := Test.tariffLaw
      piano := Test.pianoLaw }

end OAI.NumberTheory.Langlands.LatticeModifications
