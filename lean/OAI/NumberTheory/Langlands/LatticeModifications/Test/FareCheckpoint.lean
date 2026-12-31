module

public import OAI.NumberTheory.Langlands.Probe.ComparisonAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.RF
public import OAI.NumberTheory.Langlands.LatticeModifications.Operator
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.RFClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Test.PricingClosure

/-!
# Fare-fidelity checkpoints
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test

theorem fare_checkpoint : ∃ _ : Probe.PricingAPI,
    Probe.ComparisonAPI ∧ TariffLaw ∧ OperatorLaw ∧ PianoLaw ∧ RFLaw := by
  exact ⟨inferInstance, inferInstance, tariffLaw, operatorLaw, pianoLaw, rfLaw⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Test
