module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.RateAPI
public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Rates.Rate
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Rates.Trivial

/-! Closure for `RateAPI`. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse

theorem rateTheorem [Price.InitialAPI] : RateTheorem := by
  exact Rates.rate_proof

theorem trivialTheorem [Price.InitialAPI] : TrivialTheorem := by
  exact Rates.trivial_proof

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse
