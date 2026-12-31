module

public import OAI.NumberTheory.Langlands.LatticeModifications.CashLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Covenant.Equipped

/-! # Cashing tester bonds -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter

open Test Covenant
open scoped NNRat

variable [Price.InitialAPI] [TariffLaw] [SlabLaw] [PushLaw]
  [TillLaw] [CountsLaw]
  [PIT.ReliefAPI] [PIT.SquareAPI] [PIT.CureAPI]

theorem account : CashLaw where
  ready a h p := h.ready a p
  valid a h p := h.valid a p
  counts {_ _ _} _ {Q _ _ _ _} _ _ a h p :=
    letI : Module ℚ≥0 Q.dir.desk.E := inferInstanceAs (Module ℚ≥0 Q.E)
    CountsLaw.counts (h.equipped a p)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
