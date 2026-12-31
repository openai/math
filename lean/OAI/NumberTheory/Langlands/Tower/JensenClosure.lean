module

public import OAI.NumberTheory.Langlands.Tower.Jensen
import OAI.NumberTheory.Langlands.Tower.JensenProofs
import OAI.NumberTheory.Langlands.Tower.GaussClosure

/-!
# Disc Jensen closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tower

theorem jensenDisc : JensenDisc := by
  have := gaussResults
  exact jensenDisc_of_gauss

end OAI.NumberTheory.Langlands.Tower
