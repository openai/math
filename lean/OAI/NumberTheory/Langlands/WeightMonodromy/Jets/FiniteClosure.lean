module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Entry
import OAI.NumberTheory.Langlands.WeightMonodromy.Bell
import OAI.NumberTheory.Langlands.WeightMonodromy.Solo
import OAI.NumberTheory.Langlands.WeightMonodromy.Echo.EchoClosure
import OAI.ArithmeticGeometry.Langlands.BranchClosure

/-!
# Finite entry closure
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets

open ArithmeticGeometry.Langlands

attribute [local instance] boxBranchAPI

public theorem entry : Entry := by
  constructor
  intro p _ m B _ O _
  have := Echo.hasConsole B
  obtain ⟨R,e⟩ := makeJets_eq O (Bell.build O)
  rw [e]
  exact R.physical

end OAI.NumberTheory.Langlands.WeightMonodromy.Jets
