module

public import OAI.NumberTheory.Langlands.OC.Input
import OAI.NumberTheory.Langlands.OC.Input.InputData
import OAI.NumberTheory.Langlands.BoxBoundClosure

/-!
# Ordinary existence over one field: closure
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

theorem fromInput : FromInput := by
  let := boxBound
  constructor
  intro _ _ _ _ d
  exact ⟨d.data, d.data_good, d.data_pole⟩

end OAI.NumberTheory.Langlands.OC
