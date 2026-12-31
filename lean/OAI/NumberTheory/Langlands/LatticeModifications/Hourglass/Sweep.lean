module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Tick
import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum.Passage
import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum.BoundLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Bistro

/-!
# Annual comparison

Activation.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

public theorem sweep : Sweep := by
  have := bistro
  have := Pendulum.boundLaw
  exact Pendulum.passage

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
