module

public import OAI.NumberTheory.Langlands.Prism.RaySlice
import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.Prism.PrismRebaseProof

/-! Continuity input to local trials. -/

namespace OAI.NumberTheory.Langlands.Prism

public theorem fluidAPI : FluidAPI where
  fluid P := fun _ => P.continuous_J_right (Score.bounded_ind _).l2

end OAI.NumberTheory.Langlands.Prism
