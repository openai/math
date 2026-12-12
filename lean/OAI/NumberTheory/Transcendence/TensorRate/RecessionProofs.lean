module

public import OAI.NumberTheory.Transcendence.TensorRate.PriceLaws
import OAI.NumberTheory.Transcendence.TensorRate.Recession
import OAI.NumberTheory.Transcendence.TensorRate.JointConvexityProofs

public section

theorem OAI.NumberTheory.Transcendence.TensorRate.Recession.holds :
    OAI.NumberTheory.Transcendence.TensorRate.Recession :=
  @OAI.NumberTheory.Transcendence.TensorRate.Recession.of_prerequisites
    (@OAI.NumberTheory.Transcendence.TensorRate.PriceHull.holds)
