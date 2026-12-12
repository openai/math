module

public import OAI.NumberTheory.Transcendence.TensorRate.Comparison
public import OAI.NumberTheory.Transcendence.TensorRate.PriceLaws
public import OAI.NumberTheory.Transcendence.TensorRate.Modular
public import OAI.NumberTheory.Transcendence.TensorRate.Normalization
public import OAI.NumberTheory.Transcendence.TensorRate.Placement
public import OAI.NumberTheory.Transcendence.TensorRate.Space
import OAI.NumberTheory.Transcendence.TensorRate.Distance
import OAI.NumberTheory.Transcendence.TensorRate.BaseChange
import OAI.NumberTheory.Transcendence.TensorRate.Convexity

public section

theorem OAI.NumberTheory.Transcendence.TensorRate.PriceCorrespondence.holds :
    OAI.NumberTheory.Transcendence.TensorRate.PriceCorrespondence :=
  @OAI.NumberTheory.Transcendence.TensorRate.PriceCorrespondence.of_prerequisites

theorem OAI.NumberTheory.Transcendence.TensorRate.Placements.holds :
    OAI.NumberTheory.Transcendence.TensorRate.Placements :=
  @OAI.NumberTheory.Transcendence.TensorRate.Placements.of_prerequisites

theorem OAI.NumberTheory.Transcendence.TensorRate.WidthScale.holds :
    OAI.NumberTheory.Transcendence.TensorRate.WidthScale :=
  @OAI.NumberTheory.Transcendence.TensorRate.WidthScale.of_prerequisites

theorem OAI.NumberTheory.Transcendence.TensorRate.PriceHull.holds :
    OAI.NumberTheory.Transcendence.TensorRate.PriceHull :=
  @OAI.NumberTheory.Transcendence.TensorRate.PriceHull.of_prerequisites

theorem OAI.NumberTheory.Transcendence.TensorRate.JointConvexity.holds :
    OAI.NumberTheory.Transcendence.TensorRate.JointConvexity :=
  @OAI.NumberTheory.Transcendence.TensorRate.JointConvexity.of_prerequisites
    (@OAI.NumberTheory.Transcendence.TensorRate.PriceHull.holds)
