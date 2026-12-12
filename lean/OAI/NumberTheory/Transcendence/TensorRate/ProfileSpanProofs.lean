module

public import OAI.NumberTheory.Transcendence.TensorRate.PriceLaws
public import OAI.NumberTheory.Transcendence.TensorRate.ExactProfile
public import OAI.NumberTheory.Transcendence.TensorRate.Patch
import OAI.NumberTheory.Transcendence.TensorRate.FlatLaw
import OAI.NumberTheory.Transcendence.TensorRate.PlaneProfile
import OAI.NumberTheory.Transcendence.TensorRate.LabelCopyBound
import OAI.NumberTheory.Transcendence.TensorRate.JointConvexityProofs
import OAI.NumberTheory.Transcendence.TensorRate.RecessionProofs
import OAI.NumberTheory.Transcendence.TensorRate.TriangleWidthLawProofs

public section

theorem OAI.NumberTheory.Transcendence.TensorRate.FlatLaw.holds :
    OAI.NumberTheory.Transcendence.TensorRate.FlatLaw :=
  @OAI.NumberTheory.Transcendence.TensorRate.FlatLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.TensorRate.LabelCopyBound.holds)
    (@OAI.NumberTheory.Transcendence.TensorRate.JointConvexity.holds)
    (@OAI.NumberTheory.Transcendence.TensorRate.TriangleWidthLaw.holds)

theorem OAI.NumberTheory.Transcendence.TensorRate.ExactProfile.holds :
    OAI.NumberTheory.Transcendence.TensorRate.ExactProfile :=
  @OAI.NumberTheory.Transcendence.TensorRate.ExactProfile.of_prerequisites
    (@OAI.NumberTheory.Transcendence.TensorRate.WidthScale.holds)
    (@OAI.NumberTheory.Transcendence.TensorRate.Placements.holds)
    (@OAI.NumberTheory.Transcendence.TensorRate.FlatLaw.holds)

theorem OAI.NumberTheory.Transcendence.TensorRate.ProfileSpan.holds :
    OAI.NumberTheory.Transcendence.TensorRate.ProfileSpan :=
  @OAI.NumberTheory.Transcendence.TensorRate.ProfileSpan.of_prerequisites
    (@OAI.NumberTheory.Transcendence.TensorRate.WidthScale.holds)
    (@OAI.NumberTheory.Transcendence.TensorRate.PriceCorrespondence.holds)
    (@OAI.NumberTheory.Transcendence.TensorRate.Placements.holds)
    (@OAI.NumberTheory.Transcendence.TensorRate.Recession.holds)
    (@OAI.NumberTheory.Transcendence.TensorRate.PriceHull.holds)
    (@OAI.NumberTheory.Transcendence.TensorRate.ExactProfile.holds)
