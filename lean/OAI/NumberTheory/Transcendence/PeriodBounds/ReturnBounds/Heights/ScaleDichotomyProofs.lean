module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Bounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ParameterRatios
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.InitialApproximation
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.ScaleDichotomy
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.PolynomialNorms
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Independence
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.DichotomyProof
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.NormBounds

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.InitialCoordinates.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.InitialCoordinates :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.InitialCoordinates.of_prerequisites

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Disks.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Disks :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Disks.of_prerequisites

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Dichotomy.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Dichotomy :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Dichotomy.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.InitialCoordinates.holds)
