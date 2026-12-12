module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.PolynomialSums
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.LiteralRules
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.ThreeVolumes
public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.EmpiricalRows
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.PivotEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.LiteralCalculus
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.ArrayCounts
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration.DoubleLeakageProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Blend.ArrayOperationsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.GeometryProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.TabletCalculus.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.TabletCalculus :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.TabletCalculus.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Hot.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Run.ArrayLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Run.ArrayLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Run.ArrayLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Hot.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Blend.Laws.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Strike.Laws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Strike.Laws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Strike.Laws.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.TabletCalculus.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.GeneratorGeometry.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Run.ArrayLaw.holds)
