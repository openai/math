module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.ChargeEstimates
public import OAI.NumberTheory.Transcendence.TensorRate.PriceLaws
public import OAI.NumberTheory.Transcendence.TensorRate.PlaneCompactness
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.FormulaTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.CellPresentations
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.TotalLoss
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Export
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.AmplifiedTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Tags
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.ConeRobustness
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.ChargeBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.GateStability
import OAI.NumberTheory.Transcendence.TensorRate.MinimalPrice
import OAI.NumberTheory.Transcendence.Schanuel.Proof
import OAI.NumberTheory.Transcendence.PeriodBounds.Crossing.CyclicCrossingProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration.DoubleLeakageProofs
import OAI.NumberTheory.Transcendence.TensorRate.RecessionProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Quotation.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Quotation :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Quotation.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Hot.holds)

theorem OAI.NumberTheory.Transcendence.TensorRate.PlaneCompactness.holds :
    OAI.NumberTheory.Transcendence.TensorRate.PlaneCompactness :=
  @OAI.NumberTheory.Transcendence.TensorRate.PlaneCompactness.of_prerequisites
    (@OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.holds)
    (@OAI.NumberTheory.Transcendence.TensorRate.Recession.holds)

theorem OAI.NumberTheory.Transcendence.TensorRate.Planar.holds :
    OAI.NumberTheory.Transcendence.TensorRate.Planar :=
  @OAI.NumberTheory.Transcendence.TensorRate.Planar.of_prerequisites
    (@OAI.NumberTheory.Transcendence.TensorRate.PlaneCompactness.holds)
    (@OAI.NumberTheory.Transcendence.TensorRate.Recession.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Primed.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Primed :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Primed.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.holds)
