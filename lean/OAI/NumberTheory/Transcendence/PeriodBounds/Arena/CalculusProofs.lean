module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.ResidueLength
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Calculus
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.MeasurableBoundary
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.BoundaryEstimates
public import OAI.NumberTheory.Transcendence.TensorRate.CompactApprox
public import OAI.NumberTheory.Transcendence.TensorRate.Comparison
import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.LengthEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Separation
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.BoundaryInterpolation
import OAI.NumberTheory.Transcendence.TensorRate.LogApprox

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.MeasurableDiskLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.MeasurableDiskLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.measurableDiskLaws_holds

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Edge.holds.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Edge.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.edge_holds.{«u»}

theorem OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Proof.calculusFacts
