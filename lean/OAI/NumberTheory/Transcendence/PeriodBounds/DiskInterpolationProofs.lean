module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.PureTargets
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.DiskInterpolation
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.DiskTargets
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.UniformDiskBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LowerSemicontinuityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.UniformDiskBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.InterpolationLawsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.StabilityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.Crossing.CyclicCrossingProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration.DoubleLeakageProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.PureTargets.holds.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.PureTargets.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.PureTargets.of_prerequisites.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Stock.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Bloom.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Lake.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Spring.holds.{«u», (0+1)})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.InterpolationSystem.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.InterpolationSystem :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.InterpolationSystem.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.PureTargets.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.ScoreVariables.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.TranslatedPoints.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Water.holds.{(0+1)})
