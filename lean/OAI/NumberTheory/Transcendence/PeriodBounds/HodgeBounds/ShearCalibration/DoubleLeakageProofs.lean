module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DoubleLeakage
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.WireBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.LatticeComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.AmbientSpaces
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Amplification
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.GateLeakage
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ModelProperties
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.AmplificationBounds
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.Couplings.UniformBounds
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.VolumeComparison
import OAI.NumberTheory.Transcendence.Schanuel.Proof

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.Hot.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.Hot :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.Hot.of_prerequisites
    (@OAI.NumberTheory.Transcendence.Schanuel.Presentation.Sound.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.Presentation.HasInterchange.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.Presentation.HasCellAction.holds)
    (@OAI.NumberTheory.Transcendence.PadicSchanuel.ValuedLatticeTheory.holds)
    (@OAI.NumberTheory.Transcendence.PadicSchanuel.UniformVolumeTheory.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Stock.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Stock :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Stock.of_prerequisites
    (@OAI.NumberTheory.Transcendence.Schanuel.Presentation.Sound.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.Presentation.HasCellAction.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.Circuit.Stabilize.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.Schanuel.Presentation.HasInterchange.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.Window.Supports.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Amplification.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Amplification :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Amplification.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Stock.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration.DoubleLeakage.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration.DoubleLeakage :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration.DoubleLeakage.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Amplification.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.Presentation.HasInterchange.holds)
