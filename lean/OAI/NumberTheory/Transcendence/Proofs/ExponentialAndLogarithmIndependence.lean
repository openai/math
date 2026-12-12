module

public import OAI.NumberTheory.Transcendence.Exponential.BasicExclusion
public import OAI.NumberTheory.Transcendence.Exponential.Braid.Spec
public import OAI.NumberTheory.Transcendence.Exponential.Displacement.Cancel
public import OAI.NumberTheory.Transcendence.Exponential.Displacement.Character
public import OAI.NumberTheory.Transcendence.Exponential.Headline
public import OAI.NumberTheory.Transcendence.Exponential.Instructions.Defs
public import OAI.NumberTheory.Transcendence.Exponential.Kummer.Spec
public import OAI.NumberTheory.Transcendence.Exponential.Lift.Spec
public import OAI.NumberTheory.Transcendence.Exponential.LogScaled
public import OAI.NumberTheory.Transcendence.Exponential.ME.Rank
public import OAI.NumberTheory.Transcendence.Exponential.ME.Source
public import OAI.NumberTheory.Transcendence.Exponential.ME.Spec
public import OAI.NumberTheory.Transcendence.Exponential.Numerical.OverLog
public import OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction
public import OAI.NumberTheory.Transcendence.Exponential.Probe.Global
public import OAI.NumberTheory.Transcendence.Exponential.Probe.Numeric
public import OAI.NumberTheory.Transcendence.Exponential.Probe.Spec
public import OAI.NumberTheory.Transcendence.Exponential.Readout.Defs
public import OAI.NumberTheory.Transcendence.Tensor.Dual.TransferSpec
import OAI.NumberTheory.Transcendence.Exponential.Braid.Obstruction
import OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs
import OAI.NumberTheory.Transcendence.Exponential.Displacement.Path
import OAI.NumberTheory.Transcendence.Exponential.Exclude
import OAI.NumberTheory.Transcendence.Exponential.Instructions.Obstruction
import OAI.NumberTheory.Transcendence.Exponential.Kummer.Numerical
import OAI.NumberTheory.Transcendence.Exponential.Kummer.PathSystem
import OAI.NumberTheory.Transcendence.Exponential.Lift.Close
import OAI.NumberTheory.Transcendence.Exponential.ME.Estimates
import OAI.NumberTheory.Transcendence.Exponential.ME.Lindemann
import OAI.NumberTheory.Transcendence.Exponential.ME.RankProof
import OAI.NumberTheory.Transcendence.Exponential.Numerical.Descend
import OAI.NumberTheory.Transcendence.Exponential.Probe.Primes
import OAI.NumberTheory.Transcendence.Exponential.Readout.Final
import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import OAI.NumberTheory.Transcendence.Proofs.LogarithmIndependence
import OAI.NumberTheory.Transcendence.Proofs.ZetaAndExponentials
import OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer

/-! # Exponential And Logarithm Independence -/

public section

theorem OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs :=
  @OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs.assemblyStep

theorem OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar :=
  @OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Probe.Windows.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Probe.Windows :=
  @OAI.NumberTheory.Transcendence.Exponential.Probe.Windows.assemblyStep

theorem OAI.NumberTheory.Transcendence.Exponential.Probe.Supply.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Probe.Supply :=
  @OAI.NumberTheory.Transcendence.Exponential.Probe.Supply.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Probe.Windows.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer :=
  @OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid :=
  @OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Readout.NoApprox.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Readout.NoApprox :=
  @OAI.NumberTheory.Transcendence.Exponential.Readout.assemblyStepReadout
    (@OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn :=
  @OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Readout.NoApprox.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift :=
  @OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket :=
  @OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Probe.Supply.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction.assembled :
    OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction :=
  @OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Shrinking.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.FreeCurve.assembled)
    (@OAI.NumberTheory.Transcendence.Drive.Closure.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction :=
  @OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.LogAIScaled.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Exponential.LogAIScaled.{«u»} :=
  @OAI.NumberTheory.Transcendence.Exponential.LogAIScaled.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.LogAI.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Exponential.LogAI.{«u»} :=
  @OAI.NumberTheory.Transcendence.Exponential.LogAI.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.Exponential.LogAIScaled.assembled.{«u»})

theorem OAI.NumberTheory.Transcendence.Exponential.ME.Rank.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.Rank :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.Rank.assemblyStep

theorem OAI.NumberTheory.Transcendence.Exponential.ME.ArcEstimates.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.ArcEstimates :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.ArcEstimates.assemblyStep

theorem OAI.NumberTheory.Transcendence.Exponential.ME.AuxEstimates.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.AuxEstimates :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.AuxEstimates.assemblyStep

theorem OAI.NumberTheory.Transcendence.Exponential.ME.Auxiliary.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.Auxiliary :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.Auxiliary.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.ME.AuxEstimates.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.ME.TateSeparation.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.TateSeparation :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.TateSeparation.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ME.Rank.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.ME.ArcEstimates.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.ME.Auxiliary.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.ME.ExpSeparation.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.ExpSeparation :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.ExpSeparation.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.ME.LWSeparation.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.BasicExclusion.assembled :
    OAI.NumberTheory.Transcendence.Exponential.BasicExclusion :=
  @OAI.NumberTheory.Transcendence.Exponential.BasicExclusion.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ME.TateSeparation.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.ME.ExpSeparation.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.ExpOverLogScaled.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ExpOverLogScaled :=
  @OAI.NumberTheory.Transcendence.Exponential.ExpOverLogScaled.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.BasicExclusion.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.ExpOverLog.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ExpOverLog :=
  @OAI.NumberTheory.Transcendence.Exponential.ExpOverLog.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ExpOverLogScaled.assembled)
