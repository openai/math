module

import OAI.NumberTheory.Transcendence.Arith.Diophantine.Fixed
public import OAI.NumberTheory.Transcendence.Arith.Diophantine.Transfer
public import OAI.NumberTheory.Transcendence.Arith.Geometry.Transfer
import OAI.NumberTheory.Transcendence.Arith.Geometry.Transference
import OAI.NumberTheory.Transcendence.Compiler.Core.Pack
public import OAI.NumberTheory.Transcendence.Compiler.Spec
import OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.GrossKuzmin
import OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.Leopoldt
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.Measure
import OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.Reduction
import OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.Relations
import OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.Specialization
public import OAI.NumberTheory.Transcendence.PadicLogarithms.LocalLaw
import OAI.NumberTheory.Transcendence.PadicLogarithms.Proof
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Spec.GrossKuzmin
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Spec.Leopoldt
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Spec.Main
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Spec.Specialization
import OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Proof
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec
public import OAI.NumberTheory.Transcendence.Mobile.Spec
import OAI.NumberTheory.Transcendence.Mobile.Transfer
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskSpec
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Final
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarSpec
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.MesoSpec
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchCrossing
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchSpec
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorGraded
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorSpec
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree
public import OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentSpec
import OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity
public import OAI.NumberTheory.Transcendence.Tensor.Robust.BlockSpec
import OAI.NumberTheory.Transcendence.Tensor.Robust.Final
public import OAI.NumberTheory.Transcendence.Tensor.Robust.Spec
import OAI.NumberTheory.Transcendence.Tensor.Sensor.Core
public import OAI.NumberTheory.Transcendence.Tensor.Sensor.Game
public import OAI.NumberTheory.Transcendence.Tensor.Sensor.Principle
import OAI.NumberTheory.Transcendence.Tensor.Sensor.Transfer
import OAI.NumberTheory.Transcendence.Tensor.Tropical.Crossing
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing
public import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Defs
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Kirsz
public import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice
public import OAI.NumberTheory.Transcendence.MixedTate.Kalman
import OAI.NumberTheory.Transcendence.MixedTate.Kalman.Game
public import OAI.NumberTheory.Transcendence.MixedTate.Kalman.Reach
import OAI.NumberTheory.Transcendence.MixedTate.LoopD.Scales
public import OAI.NumberTheory.Transcendence.MixedTate.LoopD.World
public import OAI.NumberTheory.Transcendence.MixedTate.LoopD.WorldProof

/-! # Algebraic independence and regulators of p-adic logarithms -/

public section

theorem OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec.assembled :
    OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec.assemblyStep

theorem OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled :
    OAI.NumberTheory.Transcendence.Arith.TransferLaws :=
  @OAI.NumberTheory.Transcendence.Arith.TransferLaws.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assembled :
    OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry :=
  @OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assembled :
    OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults :=
  @OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.BlockObstruction.assembled :
    OAI.NumberTheory.Transcendence.Tensor.BlockObstruction :=
  @OAI.NumberTheory.Transcendence.Tensor.Tropical.assemblyStepBlock
    (@OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assembled :
    OAI.NumberTheory.Transcendence.Tensor.RobustPrice :=
  @OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.BlockObstruction.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentMultiplicity.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentMultiplicity :=
  @OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentMultiplicity.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorCore.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorCore :=
  @OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorCore.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentMultiplicity.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong :=
  @OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorCore.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorPrinciple.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorPrinciple :=
  @OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorPrinciple.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong.assembled)

theorem OAI.NumberTheory.Transcendence.Compiler.Principle.assembled :
    OAI.NumberTheory.Transcendence.Compiler.Principle :=
  @OAI.NumberTheory.Transcendence.Compiler.Principle.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorPrinciple.assembled)

theorem OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple.assembled :
    OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple :=
  @OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple.assemblyStep
    (@OAI.NumberTheory.Transcendence.Compiler.Principle.assembled)

theorem OAI.NumberTheory.Transcendence.LoopD.WorldScales.assembled :
    OAI.NumberTheory.Transcendence.LoopD.WorldScales :=
  @OAI.NumberTheory.Transcendence.LoopD.WorldScales.assemblyStep

theorem OAI.NumberTheory.Transcendence.LoopD.WorldLaw.assembled :
    OAI.NumberTheory.Transcendence.LoopD.WorldLaw :=
  @OAI.NumberTheory.Transcendence.LoopD.WorldLaw.assemblyStep
    (@OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple.assembled)
    (@OAI.NumberTheory.Transcendence.LoopD.WorldScales.assembled)

theorem OAI.NumberTheory.Transcendence.MixedTate.Kalman.ReachLaw.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Kalman.ReachLaw :=
  @OAI.NumberTheory.Transcendence.MixedTate.Kalman.ReachLaw.assemblyStep

theorem OAI.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw :=
  @OAI.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw.assemblyStep
    (@OAI.NumberTheory.Transcendence.MixedTate.Kalman.ReachLaw.assembled)

theorem OAI.NumberTheory.Transcendence.PadicLogarithms.LocalLaw.assembled :
    OAI.NumberTheory.Transcendence.PadicLogarithms.LocalLaw :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.LocalLaw.assemblyStep
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec.assembled)
    (@OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple.assembled)
    (@OAI.NumberTheory.Transcendence.LoopD.WorldLaw.assembled)
    (@OAI.NumberTheory.Transcendence.LoopD.WorldScales.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw.assembled)

theorem OAI.NumberTheory.Transcendence.PadicLogarithms.Independence.assembled :
    OAI.NumberTheory.Transcendence.PadicLogarithms.Independence :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.Independence.assemblyStep
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.LocalLaw.assembled)

theorem OAI.NumberTheory.Transcendence.PadicLogarithms.Specialization.assembled :
    OAI.NumberTheory.Transcendence.PadicLogarithms.Specialization :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.Specialization.assemblyStep
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.Independence.assembled)

theorem OAI.NumberTheory.Transcendence.PadicLogarithms.Relations.assembled :
    OAI.NumberTheory.Transcendence.PadicLogarithms.Relations :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.Relations.assemblyStep
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.Specialization.assembled)

theorem OAI.NumberTheory.Transcendence.PadicLogarithms.Leopoldt.assembled :
    OAI.NumberTheory.Transcendence.PadicLogarithms.Leopoldt :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.Leopoldt.assemblyStep
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.Specialization.assembled)

theorem OAI.NumberTheory.Transcendence.PadicLogarithms.GrossKuzmin.assembled :
    OAI.NumberTheory.Transcendence.PadicLogarithms.GrossKuzmin :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.GrossKuzmin.assemblyStep
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.Specialization.assembled)

theorem OAI.NumberTheory.Transcendence.Arith.FiniteTransfer.assembled :
    OAI.NumberTheory.Transcendence.Arith.FiniteTransfer :=
  @OAI.NumberTheory.Transcendence.Arith.Dioph.assemblyStepFixed

theorem OAI.NumberTheory.Transcendence.PadicLogarithms.LogsFiniteType.assembled :
    OAI.NumberTheory.Transcendence.PadicLogarithms.LogsFiniteType :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.LogsFiniteType.assemblyStep
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.LocalLaw.assembled)
    (@OAI.NumberTheory.Transcendence.Arith.FiniteTransfer.assembled)

theorem OAI.NumberTheory.Transcendence.PadicLogarithms.MeasureBound.assembled :
    OAI.NumberTheory.Transcendence.PadicLogarithms.MeasureBound :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.MeasureBound.assemblyStep
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.LogsFiniteType.assembled)
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.Independence.assembled)
    (@OAI.NumberTheory.Transcendence.Arith.FiniteTransfer.assembled)

theorem OAI.NumberTheory.Transcendence.PadicLogarithms.FourExponentials.assembled :
    OAI.NumberTheory.Transcendence.PadicLogarithms.FourExponentials :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.FourExponentials.assemblyStep
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.Specialization.assembled)
