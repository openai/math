module

public import Mathlib
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Statement

import OAI.NumberTheory.Transcendence.PadicLogarithms.Theorems
import OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation.AlgebraicApproximation
import OAI.NumberTheory.Transcendence.PadicSchanuel.ArithmeticArcs.ExponentialLift
import OAI.NumberTheory.Transcendence.PadicSchanuel.CalibratedStageProof
import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.SimultaneousMarkingProof
import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.TransportAvailabilityProof
import OAI.NumberTheory.Transcendence.PadicSchanuel.Contradiction
import OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding.JetRealizationProof
import OAI.NumberTheory.Transcendence.PadicSchanuel.FinalBounds.MeasurementInequality
import OAI.NumberTheory.Transcendence.PadicSchanuel.FlagConstruction.BidirectionalTransport
import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.CauchyBoundsProof
import OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.FourierFrameBounds
import OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.RadicalSeries
import OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.ScalarGeneratorBounds
import OAI.NumberTheory.Transcendence.PadicSchanuel.Kummer.ConcentratedShifts
import OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.ChainConstruction
import OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.RaisingOperatorsProof
import OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.WeightDecomposition
import OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry.ComparisonProof
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.Couplings.UniformBounds
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.VolumeComparison
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.FieldIsomorphismProof
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.JointWeights
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.ValueGroupExtension
import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.MatrixPermutationsProof
import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.ReadingConstruction
import OAI.NumberTheory.Transcendence.PadicSchanuel.MergeBounds.Midpoint
import OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.ReflectionProof
import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.ComparisonLimit
import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.Realization
import OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.ProductFormulaCouplings
import OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.TensorSpanning
import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.DiskExcursionProof
import OAI.NumberTheory.Transcendence.PadicSchanuel.PolynomialContact.TangentDimension
import OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.Concentration
import OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds.LengthObstruction
import OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds.MeasurementContrasts
import OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates.ResidueRankProof
import OAI.NumberTheory.Transcendence.PadicSchanuel.Reduction
import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.CommonLaurentCost
import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.CoupledComparisonProof
import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.TwoPlaceSamplingProof
import OAI.NumberTheory.Transcendence.Proofs.JointPeriods
import OAI.NumberTheory.Transcendence.Proofs.PolynomialApproximation
import OAI.NumberTheory.Transcendence.Schanuel.Proof

/-!
# The p-adic Schanuel theorem

The finite-dimensional estimates rule out a counterexample. Together with the
p-adic logarithm independence theorem, they give the transcendence degree
bound and the exact rank of the exponential discrepancies.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

private theorem Kummer.Packets.holds :
    Kummer.Packets :=
  @Kummer.Packets.of_contact_and_concentration
    (@Approximation.HasApproximationFamilies.holds)
    (@ProductFormula.PacketConcentration.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.Orbit.Separation.holds)
    (@PolynomialContact.holds)
    (@LocalWeights.ComplexPadicIsomorphism.holds)

private theorem LocalWeights.JointArchimedeanPadicPrices.holds :
    LocalWeights.JointArchimedeanPadicPrices :=
  @LocalWeights.JointArchimedeanPadicPrices.exists_of_heightObstruction
    (@OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.HeightObstruction.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.BridgeBound.holds)
    (@OAI.NumberTheory.Transcendence.Arith.Gauge.ScalarCover.assembled.{0})
    (@OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Relay.Principle.assembled)
    (@LocalWeights.ComplexPadicIsomorphism.holds)

private theorem PlaceComparison.TensorSpanning.holds :
    PlaceComparison.TensorSpanning :=
  @PlaceComparison.TensorSpanning.of_transferLaws
    (@OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled)

private theorem PlaceComparison.GlobalCouplingExistence.holds :
    PlaceComparison.GlobalCouplingExistence :=
  @PlaceComparison.GlobalCouplingExistence.of_tensor_spanning
    (@OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled)
    (@LocalWeights.JointArchimedeanPadicPrices.holds)
    (@PlaceComparison.TensorSpanning.holds)
    (@LocalWeights.NonarchimedeanPriceExtension.holds)

private theorem RankEstimates.ResidueRankEstimates.holds :
    RankEstimates.ResidueRankEstimates :=
  @RankEstimates.ResidueRankEstimates.of_jetRealization
    (@Encoding.JetRealization.holds)

private theorem KummerComparison.RaisingOperators.holds :
    KummerComparison.RaisingOperators :=
  @KummerComparison.RaisingOperators.of_kummerCovers
    (@MatrixModels.hasMatrixPermutationModels)
    (@OAI.NumberTheory.Transcendence.Schanuel.Leakage.ShearLaws.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.Leakage.CauchyBound.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.Leakage.DiskCalibration.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.DiskReturn.CylinderReturns.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.TransportEstimates.holds.{0})
    (@OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.HeightEstimates.holds.{0})

private theorem KummerComparison.TateChainInitialization.holds :
    KummerComparison.TateChainInitialization :=
  @KummerComparison.TateChainInitialization.of_raisingOperators
    (@KummerComparison.RaisingOperators.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.Swap.RecoveryCriterion.holds)
    (@MatrixModels.hasMatrixPermutationModels)
    (@OAI.NumberTheory.Transcendence.Schanuel.DigitScale.Facts.holds)

private theorem KummerComparison.SplitTateInitialization.holds :
    KummerComparison.SplitTateInitialization :=
  @KummerComparison.SplitTateInitialization.of_chain
    (@MatrixModels.hasMatrixPermutationModels)
    (@KummerComparison.TateChainInitialization.holds)

private theorem Sampling.HasTwoPlaceBounds.holds :
    Sampling.HasTwoPlaceBounds :=
  @Sampling.HasTwoPlaceBounds.of_commonLaurentCost
    (@Sampling.HasCommonLaurentCost.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorBound.Uniform.holds)
    (@UniformVolumeTheory.holds)

private theorem Sampling.CoupledSelections.holds :
    Sampling.CoupledSelections :=
  @Sampling.CoupledSelections.of_phaseSelection_and_twoPlaceBounds
    (@OAI.NumberTheory.Transcendence.Schanuel.GHZ.Select.holds)
    (@Sampling.HasTwoPlaceBounds.holds)

private theorem MetricComparison.DistanceComparisonExistence.holds :
    MetricComparison.DistanceComparisonExistence :=
  @MetricComparison.DistanceComparisonExistence.of_dyadic_pairing
    (@OAI.NumberTheory.Transcendence.Schanuel.Presentation.Sound.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.Presentation.HasCellAction.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.Circuit.Stabilize.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.Schanuel.Disk.HasSystem.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.Presentation.HasInterchange.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.MidpointBound.holds)

private theorem LatticeGeometry.HasExpressionDistanceComparison.holds :
    LatticeGeometry.HasExpressionDistanceComparison :=
  @LatticeGeometry.HasExpressionDistanceComparison.of_valuedLatticeTheory
    (@ValuedLatticeTheory.holds)

private theorem CalibratedStageExistence.holds :
    CalibratedStageExistence :=
  @CalibratedStageExistence.of_filtration
    (@OAI.NumberTheory.Transcendence.Schanuel.TransmissionLaw.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.GridData.FiltrationExists.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.MeasurementExistence.holds)

private theorem FlagConstruction.holds :
    FlagConstruction :=
  @FlagConstruction.of_disk_excursions
    (@OAI.NumberTheory.Transcendence.Schanuel.Leakage.CauchyBound.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.Leakage.ShearLaws.holds)
    (@MatrixModels.hasMatrixPermutationModels)
    (@FourierFrames.CauchyTransportEstimates.holds)
    (@Polylogarithm.MarkedDisk.of_estimates)

private theorem HeightBounds.ScalarFrameBound.holds :
    HeightBounds.ScalarFrameBound :=
  @HeightBounds.ScalarFrameBound.of_generatorBounds
    (@HeightBounds.GeneratorBoundsExist.holds)

private theorem Calibration.FrameCost.holds :
    Calibration.FrameCost :=
  @Calibration.FrameCost.of_scalarFrameBound
    (@HeightBounds.ScalarFrameBound.holds)

private theorem Calibration.HasPathTransport.holds :
    Calibration.HasPathTransport :=
  @Calibration.HasPathTransport.of_frameCost
    (@Calibration.FrameCost.holds)

private theorem ModelComparison.ApproximationImpliesBalance.holds :
    ModelComparison.ApproximationImpliesBalance :=
  @ModelComparison.ApproximationImpliesBalance.of_submoduleCharts
    (@MatrixModels.hasSubmoduleCharts)

private theorem ModelComparison.ComparisonRealization.holds :
    ModelComparison.ComparisonRealization :=
  @ModelComparison.ComparisonRealization.of_approximationLimit
    (@OAI.NumberTheory.Transcendence.Schanuel.Recenter.Laws.holds)
    (@MatrixModels.hasMatrixPermutationModels)
    (@MatrixModels.hasSubmoduleCharts)
    (@KummerComparison.SplitTateInitialization.holds)
    (@Sampling.CoupledSelections.holds)
    (@MetricComparison.DistanceComparisonExistence.holds)
    (@LatticeGeometry.HasExpressionDistanceComparison.holds)
    (@CalibratedStageExistence.holds)
    (@Calibration.HasSimultaneousMarkings.holds)
    (@FlagConstruction.holds)
    (@Calibration.HasPathTransport.holds)
    (@ModelComparison.ApproximationImpliesBalance.holds)

private theorem MergeBounds.MergeBoundFromBalance.holds :
    MergeBounds.MergeBoundFromBalance :=
  @MergeBounds.MergeBoundFromBalance.of_submoduleCharts
    (@MatrixModels.hasSubmoduleCharts)

private theorem RankObstructionSetup.holds :
    RankObstructionSetup :=
  @rankObstructionSetup_of_comparison
    (@MatrixModels.hasMatrixPermutationModels)
    (@MatrixModels.hasSubmoduleCharts)
    (@ModelComparison.ComparisonRealization.holds)
    (@MergeBounds.MergeBoundFromBalance.holds)

private theorem RankBounds.Obstruction.holds :
    RankBounds.Obstruction :=
  @RankBounds.Obstruction.of_submoduleCharts
    (@MatrixModels.hasSubmoduleCharts)

private theorem NoScaledCounterexample.holds :
    NoScaledCounterexample :=
  @NoScaledCounterexample.of_rank_obstruction
    (@OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Facts.holds)
    (@ArithmeticArcs.HasControlledArcs.holds)
    (@Kummer.Packets.holds)
    (@PlaceComparison.GlobalCouplingExistence.holds)
    (@RankBounds.ExistsSeparatedDegrees.holds)
    (@RankEstimates.ResidueRankEstimates.holds)
    (@RankObstructionSetup.holds)
    (@RankBounds.Obstruction.holds)

/-- The full p-adic Schanuel statement, including convergence and the rank of the
exponential discrepancies. -/
public theorem padicSchanuel :
    Conjecture :=
  @Conjecture.of_noScaledCounterexample
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.Independence.assembled)
    (@NoScaledCounterexample.holds)

open PadicComplex NormedSpace KaehlerDifferential

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (z : Fin n → ℂ_[p])

/-- The transcendence degree bound on the p-adic exponential disk. -/
public theorem trdeg_ge_rationalRank (hz : ∀ i, ‖z i‖ < expRadius p) :
    (rationalRank z : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (exp ∘ z))) := by
  exact (padicSchanuel p n z hz).2.1

/-- The dimension of the span of the discrepancies is the rational rank of the tuple. -/
public theorem finrank_span_discrepancy (hz : ∀ i, ‖z i‖ < expRadius p) :
    Module.finrank ℂ_[p] (Submodule.span ℂ_[p] (Set.range (discrepancy ∘ z))) = rationalRank z := by
  exact (padicSchanuel p n z hz).2.2

end OAI.NumberTheory.Transcendence.PadicSchanuel
