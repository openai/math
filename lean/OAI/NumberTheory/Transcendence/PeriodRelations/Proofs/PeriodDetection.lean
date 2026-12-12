module

import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import OAI.NumberTheory.Transcendence.Proofs.GeometricComparisons
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.IntegralModels
public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.Fibers
public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.LocalSystem
public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Existence
public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Families
public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Affine
import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.ConstantField
import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.Scaling
import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.DiskComparison
import OAI.NumberTheory.Transcendence.PeriodRelations.Proofs.MarkedCovers
import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Calibration
import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.SlicePullback
import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Nonvanishing
import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Reachability

/-! # PeriodDetection -/

public section

namespace OAI.NumberTheory.Transcendence

theorem PeriodRelations.FiniteMeasurement.Fortify.holds :
    PeriodRelations.FiniteMeasurement.Fortify :=
  @PeriodRelations.FiniteMeasurement.Fortify.of_hypotheses

theorem PeriodRelations.FiniteMeasurement.Radars.holds :
    PeriodRelations.FiniteMeasurement.Radars :=
  @PeriodRelations.FiniteMeasurement.Radars.of_hypotheses
    (@ArtinKit.assembled)
    (@EtCellPBC.assembled.{0})
    (@SmoothGeneric.assembled)
    (@Betti.AnRegular.assembled)
    (@MumfordTate.M.CenterExcision.assembled)
    (@Geo.Comparison.assembled)
    (@MumfordTate.EmptyNatural.assembled)

theorem PeriodRelations.Premeasurement.Flashes.holds :
    PeriodRelations.Premeasurement.Flashes :=
  @PeriodRelations.Premeasurement.Flashes.of_hypotheses
    (@Betti.AnRegular.assembled)

theorem PeriodRelations.Premeasurement.Orchards.holds :
    PeriodRelations.Premeasurement.Orchards :=
  @PeriodRelations.Premeasurement.Orchards.of_hypotheses
    (@Analytic.Connectivity.assembled)
    (@Betti.AnalyticMoves.assembled)
    (@MumfordTate.M.BubbleTheorem.assembled)
    (@MumfordTate.M.LineGeometry.Existence.assembled)
    (@Resolution.assembled)

theorem PeriodRelations.Premeasurement.SurvivalK.holds :
    PeriodRelations.Premeasurement.SurvivalK :=
  @PeriodRelations.Premeasurement.SurvivalK.of_hypotheses
    (@Betti.AnRegular.assembled)
    (@QC.PSpaceCohom.assembled)
    (@QC.GAGA.assembled)

theorem PeriodRelations.FiniteMeasurement.Conjugacy.holds :
    PeriodRelations.FiniteMeasurement.Conjugacy :=
  @PeriodRelations.FiniteMeasurement.Conjugacy.of_hypotheses
    (@EtaleAnFacts.assembled)
    (@Curves.Cover.Clopen.assembled)
    (@PeriodRelations.FiniteMeasurement.Radars.holds)
    (@PeriodRelations.Premeasurement.Flashes.holds)

theorem PeriodRelations.Premeasurement.Affine.AllReachable.holds :
    PeriodRelations.Premeasurement.Affine.AllReachable :=
  @PeriodRelations.Premeasurement.Affine.AllReachable.of_hypotheses
    (@Cell.HBFinite.assembled)
    (@Cell.KunB.assembled)
    (@Resolution.assembled)
    (@Betti.AnRegular.assembled)
    (@Betti.Poincare.assembled)
    (@TopAffine.PairInduction.assembled)
    (@TopAffine.SuspensionTransfer.assembled)
    (@TopAffine.SuspensionModel.assembled)
    (@WeakLefschetz.Affine.assembled)
    (@PeriodRelations.Marked.FullCover.holds)

theorem PeriodRelations.Premeasurement.Harvest.holds :
    PeriodRelations.Premeasurement.Harvest :=
  @PeriodRelations.Premeasurement.Affine.proveHarvest
    (@Cell.HBFinite.assembled)
    (@Cell.KunB.assembled)
    (@Resolution.assembled)
    (@WeakLefschetz.Affine.assembled)
    (@WeakLefschetz.Slice.assembled)
    (@TopAffine.SuspensionTransfer.assembled)
    (@TopAffine.SuspensionModel.assembled)
    (@PeriodRelations.Premeasurement.Affine.AllReachable.holds)

theorem PeriodRelations.Premeasurement.Existence.holds :
    PeriodRelations.Premeasurement.Existence :=
  @PeriodRelations.Premeasurement.Existence.of_hypotheses
    (@Betti.AnRegular.assembled)
    (@Betti.Poincare.assembled)
    (@Cube.BettiPair.assembled)
    (@Cell.KunB.assembled)
    (@Cell.HBFinite.assembled)
    (@PeriodRelations.Premeasurement.Flashes.holds)
    (@Betti.RichRestriction.assembled)
    (@WeakLefschetz.Affine.assembled)
    (@PeriodRelations.Premeasurement.Harvest.holds)
    (@PeriodRelations.Premeasurement.Orchards.holds)
    (@PeriodRelations.Premeasurement.SurvivalK.holds)

end OAI.NumberTheory.Transcendence
