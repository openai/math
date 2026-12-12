module

import OAI.NumberTheory.Transcendence.Proofs.GeometricComparisons
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

public import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Degree
public import OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira.Thresholds
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.GenericReduction
public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Kernel
public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Kodaira
public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.NeronSeveri
import OAI.NumberTheory.Transcendence.PeriodRelations.Proofs.ChernClasses
import OAI.NumberTheory.Transcendence.PeriodRelations.Proofs.PeriodDetection
import OAI.NumberTheory.Transcendence.PeriodRelations.Proofs.PicardAlgebraization
import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Hilbert
import OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira.Canonical
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Connection
import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.WeightReduction

/-! # HilbertFunctions -/

public section

namespace OAI.NumberTheory.Transcendence

theorem PeriodRelations.Groebner.HilbertExists.holds :
    PeriodRelations.Groebner.HilbertExists :=
  @PeriodRelations.Groebner.HilbertExists.of_hypotheses

theorem PeriodRelations.Kodaira.Existence.holds :
    PeriodRelations.Kodaira.Existence :=
  @PeriodRelations.Kodaira.Existence.of_hypotheses

theorem PeriodRelations.Picard.FSClass.holds :
    PeriodRelations.Picard.FSClass :=
  @PeriodRelations.Picard.FSClass.of_hypotheses
    (@Betti.AnRegular.assembled)
    (@Analytic.SmoothResolution.assembled)

theorem PeriodRelations.Picard.AmpleCriterion.holds :
    PeriodRelations.Picard.AmpleCriterion :=
  @PeriodRelations.Picard.AmpleCriterion.of_hypotheses
    (@Betti.AnRegular.assembled)
    (@Analytic.SmoothResolution.assembled)
    (@QC.GAGA.assembled)
    (@PeriodRelations.Kodaira.Results.holds)

theorem PeriodRelations.Picard.BoundedKernel.holds :
    PeriodRelations.Picard.BoundedKernel :=
  @PeriodRelations.Picard.BoundedKernel.of_hypotheses
    (@PeriodRelations.Picard.ChernLaws.assembled)
    (@QC.CohFinite.assembled.{0})
    (@PeriodRelations.Picard.AmpleCriterion.holds)
    (@PeriodRelations.Picard.FSClass.holds)
    (@PeriodRelations.Kodaira.Results.holds)
    (@PeriodRelations.Kodaira.Existence.holds)

theorem PeriodRelations.Picard.Kernels.holds :
    PeriodRelations.Picard.Kernels :=
  @PeriodRelations.Picard.Kernels.of_hypotheses
    (@PeriodRelations.Picard.ChernLaws.assembled)
    (@Betti.AnRegular.assembled)
    (@Cell.HBFinite.assembled)
    (@EtaleAnFacts.assembled)
    (@ZigComparison.assembled)
    (@ArtinComparison.assembled)
    (@Analytic.Connectivity.assembled)
    (@PeriodRelations.Picard.BoundedKernel.holds)

theorem PeriodRelations.Marked.GenericSources.holds :
    PeriodRelations.Marked.GenericSources :=
  @PeriodRelations.Marked.GenericSources.of_hypotheses
    (@Betti.AnRegular.assembled)
    (@Betti.Poincare.assembled)
    (@Cell.KunB.assembled)
    (@Cube.BettiPair.assembled)
    (@MumfordTate.ArchTateTheory.assembled)
    (@Geo.Mixed.assembled)
    (@MumfordTate.HodgePolar.assembled)
    (@PeriodRelations.Premeasurement.Harvest.holds)

end OAI.NumberTheory.Transcendence
