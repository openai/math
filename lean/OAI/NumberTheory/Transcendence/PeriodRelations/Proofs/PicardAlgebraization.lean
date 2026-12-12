module

import OAI.NumberTheory.Transcendence.Proofs.ExponentialAndCurvePeriods
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import OAI.NumberTheory.Transcendence.Proofs.PeriodsAndApproximation

public import OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira.Generation
public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Kodaira
import OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira.Canonical
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Sections

/-! # PicardAlgebraization -/

public section

namespace OAI.NumberTheory.Transcendence

theorem PeriodRelations.Kodaira.Results.holds :
    PeriodRelations.Kodaira.Results :=
  @PeriodRelations.Kodaira.Results.of_hypotheses
    (@Analytic.IntegralClassDetects.assembled)

theorem PeriodRelations.Picard.Algebraization.holds :
    PeriodRelations.Picard.Algebraization :=
  @PeriodRelations.Picard.Algebraization.of_hypotheses
    (@Analytic.AlgebraizeMap.assembled)
    (@QC.GAGA.assembled)
    (@PeriodRelations.Kodaira.Results.holds)

end OAI.NumberTheory.Transcendence
