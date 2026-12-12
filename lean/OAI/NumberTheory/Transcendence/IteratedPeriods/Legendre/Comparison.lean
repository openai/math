module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.LegendreCharts
import OAI.NumberTheory.Transcendence.IteratedPeriods.LegendreRecovery
import OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyComparison
import OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticPeriodRecovery
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import OAI.NumberTheory.Transcendence.Proofs.JointPeriods

public section

theorem OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.LocalSolutions.holds :
    OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.LocalSolutions :=
  @OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.localSolutions_of_period_branches
    (@OAI.NumberTheory.Transcendence.MixedTate.Elliptic.JTheory.assembled)
    (@OAI.NumberTheory.Transcendence.IteratedPeriods.ellipticPeriodBranchTheory)

theorem OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.ComparisonMatrices.holds :
    OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.ComparisonMatrices :=
  @OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.comparisonMatrices_of_period_tables
    (@OAI.NumberTheory.Transcendence.Geo.Comparison.assembled)
    (@OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame.ellipticCohomologyCalibration)
    (@OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.LocalSolutions.holds)

theorem OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.ComparisonCharts.holds :
    OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.ComparisonCharts :=
  @OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.comparisonCharts_of_period_tables
    (@OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.LocalSolutions.holds)
    (@OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.ComparisonMatrices.holds)
