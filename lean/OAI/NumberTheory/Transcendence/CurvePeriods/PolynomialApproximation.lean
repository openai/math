module

public import OAI.NumberTheory.Transcendence.Proofs.PolynomialApproximation

/-! # Polynomial approximation and the curve-period subspace theorem -/

public section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

theorem Approx.pi_polynomial_approximation : Approx.Headline Real.pi :=
  Approx.PiHeadline.assembled

theorem real_curve_period_approximation : Approx.PeriodRealLaw :=
  OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PeriodRealLaw.assembled

theorem curve_period_subspace_theorem : ProjectiveTheorem :=
  OAI.NumberTheory.Transcendence.CurvePeriods.ProjectiveTheorem.assembled

theorem curve_period_subspace_theorem_int : IntegerTheorem :=
  OAI.NumberTheory.Transcendence.CurvePeriods.IntegerTheorem.assembled

end OAI.NumberTheory.Transcendence.CurvePeriods
