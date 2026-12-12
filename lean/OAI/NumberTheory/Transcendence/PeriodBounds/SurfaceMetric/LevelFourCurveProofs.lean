module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelFourCurve
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelFourCurveProof
import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import OAI.NumberTheory.Transcendence.Schanuel.Proof
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelThreeCurveProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Rudder.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Rudder :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Rudder.of_prerequisites
    (@OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.ExistsLambda.holds)
    (@OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Ballast.holds)
