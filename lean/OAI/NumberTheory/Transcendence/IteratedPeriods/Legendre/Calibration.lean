module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry.Charts
import OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry.Comparison
import OAI.NumberTheory.Transcendence.IteratedPeriods.FrameComparison
import OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManinTheorem
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Comparison

public section

theorem OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry.CalibrationDictionary.holds :
    OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry.CalibrationDictionary :=
  @OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry.CalibrationDictionary.of_prerequisites
    (@OAI.NumberTheory.Transcendence.Geo.Comparison.assembled)
    (@OAI.NumberTheory.Transcendence.IteratedPeriods.FamilyCalibration.holds)
    (@OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManinTheory.holds)
    (@OAI.NumberTheory.Transcendence.IteratedPeriods.FamilyVariation.holds)
    (@OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.ComparisonCharts.holds)
