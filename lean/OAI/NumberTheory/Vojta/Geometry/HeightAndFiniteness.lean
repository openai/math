module

public import OAI.NumberTheory.Vojta.Geometry.AlgebraicPoint.OpenHeightBound
public import OAI.NumberTheory.Vojta.Geometry.Lang.IntegralSections
public import OAI.NumberTheory.Vojta.Geometry.Exceptional.Properties
public import OAI.NumberTheory.Vojta.Geometry.Numerical.SlopeBounds
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Discrepancy
import OAI.NumberTheory.Vojta.Geometry.Height.HeightAndCounting
import OAI.NumberTheory.Vojta.Geometry.TruncatedBound
import OAI.NumberTheory.Vojta.Geometry.DenseOpen.UniformPositivity
import OAI.NumberTheory.Vojta.Geometry.Exceptional.Locus
import OAI.NumberTheory.Vojta.Geometry.Numerical.ThresholdPositivity
import OAI.NumberTheory.Vojta.Geometry.OpenHeight.Bound
import OAI.NumberTheory.Vojta.Geometry.Lang.NumberFields
import OAI.NumberTheory.Vojta.Geometry.Lang.Induction
import OAI.NumberTheory.Vojta.Geometry.Marking.VerticalDivisors
import OAI.NumberTheory.Vojta.Geometry.AlgebraicPoint.TruncatedBoundOfClosedPoints
import OAI.NumberTheory.Vojta.Geometry.AlgebraicPoint.OpenBoundOfClosedPoints

/-! # Height and finiteness theorems for framed line bundles -/

namespace OAI.NumberTheory.Vojta.Geometry

public theorem truncatedInequality : AlgebraicPoint.TruncatedHeightInequality :=
  truncatedBound_of_closedPoints closedPointTruncatedBound

public theorem exceptional_valid : ExceptionalLocusTheorem :=
  exceptionalLocusTheorem canonicalSpec DenseOpen.denseOpen

public theorem thresholds_valid : PositiveGeometricThreshold :=
  positiveGeometricThreshold exceptional_valid

private theorem closedPointOpenBound : ClosedPointOpenHeightBound :=
  openHeightBound_of_truncatedBound closedPointTruncatedBound heightSpec countSpec thresholds_valid canonicalSpec

public theorem openHeightBound : AlgebraicPoint.HeightBoundOnOpen :=
  openBound_of_closedPoints closedPointOpenBound

public theorem integralFiniteness : IntegralFinitenessTheorem :=
  Lang.integralFiniteness_of_numberFields exceptional_valid (Mark.marking canonicalSpec exceptional_valid)
    (numberFieldFiniteness_of_heightBound closedPointOpenBound heightSpec countSpec thresholds_valid)

end OAI.NumberTheory.Vojta.Geometry
