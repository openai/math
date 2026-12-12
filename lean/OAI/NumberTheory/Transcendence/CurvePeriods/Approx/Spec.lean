module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Plan
public import OAI.NumberTheory.Transcendence.CurvePeriods.Projective.Spec

/-!
# Sharp approximation for periods: statements

For the conditional counting theorem (including targets at finite
places) see also `Count.IntegerCount` in `Approx.Plan`.
For concrete examples not mentioning the period field, see also
`Approx.Defs`.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

namespace Approx

def PeriodRank : Prop := RankLaw PeriodReal

def PeriodLists : Prop := ListLaw PeriodReal

def PeriodRealLaw : Prop := RealLaw PeriodReal

def PeriodMV : Prop := MVLaw PeriodReal

def PeriodComplexLaw : Prop := ComplexLaw PeriodComplex

def PeriodForm : Prop := FormLaw PeriodComplex

def PeriodExtension : Prop := ExtensionLaw PeriodComplex

def PeriodComplexMV : Prop := ComplexMVLaw PeriodComplex

end Approx

namespace Count

def PeriodCount : Prop := Law ∅ PeriodReal (fun _ ↦ ⊥)

def PeriodNearest : Prop := NearestLaw PeriodReal

def PeriodCubic : Prop :=
  ∃ y : ℝ, (y : ℂ) = riemannZeta 3 ∧ Cubic.Conclusion Real.pi y

end Count

/-! ## Auxiliary inputs -/

namespace Approx

open scoped ComplexConjugate

def ConjStable : Prop := ∀ z ∈ PeriodComplex, conj z ∈ PeriodComplex

def PiTranscendental : Prop := Transcendental ℚ Real.pi

def PiPeriod : Prop := Real.pi ∈ PeriodReal

def CubicPair : Prop :=
  ∃ y : ℝ, (y : ℂ) = riemannZeta 3 ∧ y ∈ PeriodReal ∧
    AlgebraicIndependent ℚ ![Real.pi, y]

end Approx

end OAI.NumberTheory.Transcendence.CurvePeriods
