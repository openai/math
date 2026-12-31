module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeSample
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.OptimizerLaws
public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.Valid

/-!
# Kernel optimizer laws at a level

Consequently (files SampleAction, SampleOptimization) horizontal cuts
are indeed computed by the level's D-system, and satisfy optimization there.
-/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections

/-- Single-level action and optimizer laws on any valid base. -/
class FundamentalCurve.SingleLevelActionAPI : Prop where
  laws (B : Base) [B.Valid] [B.R.Coherent]
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [IsCompactLie G] {m : PrimeMotion B.P G} :
    m.IsLevel → m.sample.OptimizerLaws

namespace ArithmeticIntersections.PrimeMotion.IsLevel

open FundamentalCurve

variable [SingleLevelActionAPI] {B : Base} [B.Valid] [B.R.Coherent]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G] {m : PrimeMotion B.P G}

theorem optimizerLaws (h : m.IsLevel) : m.sample.OptimizerLaws :=
  SingleLevelActionAPI.laws B h

theorem sampleAction (h : m.IsLevel) : m.sample.Action :=
  h.optimizerLaws.toAction

end ArithmeticIntersections.PrimeMotion.IsLevel
end OAI.NumberTheory.Langlands
