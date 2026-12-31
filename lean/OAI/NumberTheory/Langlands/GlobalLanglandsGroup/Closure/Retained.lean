module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.Retained
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveProjectedMotion.OrbitClosureProjectedMotion
import OAI.NumberTheory.Langlands.Satake.ClassifyClosure

/-! At a retained prime. Use with Fun.timeTower giving Straight, i.e. existence of φ. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure

open FundamentalCurve

attribute [local instance] spine HaveProjectedMotion.proved

open ArithmeticIntersections

variable {B : Base} [B.Valid] (T : Tower B) [T.Valid]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G] (m : PrimeMotion B.P G) (φ : T.K →ₜ* G) (p : Nat.Primes)

theorem retained (hm : m.IsLevel) (hφ : T.Proj m (TimeGroup.map φ)) (hp : p ∈ m.retained) :
    Recovery.Retained T m φ p := by
  have := Satake.classify
  exact Recovery.retained T m φ p hm hφ hp

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure
