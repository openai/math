module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SectionGeneration
import OAI.NumberTheory.Langlands.FundamentalCurve.SectionGen
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI.TowerAPIClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure

/-! Closure for SectionGeneration. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

attribute [local instance]
  TowerAPI.proved
  LevelSourceAPI.proved
  KernelAPI.proved
  HaveTiltTrick.proved

public theorem SectionGeneration.proved : SectionGeneration := by
  exact sectionGeneration

end OAI.NumberTheory.Langlands.FundamentalCurve
