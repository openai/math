module

public import OAI.NumberTheory.Langlands.PrimeAct
import OAI.NumberTheory.Langlands.OC.PrimeActProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit

/-! Closure for Paper 1 prime incarnation. -/

public section

namespace OAI.NumberTheory.Langlands.OC

open ArithmeticIntersections

theorem havePrimeAct : HavePrimeAct := by
  exact @primeActProof (@Arith.HaveGroupingKit.grouping Arith.haveGroupingKit)

end OAI.NumberTheory.Langlands.OC
