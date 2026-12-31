module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Forward
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Charge

import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.SolutionsProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.First
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.ChargeProof

/-! P6 solution and charge theorems. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

universe u

attribute [local instance] _root_.OAI.NumberTheory.Langlands.FundamentalCurve.enoughParam

variable {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid]

/-- P6 ex:allsolutions. -/
theorem solutionsTower : Solutions T.K :=
  (Closure.forward T).solutions

/-- With `solutionsTower`: P6 ex:first. -/
theorem firstTower : First T.K :=
  (Closure.forward T).first

/-- P6 ex:charge: applies to each P5 output (cf. `Charge.triple`). -/
theorem chargeTower : Charge.{u} T.K :=
  (Closure.forward T).charge

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
