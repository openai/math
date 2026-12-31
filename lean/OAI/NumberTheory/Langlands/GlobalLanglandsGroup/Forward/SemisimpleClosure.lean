module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalClosure
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Semisimple

/-! Preliminary transfer. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

attribute [local instance] _root_.OAI.NumberTheory.Langlands.FundamentalCurve.enoughParam

/-- P6 ex:semisimple. -/
theorem semiTower {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : Semi T.K :=
  semi

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
