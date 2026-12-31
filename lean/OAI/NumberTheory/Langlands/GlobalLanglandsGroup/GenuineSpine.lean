module

public import OAI.NumberTheory.Langlands.FundamentalCurve.EnoughParam
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Genuine

/-! Spine, cutting at the projected-Weil identification. Supplies
the canonical `HasLoc T.K` via `Genuine`. See `SpineClosure`. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

class GenuineSpine : Prop where
  base : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.EnoughParam
  genuine {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : GenuineWeil T.K

attribute [instance]
  GenuineSpine.base
  GenuineSpine.genuine

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
