module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid

/-! Component theorem, Paper 2 Part III. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

class HaveComponent : Prop where
  component {B : Base} [B.Valid] (T : Tower B) [T.Valid] : ComponentArtin T.K

attribute [instance] HaveComponent.component

end OAI.NumberTheory.Langlands.FundamentalCurve
