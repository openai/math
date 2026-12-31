module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid

/-! Second countability conclusion (P2 §14). -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open TopologicalSpace

/-- Every valid tower over a valid base is second countable. -/
class HaveSC : Prop where
  sc {B : Base} [B.Valid] (T : Tower B) [T.Valid] : SecondCountableTopology T.K

attribute [instance] HaveSC.sc

end OAI.NumberTheory.Langlands.FundamentalCurve
