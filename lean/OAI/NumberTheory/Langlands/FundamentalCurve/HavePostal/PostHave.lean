module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSlice.SliceHave
public import OAI.NumberTheory.Langlands.FundamentalCurve.Postal
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveProjectedMotion.OrbitsProjectedMotion

/-! Target for the prime laws. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

class HavePostal : Prop extends HaveSlice, HaveProjectedMotion where
  postal {B : Base} [B.Valid] (T : Tower B) [T.Valid] : Postal.Laws T.K

end OAI.NumberTheory.Langlands.FundamentalCurve
