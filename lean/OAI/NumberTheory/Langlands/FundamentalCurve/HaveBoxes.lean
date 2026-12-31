module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveMixed
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBoxes.Boxes

/-! ContactBoxes interface in the arithmetic setting. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

class HaveBoxes : Prop extends HaveMixed where
  towerContactBoxes {B : Base} [B.Valid] (T : Tower B) [T.Valid] : ContactBoxes T.K

attribute [instance] HaveBoxes.towerContactBoxes

end OAI.NumberTheory.Langlands.FundamentalCurve
