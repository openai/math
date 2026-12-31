module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Consequences
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Field

/-! Field formulas. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

public theorem fieldAPI : FieldAPI where
  fields _ := Laws.fieldLaws

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
