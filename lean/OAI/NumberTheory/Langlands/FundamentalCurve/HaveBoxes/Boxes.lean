module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveBoxes
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Backdrop
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Arithmetic

/-! Closure target: existence of boxes. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem HaveBoxes.proved : HaveBoxes := by
  have := ContactBox.Backdrop.proved
  open ContactBox in exact arithmetic_boxes

end OAI.NumberTheory.Langlands.FundamentalCurve
