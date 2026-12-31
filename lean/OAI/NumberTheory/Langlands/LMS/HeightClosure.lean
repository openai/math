module

public import OAI.NumberTheory.Langlands.LMS.HeightAPI
import OAI.NumberTheory.Langlands.LMS.Pricing.Ground
import OAI.NumberTheory.Langlands.LMS.Pricing.Farout
import OAI.NumberTheory.Langlands.LMS.JClosure

/-! # Discharge HaveHeight -/

namespace OAI.NumberTheory.Langlands.LMS

universe u v

public theorem haveHeight : HaveHeight.{u, v} := by
  let _ := jTheory.{u}
  exact Pricing.issue_height Pricing.torqueLaws (fun C _ _ G _ => Pricing.curve C G)

end OAI.NumberTheory.Langlands.LMS
