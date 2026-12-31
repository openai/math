module

public import OAI.NumberTheory.Langlands.LMS.ClosedAPI
import OAI.NumberTheory.Langlands.LMS.Pricing.Ground
import OAI.NumberTheory.Langlands.LMS.Pricing.ClosedProof
import OAI.NumberTheory.Langlands.LMS.JClosure

/-! # Discharge HaveClosed -/

namespace OAI.NumberTheory.Langlands.LMS

universe u v

public theorem haveClosed : HaveClosed.{u, v} := by
  let _ := jTheory.{u}
  exact Pricing.issue_closed (fun _ => Pricing.geom) (fun _ => Pricing.pushLaws)

end OAI.NumberTheory.Langlands.LMS
