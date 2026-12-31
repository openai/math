module

public import OAI.NumberTheory.Langlands.LMS.SyncAPI
import OAI.NumberTheory.Langlands.LMS.Pricing.Ground
import OAI.NumberTheory.Langlands.LMS.Pricing.Farout
import OAI.NumberTheory.Langlands.LMS.Close

/-! # Discharge HaveSync -/

namespace OAI.NumberTheory.Langlands.LMS

universe u

public theorem haveSync : HaveSync.{u} := by
  exact Pricing.issue_sync Pricing.lever Pricing.tilt

end OAI.NumberTheory.Langlands.LMS
