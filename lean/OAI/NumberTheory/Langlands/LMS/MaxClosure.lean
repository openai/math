module

public import OAI.NumberTheory.Langlands.LMS.MaxAPI
import OAI.NumberTheory.Langlands.LMS.Pricing.Ground
import OAI.NumberTheory.Langlands.LMS.Pricing.Farout
import OAI.NumberTheory.Langlands.LMS.Solar.FlowProof
import OAI.NumberTheory.Langlands.LMS.JClosure

/-! # Discharge HaveMax -/

namespace OAI.NumberTheory.Langlands.LMS

universe u v

public theorem haveMax : HaveMax.{u, v} := by
  let _ := jTheory.{u}
  apply Pricing.issue_max
  intro C _ _
  exact {
    lever := Pricing.lever C
    tilt := Pricing.tilt C
    torque := Pricing.torqueLaws C
    curve G _ := Pricing.curve C G
    push := Pricing.pushLaws
    flow := Solar.flowLaws
  }

end OAI.NumberTheory.Langlands.LMS
