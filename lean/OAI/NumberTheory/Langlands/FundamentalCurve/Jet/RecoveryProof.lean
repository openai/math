module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Test
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.TiltAPI
public import OAI.NumberTheory.Langlands.SpCylAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Estimate
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Active.MotionContinuous
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PreTest

/-!
# Recovery for motion tests
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith

public theorem recoveryAPI [TiltAPI] [EvalRank] [SpCylAPI] : RecoveryAPI where
  test := fun ht hl hs _ _ _ test => test.release ht hl hs
  recovery := fun ht hl => {
    pitch_match := fun _ hp e => Active.pitch_match ⟨ht,hl,hp⟩ e
    localAt := fun _ hp _ hm => Active.localAt ⟨ht,hl,hp⟩ hm
    continuous := fun hp r => Active.continuous ⟨ht,hl,hp⟩ r
    estimate := by rintro _ _ ⟨_,test⟩; exact test.estimates ht hl
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
