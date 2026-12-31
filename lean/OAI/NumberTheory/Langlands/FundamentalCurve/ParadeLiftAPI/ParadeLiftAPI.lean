module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalParadeLiftAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ReflectLift
import OAI.NumberTheory.Langlands.FundamentalCurve.PennantLiftAPI.PennantLiftAPI

/-! # Renewal closure: ParadeLiftAPI -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ED

theorem ParadeLiftAPI.proof [Division] : ParadeLiftAPI := by
  let := PennantLiftAPI.proof
  exact ParadeLiftAPI.of_pennant

end OAI.NumberTheory.Langlands.FundamentalCurve
