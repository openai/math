module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalSaturationAPI
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.FundamentalCurve.Saturate
import OAI.NumberTheory.Langlands.FundamentalCurve.FixedAPI.FixedAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.StageAPI

/-! # Renewal closure: SaturationAPI -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ED

theorem SaturationAPI.proof [Division] [Division.Laws] [PencilExtension.{0}] : SaturationAPI := by
  let := FixedAPI.proof
  let := Renewal.StageAPI.proof
  exact SaturationAPI.of_stage

end OAI.NumberTheory.Langlands.FundamentalCurve
