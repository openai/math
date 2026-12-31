module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalSeatedAPI
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.FundamentalCurve.BallotAPI.ClosureBallotAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI

/-! # Renewal closure: SeatedAPI -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ED

public theorem SeatedAPI.proof [Division] [Division.Laws] [PencilExtension.{0}] : SeatedAPI := by
  let := BallotAPI.proof
  let := SetupPricesAPI.proof
  exact BallotAPI.seated

end OAI.NumberTheory.Langlands.FundamentalCurve
