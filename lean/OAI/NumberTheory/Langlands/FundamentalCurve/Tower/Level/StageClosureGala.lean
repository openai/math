module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.EncoreGala
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.MotionSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.GalaProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StageClosureBooking
import OAI.NumberTheory.Langlands.FundamentalCurve.CylClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.FundamentalCurve.BraidPrepClosure
import OAI.NumberTheory.Langlands.BaseFormCompleteAPI.FormCompleteClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI

/-!
# Closing the gala on the ED spine
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ED ArithmeticIntersections Arith

variable [Division] [Division.Laws] [PencilExtension.{0}] [HaveMotionSpectrum] [HaveHeightSpectrum]
variable {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B) [T.Valid]

public theorem gala_spine [SecondCountableTopology T.K] : Gala (full : T.Level) := by
  let := booking_spine (full : T.Level)
  let := SetupPricesAPI.proof
  let := haveCylRules
  let := HaveAtlas.proved
  let := braidPrepTheory
  let := BaseFormCompleteAPI.proved
  exact gala

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
