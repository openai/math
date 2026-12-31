module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.LiteralChoir
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.MotionSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.ChoirProof
import OAI.NumberTheory.Langlands.BaseFormCompleteAPI.FormCompleteClosure
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FCClosureOutlook
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.RunAtlas
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.FundamentalCurve.FixedAPI.FixedAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum

/-!
# Literal attainment: providing Choir
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal

open ED ArithmeticIntersections Arith

variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
variable [Division] [Division.Laws] [PencilExtension.{0}] [HaveMotionSpectrum]

public theorem choir_spine (hc : T.CoherentHeight) (L : T.Level) : Choir L := by
  let := BaseFormCompleteAPI.proved
  let := ResolutionAPI.proved_false
  let := BasedUniqueAPI.proved
  let := HaveAtlas.proved
  let := FixedAPI.proof
  let := HaveSpectrum.proved
  let := L.outlook_spine
  have v := Outlook.ambient_valid (L := L)
  refine choir v hc (fun q => ?_) L
  obtain ⟨A,hA,hU⟩ := HaveAtlas.valid T
  exact ⟨_,_,_,FixedAPI.claims B.exists_ec (A.runSetup q) v⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
