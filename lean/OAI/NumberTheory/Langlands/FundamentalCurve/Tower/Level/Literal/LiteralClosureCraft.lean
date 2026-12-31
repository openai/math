module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Tunes
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Facing
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.MotionSpectrum
public import OAI.NumberTheory.Langlands.Base.Scalar
public import OAI.NumberTheory.Langlands.ED.Framed.FlatProductLaw.Flat
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.LiteralCraft
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Overture
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.LiteralClosureChoir
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FCClosureOutlook
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.AlignClosureFactory
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StageClosureBench
import OAI.CategoryTheory.Langlands.DiffuseClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameClosureLevel
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Mount
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ScalesDegree.Translate
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI.TowerAPIClosure

/-!
# Literal attainment: providing Crafted
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal

open ED ArithmeticIntersections Arith Forms

variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
variable [Division] [Division.Laws] [PencilExtension.{0}] [HaveMotionSpectrum]
variable [HaveHeightSpectrum] [SecondCountableTopology T.K]
variable [Framed.ProductLaw] [Algebra K0 B.k] [B.ScalarCompat]
variable [Points B.k] [Points.FramesAPI B.k]

public theorem crafted_spine {L : T.Level} [L.CoreScores] [L.Running]
    (hc : T.CoherentHeight) (h : Facing L.metering LinearIsometry.id) :
    Crafted L := by
  let := L.outlook_spine
  let := L.stock_proved
  let := L.benchKit_proved
  have e := Base.ScalarCompat.compat (B := B)
  let := L.mint_proved e
  refine crafted h fun n hn => ?_
  obtain ⟨Z,hz,t,ht⟩ := Stock.diffuse_spect (L := L)
  refine ⟨_, gear (Z := Spool.hard L Z) (L.hScalar_eq e) hz ht hn, audition (choir_spine hc _) ?_⟩
  let := TowerAPI.proved
  let := BasedLifts.proved
  let := ResolutionAPI.proved_false
  let := BasedUniqueAPI.proved
  exact L.scales.translate_deg (L.D.sub.horiz_valid false (by simp))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
