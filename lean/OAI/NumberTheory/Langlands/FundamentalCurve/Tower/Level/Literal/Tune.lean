module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Radio
public import OAI.NumberTheory.Langlands.ED.Framed.FlatProductLaw.Flat
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.MotionSpectrum
public import OAI.NumberTheory.Langlands.Base.Scalar
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.LiteralClosureCraft
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Repeal
import OAI.NumberTheory.Langlands.ED.Scalar.Valid.TileLaw
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.GroundTop
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ToSt
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StableSpine
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.MeterClosureRun
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Mirror
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing.MeterClosureBasic
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Transverse
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveManyScalars.Field
import OAI.CategoryTheory.Langlands.DiffuseClosure
import OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution.Realizes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI.TowerAPIClosure

/-!
# Literal attainment: closing attainment
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal

open ED ArithmeticIntersections Forms Pairing HeckeLFunctions

variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
variable [Division] [Division.Laws] [PencilExtension.{0}] [HaveMotionSpectrum]
variable [HaveHeightSpectrum] [SecondCountableTopology T.K]
variable [Framed.ProductLaw] [Algebra K0 B.k] [B.ScalarCompat]
variable [Points B.k] [Points.FramesAPI B.k] [Points.HeightAPI B.k]
variable [Points.AccessAPI B.k] [Framed.FlatProductLaw]

public theorem attain_spine {L : T.Level} [L.CoreScores] [L.CompactLaws]
    (hc : T.CoherentHeight) (hv : L.metering.Valid)
    {P : Permission L.ground.Z} [(orders P).Law]
    (gates : (orders P).Gates) (sees : L.game.SeesCurve L.score)
    (prices : Prices L.metering (room L P.n))
    {t : Tens P.n L.height} {h : Profiles P}
    (aligned : Aligned (orders P) (board P) (mainPanel P) L.metering t h) :
    Attained t h := by
  let := L.outlook_spine
  let := L.stable_spine
  let := L.hasToSt_spine
  let := L.running_proved
  have hn : Facing L.metering LinearIsometry.id :=
    facing_of_projection Stable.wireStable hv L.metering_perp L.metering_proj
  let := T.feeLaw_proved
  let := HaveManyScalars.proved
  let := HavePricing.proved
  let := TowerAPI.proved
  let := Arith.ResolutionAPI.proved_false
  let := L.complete
  let : L.D.sub.arithModel.R.Coherent := inferInstanceAs B.R.Coherent
  let : L.H.Coherent := (L.D.sub.horiz_valid false (by simp)).realizes.coherent
  obtain ⟨_,f⟩ := HavePricing.full L.H
  let : (meter L).Regular := hv.regular
  have : NeZero P.n := ⟨P.pos.ne'⟩
  exact attained prices (crafted_spine hc hn)
    (muting gates sees (hv.reading (room L P.n)))
    (repeal f ((Outlook.valid (L := L)).tileLaw f _)) aligned

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
