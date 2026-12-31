module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FormsStableHeight
public import OAI.NumberTheory.Langlands.Viz
public import OAI.NumberTheory.Langlands.ED.Closure
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Canonical
public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.FundamentalCurve.FCScalar.Scalar
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Return
import OAI.NumberTheory.Langlands.FundamentalCurve.Standard
import OAI.NumberTheory.Langlands.ED.Standard.ClosureTorsion
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSCClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.DevCap
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLevelScores.ShadowClosureAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ToSt
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StableSpine
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FC
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameClosureLevel
import OAI.NumberTheory.Langlands.FundamentalCurve.FrameClosureBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.MeterClosureRun
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing.MeterClosureBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelPrice
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSupply.Pack
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveManyScalars.Field
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompression.Compression
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Mount
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI.TowerAPIClosure
import OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution.Realizes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure

/-!
# Stable stage (actual theorem)
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ED Forms ArithmeticIntersections Arith
open scoped ED.Standard Forms.Actual FCScalar

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid]

@[expose] public def Exhibits (L : T.Level) : Prop :=
  ∃ (_ : SecondCountableTopology T.K) (_ : L.CoreScores) (_ : L.Running),
    Uncountable B.k ∧ T.CoherentHeight ∧ T.CoherentSt ∧ L.Stable ∧
    L.HasToSt ∧ L.StableHeight ∧ L.Showcase

public theorem stableStage (L : T.Level) : L.Exhibits := by
  let := haveSC
  let := HaveLevelScores.proved
  let := L.outlook_spine
  let := L.stock_proved
  let := L.running_proved
  let := L.stable_spine
  let := L.hasToSt_spine
  let := L.stableHeight_spine
  let := HaveManyScalars.proved
  let := HavePricing.proved
  let := HaveFrameCalibration.proved
  let := HaveSupply.proved
  let := HaveSupply.pencils B
  let := HaveCompression.proved
  let : L.Routes := {
    prices := ⟨fun M => (HavePricing.priced M _).regular,
      fun M => (HavePricing.priced M _).carries⟩
    wire := fun _ hx => L.pricedWire L.priced hx
    rank := by
      intro r hr
      obtain ⟨X, h⟩ := Stock.any_rank (L := L) _ hr.le
      exact ⟨X, (L.size_wire _).trans h⟩
    compress := HaveCompression.compress L
  }
  let := TowerAPI.proved
  let := BasedLifts.proved
  let := ResolutionAPI.proved_false
  let := BasedUniqueAPI.proved
  let := BasedTestAPI.proved
  let := L.complete
  have h := L.D.sub.horiz_valid false (by simp)
  let : L.D.sub.arithModel.R.Coherent := inferInstanceAs B.R.Coherent
  let : L.H.Coherent := h.realizes.coherent
  let := L.zoom h L.scales
  refine ⟨inferInstance, inferInstance, inferInstance,
    inferInstance, T.heightSpectrum.toCoherentHeight, T.coherentSt_spine,
    inferInstance, inferInstance, inferInstance, ?_⟩
  exact L.stableStage_of_route (L.hScalar_eq Base.ScalarCompat.compat)
    (HaveFrameCalibration.arith Outlook.valid _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
