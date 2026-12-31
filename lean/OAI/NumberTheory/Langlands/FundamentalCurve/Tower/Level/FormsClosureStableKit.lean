module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelMetering
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StableKit.StableKit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsPinching
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.GenStableKit
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Closed.Stable
import OAI.NumberTheory.Langlands.FundamentalCurve.Global.Proof
import OAI.NumberTheory.Langlands.FundamentalCurve.HeatProof
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing.MeterClosureBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.MeterClosureRun
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Transverse
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow.Shadow
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Table
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Stable
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.StageRealize
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Unary.Unary
import OAI.NumberTheory.Langlands.FundamentalCurve.Game.UnaryStage

/-!
# Metering after stable-height equality and pinching
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Forms ED

variable [Division] [HaveHeightSpectrum] {B : Base} [B.Valid] [B.R.NeutralTensor]
  [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k] [Points.HeightAPI B.k]
  [Points.AccessAPI B.k]
  {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
  (L : T.Level) [L.CoreScores] [L.HasToSt] [L.StableHeight]

attribute [local instance]
  HaveShadow.proved HavePricing.proved running_proved gameTable feeLaw_proved

open scoped Forms.Closed

public theorem metering_valid_of_stableHeight : L.metering.Valid := by
  exact L.valid_metering (Closed.priced L)

public theorem metering_compat_of_stableHeight {M : T.Level} [M.CoreScores] [M.HasToSt]
    (h : L ≤ M) (hle : L.height ≤ M.height) :
    L.metering.Compat M.metering (AlgHom.id _ _)
      ⟨Submodule.inclusion hle, fun _ => rfl⟩ := by
  exact L.compat_metering h hle

public theorem stableKit_of_pinching [HaveOmega B.k] [RatPSD.StepAction] [Pinching B.k] :
    L.StableKit L.metering := by
  have := Global.recovery
  have := haveHeat
  have := CoreScores.play (L := L)
  refine L.genStableKit (Closed.priced L) ?_ _ fun z x => (L.harmonic_pull z x).symm
  exact (L.operators.single_stage.pure L.frame_good).stateSplittable'
    L.wires.clearRoom L.frame_good
    (Wires.Frame.rect_of_stable (Supply.stable (L := L)))
    (Wires.Frame.rotates_of_stable (Supply.stable (L := L))) L.kerSplit

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
