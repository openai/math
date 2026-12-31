module

public import OAI.NumberTheory.Langlands.Base.Scalar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.Division.UnaryLaw
public import OAI.NumberTheory.Langlands.ED.Framed.FlatProductLaw.Flat
public import OAI.NumberTheory.Langlands.MotionSpectrum
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FrameSurj
public import OAI.NumberTheory.Langlands.FramePull
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FormsStableHeight
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelMetering
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StableKit.StableKit
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveManyScalars.Field
import OAI.NumberTheory.Langlands.StepProof
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLevelScores.ShadowClosureAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ToSt
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StableSpine
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FormsClosureStableHeight
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsClosureLanguage
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsClosurePinching
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FormsClosureStableKit

/-!
# Stable-height and metering, closing at the FC spine
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ED Forms

variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
  [SecondCountableTopology T.K]
variable [Division] [Division.Laws] [PencilExtension.{0}] [Division.UnaryLaw]
  [Framed.FlatProductLaw] [Algebra K0 B.k] [B.ScalarCompat] [Points B.k]
  [Points.FramesAPI B.k] [Points.HeightAPI B.k] [Points.AccessAPI B.k]
  [Points.FramePull B.k] [Points.FrameSurj B.k]
  [HaveMotionSpectrum] (L : T.Level) [L.CoreScores]


public theorem stableHeight_spine : L.StableHeight := by
  have := HaveLevelScores.proved
  have : ∀ L : T.Level, L.HasToSt := by
    intro L
    have := L.stable_spine
    exact L.hasToSt_spine
  exact Tower.stableHeight_of_embeddings L

variable [HaveHeightSpectrum]

public theorem metering_valid_spine : L.metering.Valid := by
  have := L.stable_spine
  have := L.hasToSt_spine
  have := L.stableHeight_spine
  exact L.metering_valid_of_stableHeight

public theorem metering_compat_spine {M : T.Level} [M.CoreScores]
    (h : L ≤ M) (hle : L.height ≤ M.height) :
    L.metering.Compat M.metering (AlgHom.id _ _)
      ⟨Submodule.inclusion hle, fun _ => rfl⟩ := by
  have := L.stable_spine
  have := L.hasToSt_spine
  have := L.stableHeight_spine
  have := M.stable_spine
  have := M.hasToSt_spine
  exact L.metering_compat_of_stableHeight h hle

public theorem stableKit_spine : L.StableKit L.metering := by
  have := L.stable_spine
  have := L.hasToSt_spine
  have := L.stableHeight_spine
  have := HaveManyScalars.proved
  have := RatPSD.stepAction
  have := haveOmega B.k
  have := havePinching B.k
  exact L.stableKit_of_pinching

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
