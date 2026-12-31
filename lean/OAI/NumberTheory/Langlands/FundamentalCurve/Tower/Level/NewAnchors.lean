module

public import OAI.ArithmeticGeometry.Langlands.FundamentalCurve.Metering
public import OAI.NumberTheory.Langlands.JetCriterion
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FC
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StableKit.LevelAnchor
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FCClosureUnary
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Retained

/-! Metering anchors via unary book plays. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ED Forms

variable {B : Base} [B.R.NeutralTensor] [B.Valid]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    [Division] [Division.Laws] [PencilExtension.{0}]
    [HaveMotionSpectrum] [HaveHeightSpectrum]
    [Division.UnaryLaw] [Framed.FlatProductLaw] [Framed.ProductLaw]
    [Algebra K0 B.k] [B.ScalarCompat] [Points B.k] [Points.FramesAPI B.k]
    [Points.HeightAPI B.k] [Points.AccessAPI B.k] [Points.FramePull B.k] [Points.FrameSurj B.k]
    (L : T.Level) [L.CoreScores] [L.CompactLaws]

public theorem anchors_spine : L.metering.Anchors := by
  exact L.stableKit_spine.anchors (L.stackFC_spine L.numbered).plays

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
