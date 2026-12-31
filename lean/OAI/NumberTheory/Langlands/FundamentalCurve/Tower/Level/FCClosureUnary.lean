module

public import OAI.ArithmeticGeometry.Langlands.FundamentalCurve.Metering
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.UnaryFC
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Ready
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsClosureLanguage
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FC
import OAI.NumberTheory.Langlands.StepProof
import OAI.NumberTheory.Langlands.HeckeLFunctions.Detection.Single.SingleClosure

/-! Unary FC on X and the curve. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open HeckeLFunctions

open ED Forms

attribute [local instance]
  haveOmega RatPSD.stepAction Detection.Single.proved

variable {B : Base} [B.R.NeutralTensor] [B.Valid]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    [Division] [Division.Laws] [PencilExtension.{0}]
    [HaveMotionSpectrum] [HaveHeightSpectrum]
    [Division.UnaryLaw] [Framed.FlatProductLaw] [Framed.ProductLaw]
    [Algebra K0 B.k] [B.ScalarCompat] [Points B.k] [Points.FramesAPI B.k]
    [Points.HeightAPI B.k] [Points.AccessAPI B.k] [Points.FramePull B.k] [Points.FrameSurj B.k]

theorem stackFC_spine (L : T.Level) [L.CoreScores] [L.CompactLaws] (o) :
    L.StackFC L.metering o := by
  exact stackReady L (stableKit_spine L) o

theorem curveFC_spine [(full (T := T)).CoreScores] [(full (T := T)).CompactLaws] (o) :
    (full (T := T)).CurveFC (full (T := T)).metering o := by
  exact curveReady (stableKit_spine _) o

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
