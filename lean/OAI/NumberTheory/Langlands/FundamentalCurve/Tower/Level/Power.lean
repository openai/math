module

public import OAI.ArithmeticGeometry.Langlands.FundamentalCurve.Metering
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.PowerFC
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Detection.API
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FCClosureUnary
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsClosureLanguage
import OAI.NumberTheory.Langlands.StepProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CurveFC.Power

/-! FC for P3, given Many. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open HeckeLFunctions

open ED Forms

variable {B : Base} [B.R.NeutralTensor] [B.Valid]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    [Division] [Division.Laws] [PencilExtension.{0}]
    [HaveMotionSpectrum] [HaveHeightSpectrum]
    [Division.UnaryLaw] [Framed.FlatProductLaw] [Framed.ProductLaw]
    [Algebra K0 B.k] [B.ScalarCompat] [Points B.k] [Points.FramesAPI B.k]
    [Points.HeightAPI B.k] [Points.AccessAPI B.k] [Points.FramePull B.k] [Points.FrameSurj B.k]

public theorem powerFC_many [(full (T := T)).CoreScores] [(full (T := T)).CompactLaws] (o)
    (many : Detection.Many (full (T := T)) (full (T := T)).metering) :
    (full (T := T)).PowerFC (full (T := T)).metering o := by
  let := haveOmega B.k
  let := RatPSD.stepAction
  exact (curveFC_spine o).power many

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
