module

public import OAI.ArithmeticGeometry.Langlands.FundamentalCurve.Metering
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.UnaryFC
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StableKit.StableKit
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Detection.API
public import OAI.NumberTheory.Langlands.StepAction
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.UnaryFinish
import OAI.NumberTheory.Langlands.FundamentalCurve.WaveVoice
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StableKit.Plays
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Enforcement
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Music
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCurve.CurveClosureBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWaveClosure

/-! Unary FC closure using the Single and StableKit interfaces. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ED Forms Pairing HeckeLFunctions

variable {B : Base} [B.R.NeutralTensor] [B.Valid]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    [Division] [Division.Laws] [PencilExtension.{0}]
    [HaveMotionSpectrum] [HaveHeightSpectrum]
    [Framed.FlatProductLaw] [Framed.ProductLaw]
    [Algebra K0 B.k] [B.ScalarCompat] [Points B.k] [Points.FramesAPI B.k]
    [Points.HeightAPI B.k] [Points.AccessAPI B.k]
    [HaveOmega B.k] [RatPSD.StepAction] [Detection.Single]

theorem stackReady (L : T.Level) [L.CoreScores] [L.CompactLaws]
    (h : L.StableKit L.metering) (o) : L.StackFC L.metering o := by
  let := haveWave
  have p := h.stackPlays o
  exact stackFinish L.hasVoice p (enforce_stack h p) (L.music_plays p)

variable [(full (T := T)).CoreScores] [(full (T := T)).CompactLaws]

theorem curveReady
    (h : (full (T := T)).StableKit (full (T := T)).metering) (o) :
    (full (T := T)).CurveFC (full (T := T)).metering o := by
  let := HaveCurve.proved
  exact curveFinish (stackReady _ h o)
    (@curveRules _ _ _ _ (full (T := T)) inferInstance inferInstance)
    (h.curvePlays o)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
