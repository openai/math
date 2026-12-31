module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StableKit.StableKit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Plays
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Enforces
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Detection.API
public import OAI.NumberTheory.Langlands.StepAction
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StableKit.LevelAnchor
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Enforce
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCurve.CurveClosureBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSupply.Pack
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveManyScalars.Field
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsClosureComponent
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.ClockProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Saturation
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveExtraScores.Extra
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Upstream

/-! Detection closure over the Single, Many interfaces. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Forms Pairing HeckeLFunctions

attribute [local instance]
  HaveCurve.proved HaveSupply.proved HaveManyScalars.proved haveComponent haveClockRead
  HaveExtraScores.proved gameRich

variable {B : Base} [B.R.NeutralTensor] [B.Valid]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    [Points B.k] [Points.HeightAPI B.k] [HaveOmega B.k] [RatPSD.StepAction]

theorem enforce_stack [Detection.Single] {L : T.Level} [L.CompactLaws]
    {H : Harmonic L.ground.K} {m : Metering (L.kit H)} {o}
    (s : L.StableKit m) (b : StackPlays m o) :
    m.StackEnforces := by
  exact stackEnforces (fun _ => Shadow.Stage.closedTheorem _) b (Detection.Single.one L m (s.anchors b))

theorem enforce_curve [(full (T := T)).CompactLaws]
    {H : Harmonic (full (T := T)).ground.K} {m : Metering ((full (T := T)).kit H)} {o}
    (b : CurvePlays m o) (h : Detection.Many (full (T := T)) m) :
    m.CurveEnforces := by
  exact curveEnforces (fun _ => Shadow.Stage.closedTheorem _) b (fun _ => h)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
