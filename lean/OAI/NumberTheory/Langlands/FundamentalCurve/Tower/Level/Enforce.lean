module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Compact
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelKit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Plays
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Enforces
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Infra
public import OAI.NumberTheory.Langlands.FundamentalCurve.Level
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Closed
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.ClockRead
public import OAI.NumberTheory.Langlands.StepAction
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixRoom
import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Assemble
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Sites

/-! Geometric detector bridge at levels. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Forms Pairing HeckeLFunctions

variable {B : Base} [B.R.NeutralTensor] [B.Valid]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    [HaveCurve] [HaveSupply]

theorem close_stage (L : T.Level)
    (closed : ∀ c, (L.game.stage c).ClosedTheorem)
    (c : Context L.ground.Z) (hc : 0 < c.n) :
    (L.game.stage c).CanCloseColumns :=
  closed c <| (L.hasClear hc).matrixRoom L.frame_good.toSound (L.merges _ (L.amplifies c))

variable [Points B.k] [Uncountable B.k] [Points.HeightAPI B.k] [RatPSD.StepAction]
    [HaveComponent B.k] [HaveOmega B.k] [ClockRead B.k]

theorem flies {L : T.Level} {H : Harmonic L.ground.K} {m : Metering (L.kit H)}
    {n} (hn : 0 < n) (axis : Axes.Has m n) :
    m.Flies n :=
  have : NeZero n := ⟨hn.ne'⟩
  axis.flies (L.kit_valid H) L.diffuse

public theorem stackEnforces {L : T.Level} [L.CompactLaws]
    {H : Harmonic L.ground.K} {m : Metering (L.kit H)} {o : L.ground.Retained}
    (closed : ∀ c, (L.game.stage c).ClosedTheorem)
    (b : StackPlays m o) (axis : Axes.Has m 1) :
    m.StackEnforces :=
  Metering.stackEnforces b.localizes (L.kit_valid H)
    (L.close_stage closed _ Nat.one_pos)
    (@singleRules _ _ _ _ L inferInstance inferInstance)
    b.stack.sees b.stack.setup (flies Nat.one_pos axis)

public theorem curveEnforces [HaveExtraScores]
    [(full (T := T)).CompactLaws] [(full (T := T)).arena.Rich]
    {H : Harmonic (full (T := T)).ground.K} {m : Metering ((full (T := T)).kit H)}
    {o : (full (T := T)).ground.Retained}
    (closed : ∀ c, ((full (T := T)).game.stage c).ClosedTheorem)
    (b : CurvePlays m o) (axis : ∀ n, 0 < n → Axes.Has m n) :
    m.CurveEnforces :=
  Metering.curveEnforces b.localizes ((full (T := T)).kit_valid H)
    (@curveRules _ _ _ _ (full (T := T)) inferInstance inferInstance)
    b.curve.sees b.curve.setup
    (fun _ hn => close_stage _ closed _ hn)
    (fun n hn => flies hn (axis n hn))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
