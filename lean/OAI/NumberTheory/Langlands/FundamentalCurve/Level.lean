module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Global
public import OAI.NumberTheory.Langlands.FundamentalCurve.Rule
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.GameLevelAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.GameLevelGeometryAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HorizonAPI

/-!
# The curve API

Notation `L.stack` (X), `L.curve` (presentation of Y and curve),
`L.onStack`, `L.line`, `L.plane`. Global packages `[HaveCurve]`, `[EnoughCurve]`.
-/

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites Context

namespace Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [SecondCountableTopology T.K] (L : T.Level)

/-! ### Objects -/

/-- Presentation of X. -/
abbrev stack : Display B.k := L.game.stack (free L.ground.Z 1)

/-- Marking on X. -/
abbrev onStack : Marks L.ground.Pt L.stack := L.game.single L.score

/-- Action map on X. -/
abbrev stackTurn (z : L.ground.Z) : DisplayMap L.stack L.stack :=
  L.game.diagram.map (shift _ z)

/-- Presentation of Y and the curve. Restricted; we also consider the
unrestricted, defeq `L.curve.unrestricted`, by `L.game.curve false`. -/
abbrev curve : Sites.Frame B.k L.ground.Z := L.game.curve true

/-- Marking on the curve. -/
abbrev line : Marks L.ground.Pt (L.curve.oneStage true) :=
  L.game.line true L.score true

/-- Marking on the square. -/
abbrev plane : Marks L.ground.Z (L.curve.twoStage true) :=
  L.game.plane true true

variable [L.CompactLaws]

/-! ### Packages of theorems

`StackFacts` at all levels. `CurveFacts` and `RecoveryFacts` only at full level.
-/

/-- Stack laws and classification, closed points, etc. -/
class StackFacts : Prop where
  stackRigid : (L.game.stage (free _ 1)).Rigid
  singleRules : L.game.SingleRules L.score
  stackDetects : L.onStack.Detects
  stackUnary : L.onStack.Unary L.stackTurn
  stackSigns : (L.game.stage (free _ 1)).Signs 1 L.score

/-- Basic laws on the curve. Also line orders classification. -/
class CurveFacts : Prop where
  curveRigid (c) : (L.game.stage c).Rigid
  curveRules : L.game.CurveRules L.score
  lineDetects (res sep) : (L.game.line res L.score sep).Detects
  lineUnary (res sep) :
    (L.game.line res L.score sep).Unary ((L.game.curve res).turnOne sep)

/-- Binary classification and calibration (uses horizon). -/
class RecoveryFacts : Prop where
  doubleDetects (p) : (L.game.double p).Detects
  planeDetects (res sep) : (L.game.plane res sep).Detects
  calibrates (res sep) :
    Calibrates (L.game.line res L.score sep) (L.game.plane res sep)

export StackFacts (stackRigid singleRules stackDetects stackUnary stackSigns)
export CurveFacts (curveRigid curveRules lineDetects lineUnary)
export RecoveryFacts (doubleDetects planeDetects calibrates)

end Tower.Level

open Tower.Level

/-! ### Global theorem packages -/

/-- Basic curve package (doesn't require binary horizon). -/
class HaveCurve : Prop extends HaveGeometry, HaveGame, HaveLevelScores where
  groundOrbits {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] (L : T.Level) : L.ground.OrbitRules
  stackFacts {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] (L : T.Level) [L.CompactLaws] : L.StackFacts
  curveFacts {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] [(full (T := T)).CompactLaws] :
    (full (T := T)).CurveFacts

attribute [instance] HaveCurve.groundOrbits HaveCurve.stackFacts HaveCurve.curveFacts

/-- Curve package including binary classification and calibration,
for both res choices and both Y and the separated curve. -/
class EnoughCurve : Prop extends HaveCurve, HaveHorizon, HaveCalibration where
  recoveryFacts {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] [(full (T := T)).CompactLaws] :
    (full (T := T)).RecoveryFacts

attribute [instance] EnoughCurve.recoveryFacts

namespace Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [SecondCountableTopology T.K] (L : T.Level) [L.CompactLaws]

/-- Closed points theorem on X. -/
theorem stackClosedPoints [L.StackFacts] [L.ground.OrbitRules] :
    L.onStack.ClosedPoints L.stackTurn :=
  L.stackUnary.spectrum.closedPoints

/-- Global functions X. -/
theorem stackGlobal [L.StackFacts] : L.stack.Global :=
  L.stackRigid.global

/-- Closed points on Y/curve. -/
theorem curveClosedPoints [L.CurveFacts] [L.ground.OrbitRules] (res sep) :
    (L.game.line res L.score sep).ClosedPoints ((L.game.curve res).turnOne sep) :=
  (L.lineUnary res sep).spectrum.closedPoints

/-- Global functions all stages. -/
theorem curveGlobal [L.CurveFacts] (res sep c) :
    ((L.game.curve res).stage sep c).Global :=
  L.game.stage_global (L.curveRigid c) res sep

end Tower.Level
end OAI.NumberTheory.Langlands.FundamentalCurve
