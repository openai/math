module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Fabric
public import OAI.NumberTheory.Langlands.FundamentalCurve.GameLevelAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.UnaryStage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Context.ContextShift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.StandardCanvas

/-!
# Concrete span
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open Shadow Standard
open scoped Ac

variable {B : Base} [B.R.NeutralTensor]

variable (T : Tower B) [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]

open Context

local notation "U" => free T.high.ground.Z 1

/-- Concrete span of the unary stack (`L.game` at `free 1`) and the standard curve,
including deletion and time. -/
@[instance_reducible]
def canvas : Canvas B.k where
  Wire := B.Live
  pool := B.pool
  d := B.model
  G := T.high.ground
  A := T.high.arena
  F := T.low.ground
  B := T.low.arena
  E := Evaluations B
  M := (U).Pose
  D := T.mid
  X := T.right
  Y := T.high.game.stage U
  includes := Fabric.includes (T := T)
  pose z _ := z
  unary := T.high.operators.single_stage
  flow z := T.high.game.subst (shift U z)
  flow_one := T.high.game.subst_id _
  flow_mul z w := (T.high.game.subst_comp (shift U z) (shift U w)).symm
  flow_act _ _ := rfl
  flow_refl _ _ := rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
