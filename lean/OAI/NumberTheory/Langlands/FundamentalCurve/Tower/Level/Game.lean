module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Framed

/-!
# The game at a level

This includes the binary class via `L.denoms` and the palette via the
capacity chosen for all contexts by `B.palette`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Shadow

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K] (L : T.Level)

@[implicit_reducible] def gameLayers : Wires.Denoms.Layers L.ground B.model :=
  L.denoms.layers L.frame

@[implicit_reducible] def gameStage (c : Context L.ground.Z) : Stage (fun _ : c.Pose => B.model) :=
  ⟨L.gameLayers.layer c, B.palette c.Pose⟩

@[implicit_reducible] def gameDenom : Pattern L.ground.Z →
    (L.ground.Z → L.ground.Z → B.model.R) → Prop :=
  L.denoms.OnPool L.frame

/-- The game of the curve. By construction the game for the
framed model `L.frame`, as in `Wires.Denoms.Framed`. We spell out
certain fields to see the base pool definitionally. -/
abbrev game : Game L.ground B.k where
  Wire := B.Live
  pool := B.pool
  model := B.model
  stage := L.gameStage
  bg_subst := L.gameLayers.stable
  depth := L.score.nu
  Denom := L.gameDenom

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
