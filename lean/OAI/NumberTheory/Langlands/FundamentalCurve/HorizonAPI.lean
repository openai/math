module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Game
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FarGerm
public import OAI.NumberTheory.Langlands.FundamentalCurve.BinaryResults
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Horizon

/-!
# The horizon theorem

`fc:binary:horizon` for the selected class; and the horizon criterion
at the game level.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

namespace Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
    (L : T.Level) [L.CompactLaws]

class FarRules : Prop where
  binary_horizon (d : L.FarChoices) (g : ReturnGerm B.P) : L.denoms.Horizon (d.ultra g)
  game_horizon (d : L.FarChoices) (g : ReturnGerm B.P) : L.game.Horizon (d.ultra g)

export FarRules (binary_horizon game_horizon)

theorem hasHorizon [L.FarRules] : L.game.HasHorizon := by
  intro β h
  obtain ⟨d⟩ : Nonempty L.FarChoices := inferInstance
  obtain ⟨g, e⟩ := d.via_beta h
  exact ⟨_, e, L.game_horizon d g⟩

end Tower.Level

open Tower.Level

class HaveHorizon : Prop where
  farRules {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] [(full (T := T)).CompactLaws] :
    (full (T := T)).FarRules

attribute [instance] HaveHorizon.farRules

end OAI.NumberTheory.Langlands.FundamentalCurve
