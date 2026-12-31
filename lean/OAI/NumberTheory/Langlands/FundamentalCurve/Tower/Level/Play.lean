module

public import OAI.NumberTheory.Langlands.FundamentalCurve.GameLevelAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HorizonAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Benchmarks
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Stamp
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.MillAmp
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.AmpPack
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Rig.GameResults

/-!
# Assembly of the game results

Carrying the abstract results over to the level setting.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
    (L : T.Level) [L.CoreScores]

private noncomputable def rig : L.denoms.Rig :=
  ⟨B.pool, B.model, L.frame, L.score, (fun c => B.palette c.Pose), L.frame_good,
    (inferInstance : Scores.Play B.model L.score)⟩

variable [L.ground.LambdaRules] [L.arena.Top]

/-- Table results require only shift (form of denominator). -/
theorem table_of_shift [Pattern.CylRules L.K] (h : L.MillShift) : L.Table := by
  have inst := laws_of_shift h
  exact {
    denoms_laws := inst
    configured := L.denoms.configured L.frame_good.toSound
    amplifies := (rig L).amplifies
    hasClear := (rig L).hasClear
    operators := (rig L).operators
  }

variable [L.Table] [L.wires.AmpPack]

theorem selection_result : L.SelectionResult where
  scores := inferInstance
  contact := inferInstance
  denoms := inferInstance
  selection := L.denoms.selection

theorem playing_of_gates (h : L.GateResults) : L.Playing where
  toTable := inferInstance
  selection := L.selection_result.selection
  workshop := L.workshop_of_gates h


theorem far_of_wire [L.CompactLaws]
    (h : ∀ d : L.FarChoices, ∀ g, L.denoms.Horizon (d.ultra g)) : L.FarRules where
  binary_horizon := h
  game_horizon d g := (rig L).horizon (h d g)

theorem graphs_of_gates [Pattern.CylRules L.K]
    [L.arena.Rich] [L.wires.Compactifies] (h : L.GateResults) :
    L.game.GraphRules := by
  have := L.workshop_of_gates h
  exact (rig L).graphRules

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
