module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.CanPresent.Sets
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
import OAI.NumberTheory.Langlands.FundamentalCurve.AxisBridge
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Circle
import OAI.NumberTheory.Langlands.FundamentalCurve.Spot
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLevelScores.ShadowClosureAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWireTransition.Transition
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Table
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormScalesClosure

/-!
# The span construction on the FC setup
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections

open Standard

variable {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B)
  [SecondCountableTopology T.K] [T.Valid]

theorem scene (b : Option T.Level) : Nonempty (T.CanPresent b) := by
  have := HaveLevelScores.proved
  have := HaveWireTransition.proved
  have := HaveCompact.proved
  have := spot_proved B.R
  have : Arith.HaveTiltTrick := Arith.HaveTiltTrick.proved
  have : B.R.FormScales := Arith.formScales
  let := T.apertureRules (reflect B) b
  have := T.sized
  have := T.fabric
  have := T.high.gameTable
  exact ⟨{mode := rfl}⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
