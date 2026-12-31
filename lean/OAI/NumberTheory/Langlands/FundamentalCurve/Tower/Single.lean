module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Lamps
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StandardClosureIndex
import OAI.NumberTheory.Langlands.FundamentalCurve.Escape
import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Narrow
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelTorch
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Package
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSupply.Pack
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveUnaryGates.Gates
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveExtraScores.Extra
import OAI.NumberTheory.Langlands.FundamentalCurve.Spot
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure

/-!
# Recognition on one stage
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections

open Standard

variable {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B)
  [SecondCountableTopology T.K] [T.Valid]

theorem signalLights
    [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
    [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table] :
    Lamps T.canvas.span := by
  have := HaveSupply.proved
  have := HaveExtraScores.proved
  have := HaveUnaryGates.proved
  have := spot_proved B.R
  have := Arith.HaveCanSpec.proved
  have := Arith.TangentAPI.proved
  have := Arith.ResolutionAPI.proved_false
  have := T.low.lit
  apply T.lamps T.indexStage
  exact fun I => narrow _ (T.right_merges I.val) (T.right_matrix I.val)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
