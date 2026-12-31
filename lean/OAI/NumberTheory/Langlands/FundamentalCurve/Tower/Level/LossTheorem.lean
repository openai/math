module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.LossDefs
public import OAI.NumberTheory.Langlands.FundamentalCurve.GameLevelGeometryAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Light
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Coals
import OAI.NumberTheory.Langlands.FundamentalCurve.Pencil
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLevelScores.ShadowClosureAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveUnaryGates.Gates
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSupply.Pack
import OAI.CategoryTheory.Langlands.DiffuseClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Game
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveGeometry.Geometry
import OAI.NumberTheory.Langlands.FundamentalCurve.CylClosure

/-! # Loss example at full level -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

/-- `fc:binary:loss` -/
public theorem loss_example {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B}
    [T.Valid] [SecondCountableTopology T.K] : (full (T := T)).denoms.Loss := by
  have := HaveLevelScores.proved
  have := HaveGame.proved
  have := HaveGeometry.proved
  have := HaveSupply.proved
  have := HaveUnaryGates.proved
  have := haveCylRules
  exact full.selection.loss full.loss_pencil
    (@Wires.Denoms.coals _ _ _ _ _ _ _ _ _ _ _
      (CoreScores.play (L := full (T := T))) (HaveUnaryGates.gates full) _ full.frame_good)

