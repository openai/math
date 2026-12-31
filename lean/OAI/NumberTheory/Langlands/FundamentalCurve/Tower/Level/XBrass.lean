module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.GridRack
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Chime
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.SoloTransfer
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Launch
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Brass
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.UnaryDock

/-!
# Sounding the unary vent
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Pairing HeckeLFunctions Align ArithmeticIntersections Arith TopologicalSpace
open scoped Ac CompactlySupported

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
variable [L.CoreScores] [L.Running]
variable [L.ground.LambdaRules] [L.arena.Top] [L.denoms.Laws]
variable {H : Harmonic L.ground.K}
variable (c : L.game.Chime L.score)
include c

lemma brass_x (s : Compacts L.CompactPt) :
    Brass (xRack H) (L.xDock H s) (Vent.still _ _) s (AddMonoidHom.id _) where
  cash _ h := cash_xRack.mpr h
  stamp u f _ a ha _ _ _ _ h k l hp d :=
    c.stamp h k l hp a (Units.map f.toMonoidHom u) (congrFun ha ()) d

variable [Spot B.R] [L.WindowDepth]

lemma rig_x (s : Compacts L.CompactPt) : SoloRig (xRack H) s where
  law := c.law
  pose := rfl
  seeded := seed_xRack
  supply p q r hp hq h := by
    obtain ⟨X,u,hu,x,e,hx⟩ := ((brass_x c s).supplies c r.market).fits ⟨hp,hq,h⟩
    refine ⟨X,u,hu,?_⟩
    rw [e]
    exact hx

open ED Forms
variable [Division] [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k]
variable [L.Mint] {m : Metering (L.groundKit H)} {i : H →ₗᵢ[ℂ] L.height}

public theorem unary_of_brass (hf : Factory m) (hi : Facing m i) : L.Unary H m i :=
  unary_of_solo hi (fun s _ => ⟨_, (rig_x c s).solo hf⟩)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
