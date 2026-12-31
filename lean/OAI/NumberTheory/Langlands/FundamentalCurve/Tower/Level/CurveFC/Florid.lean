module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.UnaryFC
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Florid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ProfileTurn
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Lights
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.AlignEnter
import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.LeafUse

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Pairing Forms

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
  {L : T.Level} [L.CompactLaws] [Points B.k] [Points.HeightAPI B.k]
  {H : Harmonic L.ground.K} {m : Metering (L.kit H)} {o : L.ground.Retained}

public theorem CurveFC.florid (s : L.CurveFC m o) (r : L.game.CurveRules L.score) :
    m.Florid L.divDeg := by
  have e := s.plays.curve.enabled
  have d := s.plays.curve.orders
  refine
    { law := fun P => (d.powerOK _ _ P).law
      turn := L.divDeg_turn
      pull := Metering.pullLights e d
      single := fun t p => ?_
      unit := ⟨_,L.divDeg_unit none,(L.turn_unit · none)⟩ }
  rw [Metering.singleLights e d]
  constructor
  · intro h
    have b := s.plays.curveBook
    have := b.ample.good
    exact s.trace.necessary (b.ample.toReady.globalLift (b.verse.mem h))
  · exact fun ht => (s.stack.music t _ ht).enter r _

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
