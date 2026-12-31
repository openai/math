module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Melody
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Plays
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Enforces
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.TraceLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.BookDetective
import OAI.NumberTheory.Langlands.HeckeLFunctions.DetectTrace
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.AlignEnter
import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.Transports.TransportTrace

/-! Global trace law from unary alignment. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Forms Pairing

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
  {L : T.Level} [L.CompactLaws]
  [Points B.k] {H : Harmonic L.ground.K} {m : Metering (L.kit H)}
  {o : L.ground.Retained}

attribute [local instance low] InnerProductSpace.complexToReal

public theorem Music.stackTrace [Nontrivial H] (a : L.Music m)
    (b : StackPlays m o) (e : m.StackEnforces) :
    (m.xLeaf o).TraceLaw L.divDeg :=
  have r := b.stackBook.ample
  r.toReady.traceLaw r.redChart (b.stackBook.detective e) fun t p h =>
    b.stackBook.verse.mem (a t p h)

public theorem Music.curveTrace [HaveOmega B.k] (a : L.Music m)
    (b : CurvePlays m o) (r : L.game.CurveRules L.score)
    (w : (m.xLeaf o).TraceLaw L.divDeg) :
    (m.cLeaf o).TraceLaw L.divDeg :=
  have := b.curveBook.ample.good
  have := b.stackBook.ample.good
  b.leaves.direct.traceLaw b.curveBook.ample.toReady b.stackBook.ample.toReady w fun t p h =>
    b.curveBook.verse.mem ((a t p h).enter r false)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
