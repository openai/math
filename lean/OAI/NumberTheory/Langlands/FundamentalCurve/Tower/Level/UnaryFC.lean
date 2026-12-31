module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.ProductSolo
public import OAI.NumberTheory.Langlands.ConcertoGame
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Melody
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Plays

/-! FC unary conclusions for identification and products.

This is the main output of pairing
and descent (including `Solo` on both sites); also alignment on X for
use in P3.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open Forms Pairing Product Context

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
  (L : T.Level)

abbrev xDeck := L.game.diagram.deck (shiftHom (free _ 1))
abbrev cDeck := (L.game.curve true).deck true (shiftHom (free _ 1))

variable [L.CompactLaws] [Points B.k] {H : Harmonic L.ground.K}
  (m : Metering (L.kit H)) (o : L.ground.Retained)

abbrev xBase := (m.xLeaf o).unlegged L.ground
abbrev cBase := (m.cLeaf o).unlegged L.ground

structure StackFC : Prop where
  plays : StackPlays m o
  music : L.Music m
  trace : (m.xLeaf o).TraceLaw L.divDeg
  solo : Solo L.ground L.xDeck (L.xBase m o) L.divDeg

structure CurveFC : Prop where
  stack : L.StackFC m o
  plays : CurvePlays m o
  trace : (m.cLeaf o).TraceLaw L.divDeg
  solo : Solo L.ground L.cDeck (L.cBase m o) L.divDeg

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
