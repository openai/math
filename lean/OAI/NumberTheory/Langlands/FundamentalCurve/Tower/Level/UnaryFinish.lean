module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.UnaryFC
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Enforces
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Music.MusicTrace
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ProfileTurn
import OAI.NumberTheory.Langlands.FundamentalCurve.Product.HasVoice.ProductVoice

/-! Final step of pairing, from placement, unary enforcement, alignment. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Forms Pairing Product

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
  (L : T.Level) [L.CompactLaws]

theorem has_unit : ∃ p, L.divDeg p = 1 ∧ ∀ z, translate L.ground z p = p := by
  refine ⟨_,L.divDeg_unit none,fun z => ?_⟩
  change (TimeGroup.scale z)⁻¹ • L.ground.turn z (L.cycleUnit none) = _
  rw [L.turn_unit,inv_smul_smul₀ (TimeGroup.scale_ne_zero _)]

variable [Points B.k] {L} {H : Harmonic L.ground.K}
  {m : Metering (L.kit H)} {o : L.ground.Retained}

public theorem stackFinish
    (v : HasVoice L.ground H) (b : StackPlays m o)
    (e : m.StackEnforces) (a : L.Music m) :
    L.StackFC m o :=
  have := v.nontrivial
  have t := a.stackTrace b e
  ⟨b,a,t,⟨b.stackBook.concerto t,L.has_unit,v⟩⟩

public theorem curveFinish [HaveOmega B.k]
    (s : L.StackFC m o) (r : L.game.CurveRules L.score)
    (b : CurvePlays m o) :
    L.CurveFC m o :=
  have t := s.music.curveTrace b r s.trace
  ⟨s,b,t,⟨b.curveBook.concerto t,L.has_unit,s.solo.voice⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
