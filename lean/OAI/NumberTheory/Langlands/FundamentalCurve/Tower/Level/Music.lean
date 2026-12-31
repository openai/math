module

public import OAI.ArithmeticGeometry.Langlands.FundamentalCurve.Metering
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Plays
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Melody
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.SongsMusic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.PairingClosureSongs
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StableSpine
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ToSt
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCurve.CurveClosureBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.AlignClosureUnary

/-! Closure of unary alignment (the section on placement supplies Plays). -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ED Forms Pairing

variable {B : Base} [B.R.NeutralTensor] [B.Valid]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    [Division] [Division.Laws] [PencilExtension.{0}]
    [HaveMotionSpectrum] [HaveHeightSpectrum]
    [Framed.FlatProductLaw] [Framed.ProductLaw]
    [Algebra K0 B.k] [B.ScalarCompat] [Points B.k] [Points.FramesAPI B.k]
    [Points.HeightAPI B.k] [Points.AccessAPI B.k]
    (L : T.Level) [L.CoreScores] [L.CompactLaws]

public theorem music_plays {o} (p : StackPlays L.metering o) : L.Music L.metering := by
  let := HaveCurve.proved
  let := L.outlook_spine
  let := L.stable_spine
  let := L.hasToSt_spine
  let := p.stack.orders.xOK.law
  have sr := @singleRules B inferInstance T inferInstance L inferInstance inferInstance
  let e : L.harmonic ≃ₗᵢ[ℂ] L.height := .refl ℂ L.height
  refine (L.songs_spine ⟨2,Nat.prime_two⟩).music p.stack.enabled.valid (e := e) ?_
  exact unary_proved Base.ScalarCompat.compat p.localizes sr.single p.stack.enabled.valid
    L.metering_perp L.metering_proj

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
