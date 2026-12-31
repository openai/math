module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StableKit.StableKit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Plays
public import OAI.NumberTheory.Langlands.JetCriterion
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.BookAccent

/-! Placement suffices to populate the unary axes input. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Forms Pairing

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
  {L : T.Level} [L.CompactLaws] [Points B.k]
  {H : Harmonic L.ground.K} {m : Metering (L.kit H)} {o : L.ground.Retained}

public theorem StableKit.anchors (h : L.StableKit m) (b : StackPlays m o) :
    m.Anchors where
  valid := h.valid
  stable := by
    obtain ⟨i,hi⟩ := h.stable
    exact ⟨i.toLinearIsometry,hi _⟩
  imprints v := by
    obtain ⟨_,h⟩ := b.stackBook.accent 0
    obtain ⟨x,hx,-⟩ := h v
    exact ⟨x,hx⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
