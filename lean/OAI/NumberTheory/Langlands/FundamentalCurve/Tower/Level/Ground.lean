module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Contact
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowScores

/-!
# Arena of a level
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [SecondCountableTopology T.K]

@[instance_reducible] def ground (L : T.Level) : Ground where
  K := L.K
  Pt := L.CompactPt
  contact := L.contact

@[implicit_reducible] def arena (L : T.Level) : Arena L.ground where
  Pt := L.Pt
  inc x := (show L.CompactPt from x).pt

theorem wandering_iff {L : T.Level} (x : L.Pt) :
    L.arena.Wandering x ↔ ¬ IsCompact (MulAction.orbit L.Z x) :=
  not_congr ⟨by rintro ⟨y,rfl⟩; exact (show L.CompactPt from y).compact, fun h => ⟨⟨x,h⟩, rfl⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
