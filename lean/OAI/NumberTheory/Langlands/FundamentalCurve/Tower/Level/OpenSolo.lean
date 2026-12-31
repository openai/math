module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.UnaryFC

/-! Unary pairing endpoints, also for varying the Gaussian scalar. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Forms Pairing Product

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
  (L : T.Level) [L.CompactLaws] [Points B.k] (H : Harmonic L.ground.K)
  (o : L.ground.Retained)

def XSolo : Prop :=
  ∃ l : (L.game.xSetup L.score o).Leaf H, Solo L.ground L.xDeck l L.divDeg

def CSolo : Prop :=
  ∃ l : (L.game.cSetup true L.score o).Leaf H, Solo L.ground L.cDeck l L.divDeg

variable {L H o} {m : Metering (L.kit H)}

theorem StackFC.xSolo (s : L.StackFC m o) : L.XSolo H o := ⟨_,s.solo⟩

theorem CurveFC.cSolo (s : L.CurveFC m o) : L.CSolo H o := ⟨_,s.solo⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
