module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Instrument
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Pivots

/-!
# Parameters and pivots
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
@[expose] public section

open ArithmeticIntersections ED Pairing HeckeLFunctions Arith Spool
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Division] [Algebra K0 B.k]
variable {L : T.Level} {X : L.Spool}
variable {d : Type} [Fintype d]
variable {n : ℕ}

variable {a : Instrument n d X} {A : Annex L} {α : Accent A n d} {z : a.C}

lemma Plays.good {I} (h : Plays A a I α) : a.Good := by cases h <;> assumption

lemma Tuned.good (h : Tuned A a α z) : a.Good := by cases h <;> assumption

lemma Tuned.plays (h : Tuned A a α z) : ∃ I, Plays A a I α := by
  induction h with
  | fresh p g h => exact ⟨_,p.pads g h⟩
  | pads _ g h ih => obtain ⟨_,p⟩ := ih; exact ⟨_,p.pads g h⟩

lemma Tuned.pivots (h : Tuned A a α z) (D : Dial) :
    (∃ r, D.rel a.frame z r) ∧ (∃ r, D.rel a.frame (z+1) r) := by
  induction h with
  | @fresh _ _ b _ _ _ f u _ _ _ pad _ _ _ hz =>
    rw [pad.frame]
    exact ⟨by simpa using Dial.fromFresh f b.frame D 0 hz,
           by simpa using Dial.fromFresh f b.frame D 1 hz⟩
  | @pads _ _ _ _ _ f _ _ _ pad ih =>
    obtain ⟨⟨_,hr⟩,⟨_,hr'⟩⟩ := ih
    rw [pad.frame]
    exact ⟨⟨_,hr.map f⟩,⟨_,by simpa using hr'.map f⟩⟩

lemma Instrument.Good.based (h : a.Good) (p) : (a.atPose p).gauge.Based := by
  obtain ⟨_,b⟩ := h.bounded
  exact (b p).trans_lt ENNReal.ofReal_lt_top

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
