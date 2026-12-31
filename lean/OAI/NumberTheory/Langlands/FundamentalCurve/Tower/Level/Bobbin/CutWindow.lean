module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Bobbin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.AsNeutral
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.SlotMeet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

/-!
# Cut of a tape evaluation
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Bobbin

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level} {X : B.R.N}
variable {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r}
variable {l : t.Label q.G} {w : ℝ} {f : Profile q.G}

omit [B.R.NeutralTensor] in
public lemma asN_eq (n : (t.T w).Neutral) : (t.T w).asN = n.inN := by
  rw [Bundle.asN, Bundle.asNData, dite_eq_left n]

variable [LengthComplete B.R.G]

public lemma teeth
    (hv : l.HasSlots) (ok : l.slots.OK w f)
    (b : Bobbin L l w (t.T w).asN)
    (A : Lip B.R.nInclT (t.T w).asN)
    (a : Mor (B.R.obj A.slot) (l.slots.slot w f).obj)
    (ha : a.IsIso) (e : A.oa ≫ₐ a = (t.T w).fromN ≫ₐ l.eval w f) :
    A.teeth = b.cut f := by
  have n := b.neutral
  revert b A
  unfold Bundle.fromN Bundle.asN
  rw [Bundle.asNData, dite_eq_left n]
  intro b A a ha e
  change A.teeth = l.kernel w f
  change A.oa ≫ₐ a = aid _ ≫ₐ _ at e
  have ek : A.oa.ker = (t.T w).sat (l.kernel w f) := by
    rw [← hv.valid.eval_ker ok b.nonneg]
    rw [Mor.aid_seq] at e
    rw [← e, Mor.ker_seq, ha.monic.ker, Mor.pull_bot]
  rw [l.slots_OK] at ok
  exact ((t.T w).fiber_ker A.slot A.oa).symm.trans
    ((congrArg _ ek).trans (ok.kernel_rat b.works.label b.works.tape b.nonneg).fiber_sat)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Bobbin
