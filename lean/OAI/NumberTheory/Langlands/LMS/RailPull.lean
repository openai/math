module

public import OAI.NumberTheory.Langlands.LMS.Rail

/-! # Pulling back rails -/

public section
namespace OAI.NumberTheory.Langlands.LMS
open Lab

variable {K L : LabelKit} {C : Ac} [Tensor C] [Rows C] {S : LMS C}
    {F : SGFun K.groupoid (Row.core C)}
    {c : ∀ A, ℝ → S (F.row A)} (R : KitFun L K)

private lemma mulp (A B) :
    (R.sg.seq F).mulIso A B = (F.mulIso (R A) (R B)).trans (F.iso (R.mul A B)) :=
  rfl

lemma Rail.pull (h : S.Rail F c) :
    S.Rail (R.sg.seq F) (fun A => c (R A)) where
  zero _ := h.zero _
  line _ := h.line _
  centered _ _ := h.centered ..
  push e _ := h.push (R.gate e) _
  mul _ _ _ := by
    rw [mulp, S.act_trans, h.mul]
    exact h.push (R.mul ..) _
  control {A B} e he s t ht := by
    let d := (R.mul A B).trans ((R.gate e).trans (R.mul A B).symm)
    have hd : ∀ a b, (d (a,b)).1 = a := by
      intro a b
      apply R.read_ext
      intro i
      simp [d, he]
    have he' : (R.mul A B).trans (R.gate e) = d.trans (R.mul A B) :=
      Gate.ext fun x => by simp [d]
    have e' : ((R.sg.seq F).iso e) = F.iso (R.gate e) := rfl
    have hd' : (F.iso (R.mul A B)).trans (F.iso (R.gate e)) =
        (F.iso d).trans (F.iso (R.mul A B)) :=
      (F.iso_seq ..).symm.trans ((congrArg F.iso he').trans (F.iso_seq ..))
    dsimp only
    rw [mulp, S.act_trans, e', ← S.act_trans, hd', S.act_trans, h.control d hd s t ht]

end OAI.NumberTheory.Langlands.LMS

