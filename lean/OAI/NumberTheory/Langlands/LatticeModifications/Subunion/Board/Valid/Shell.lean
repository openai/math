module

public import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Board
import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Residue
import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Post.PostProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Curb

/-!
# Symbolic additivity of the outer formula
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Subunion
open Collapse

namespace Board
variable {α : Type} {a : Regalia α}
  {P : Desk} {J : Type} {b : Board a P J}

namespace Valid
variable (v : b.Valid) {s t : Set J}
include v

lemma shell_far (d : Disjoint s t) :
    P.ZeroOn [b.f s] (b.post t).shell := by
  rw [Post.shell_eq]
  exact Desk.ZeroOn.factor (.apart (v.split d.symm).apart _)

lemma fee_far (d : Disjoint s t) :
    P.ZeroOn [b.f s] (b.post t).fee := by
  nth_rw 1 [← mul_one (b.post t).fee]
  exact Desk.ZeroOn.factor (.apart (v.split d.symm).apart _)

lemma fee_near (d : Disjoint s t) :
    P.ZeroOn [b.f s] ((b.post (s ∪ t)).fee - (b.post s).fee) := by
  refine (restrict_top (v.split d).fee (by simp)).trans ?_
  rw [add_sub_cancel_left]
  exact v.fee_far d

/-- Compare defects after multiplication by a single fee. -/
lemma fee_defect (d : Disjoint s t) :
    P.ZeroOn [P.top] ((b.post s).fee *
      a.curb (b.post (s ∪ t)).x (b.post (s ∪ t)).fee - (b.post s).shell) := by
  rw [Post.shell_eq,← mul_sub]
  apply Desk.ZeroOn.factor
  change P.ZeroOn [b.f s, P.top] _
  rw [← residue_eq,a.map_curb,a.map_curb]
  rw [residue_eq.mpr ((v.fee_near d).larger
    (show [b.f s] ⊆ [b.f s,P.top] by simp))]
  rfl

lemma shell_add (d : Disjoint s t) :
    P.ZeroOn [P.top] ((b.post (s ∪ t)).shell - ((b.post s).shell + (b.post t).shell)) := by
  have r := residue_eq.mpr (v.fee_defect d.symm)
  rw [Set.union_comm] at r
  rw [Post.shell_eq,← residue_eq,map_mul,residue_eq.mpr (v.split d).fee,
    map_add,map_add,add_mul,← map_mul,← map_mul,residue_eq.mpr (v.fee_defect d),r]

lemma shell_near (d : Disjoint s t) :
    P.ZeroOn [b.f s] ((b.post (s ∪ t)).shell - (b.post s).shell) := by
  refine (restrict_top (v.shell_add d) (by simp)).trans ?_
  rw [add_sub_cancel_left]
  exact v.shell_far d

end Valid
end Board
end OAI.NumberTheory.Langlands.LatticeModifications.Subunion
