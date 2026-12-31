module

public import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Board
import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Board.Valid.Shell
import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Residue

/-!
# Blend for disjoint unions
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

lemma miss {p : P.Script} (h : (b.post t).Holds p) (d : Disjoint s t) :
    P.Formula p [b.f s] 0 :=
  shift (narrow h.outer (v.split d.symm).meet) (by rw [sub_zero]; exact v.shell_far d)

lemma blend {p q r : P.Script} (d : Disjoint s t)
    (hp : (b.post (s ∪ t)).Holds p) (hq : (b.post s).Holds q) (hr : (b.post t).Holds r) :
    P.Blend p q 1 r := by
  refine blend_on [b.g (s ∪ t),b.f s,b.f t] ?_ ?_
  · simp only [List.sum_cons,List.sum_nil,add_zero]
    exact Dom.trans (v.covers (s ∪ t)) (.add (.refl _) (v.split d).join)
  intro e i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at i
  have down := (v.split d.symm).down
  have right := (v.split d.symm).left
  rw [Set.union_comm] at down right
  rcases i with rfl|rfl|rfl
  · exact ⟨_,_,_,hp.outer,narrow hq.outer (v.split d).down,narrow hr.outer down,
      restrict_top (v.shell_add d) (by simp)⟩
  · refine ⟨(b.post s).nrm,_,_,narrow hp.win (v.split d).left,hq.win,v.miss hr d,?_⟩
    rw [add_zero,sub_self]
    exact .zero _
  · refine ⟨(b.post t).nrm,_,_,narrow hp.win right,v.miss hq d.symm,hr.win,?_⟩
    rw [zero_add,sub_self]
    exact .zero _

end Valid
end Board
end OAI.NumberTheory.Langlands.LatticeModifications.Subunion
