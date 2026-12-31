module

public import OAI.NumberTheory.Langlands.Sb.Project

/-!
# Splitting by a complement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Sb

open scoped Ac


variable {C : Ac} [Abel C] {X : C} {A B : Sb X}

theorem split_incl_of_compl (h : IsCompl A B) :
    ∃ f, A.incl ≫ₐ f = aid _ := by
  refine ⟨A.lift (A.project B h) (by simp), ?_⟩
  apply A.incl_monic.cancel.mp
  rw [Mor.seq_assoc, lift_incl]
  exact Mor.ext fun _ => by simp

theorem split_proj_of_compl (h : IsCompl A B) :
    ∃ f, f ≫ₐ A.proj = aid _ := by
  refine ⟨A.desc (B.project A h.symm) (by simp), ?_⟩
  apply A.proj_epic.cancel.mp
  rw [← Mor.seq_assoc, proj_desc]
  refine Mor.ext fun x => ?_
  rw [Mor.seq_apply, Mor.seq_aid, eq_comm, ← sub_eq_zero, ← Mor.map_sub, proj_eq_zero]
  exact sub_project_mem ..

end OAI.NumberTheory.Langlands.Sb
