module

public import OAI.NumberTheory.Langlands.Param.TimeUnitary
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# Semisimplicity under tensor and pullback
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open HasTime

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [HasTime G]
  (P Q : Param G)

@[elab_as_elim]
theorem twist_induction {motive : Param G → Prop} (P : Param G)
    (unitary : ∀ A : Param G, A.Unitary → motive A)
    (twist : ∀ (A : Param G) (x : ℝ), motive A → motive (A.twist x))
    (add : ∀ A B : Param G, motive A → motive B → motive (A + B)) : motive P := by
  refine simple_induction P (unitary 0 unitary_zero) ?_ add
  intro A ha
  obtain ⟨B, x, _, hu, rfl⟩ := ha.exists_unitary
  exact twist B x (unitary B hu)

theorem rep_twist (s : ℂ) :
    (P.twist s).rep.Iso (P.rep.twist (expChar G s).toMonoidHom) :=
  rep_iso _ (P.semisimple_rep.twist _) (by funext; simp)

theorem rep_comp (f : H →ₜ* G) :
    (P.comp f).rep.Iso (P.rep.comp f.toMonoidHom) := by
  refine rep_iso _ ?_ (funext fun g => (congr_fun P.char_rep (f g)).symm)
  induction P using twist_induction with
  | unitary A hu =>
    exact (hu.rep_comp f).semisimple.mp (semisimple_rep _)
  | twist A x ih =>
    rw [((A.rep_twist x).comp _).semisimple, FRep.comp_twist]
    exact ih.twist _
  | add A B hA hB =>
    rw [((A.rep_add B).comp _).semisimple, FRep.comp_prod]
    exact hA.prod hB

private theorem semisimple_aux (h : ∀ A : Param G, A.Unitary → (A.rep.tensor Q.rep).Semisimple) :
    (P.rep.tensor Q.rep).Semisimple := by
  induction P using twist_induction with
  | unitary => exact h _ ‹_›
  | twist A x ih =>
    rw [((A.rep_twist x).tensor (.refl _)).semisimple,
      ← ((A.rep.line_tensor _).tensor (.refl _)).semisimple,
      (FRep.tensor_assoc ..).semisimple, (FRep.line_tensor ..).semisimple]
    exact ih.twist _
  | add A B hA hB =>
    rw [((A.rep_add B).tensor (.refl _)).semisimple, (FRep.prod_tensor ..).semisimple]
    exact hA.prod hB

theorem rep_mul : (P * Q).rep.Iso (P.rep.tensor Q.rep) := by
  apply rep_mul_of_semisimple
  apply semisimple_aux
  intro A hA
  rw [(FRep.tensor_comm ..).semisimple]
  apply semisimple_aux
  intro B hB
  exact (hB.rep_mul hA).semisimple.mp (semisimple_rep _)

end OAI.NumberTheory.Langlands.Param

namespace OAI.NumberTheory.Langlands.FRep

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [HasTime G] {X Y : FRep ℂ G}

theorem Semisimple.comp_time (hs : X.Semisimple) (hx : X.IsContinuous)
    (f : H →ₜ* G) : (X.comp f.toMonoidHom).Semisimple :=
  (((X.toParam hx).rep_comp f).trans
    ((hs.rep_toParam hx).comp _)).semisimple.mp (Param.semisimple_rep _)

theorem Semisimple.tensor_time (hs : X.Semisimple) (ht : Y.Semisimple)
    (hx : X.IsContinuous) (hy : Y.IsContinuous) : (X.tensor Y).Semisimple :=
  (((X.toParam hx).rep_mul (Y.toParam hy)).trans
    ((hs.rep_toParam hx).tensor (ht.rep_toParam hy))).semisimple.mp (Param.semisimple_rep _)

end OAI.NumberTheory.Langlands.FRep
