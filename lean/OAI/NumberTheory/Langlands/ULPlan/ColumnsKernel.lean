module

public import OAI.NumberTheory.Langlands.ULPlan.ColumnsBasic
public import OAI.NumberTheory.Langlands.ColumnKernel
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Kernel/range presentation of family columns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open scoped Ac

open Filter

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C) [Serre.Available.{max u v}]

variable {J : Type*} [Finite J] {X : P.cat}

theorem columns_ker_desc (X Y : P.cat) (f : ∀ i, J → Mor (X.rep i) (Y.rep i)) :
    P.columns X (fun i => (bipro.desc (f i)).ker) =
      (bipro.desc fun j => P.map X Y (fun i => f i j)).ker :=
  (Console.sends_desc (fun _ => P.unitConsole X) (P.unitConsole Y)
    (f := f) (fun j => P.unitConsole_sends X Y (fun i => f i j))).ker

theorem columns_range_lift (X Y : P.cat) (f : ∀ i, J → Mor (X.rep i) (Y.rep i)) :
    P.columns Y (fun i => (bipro.lift (f i)).range) =
      (bipro.lift fun j => P.map X Y (fun i => f i j)).range :=
  (Console.sends_lift (fun _ => P.unitConsole Y) (P.unitConsole X)
    (f := f) (fun j => P.unitConsole_sends X Y (fun i => f i j))).range

/-- Present a family of columns as kernels, with bounded target. -/
theorem columns_exists_ker_desc (p : ∀ i, Sb (copies J (X.rep i))) :
    ∃ (Y : P.cat) (f : ∀ i, J → Mor (X.rep i) (Y.rep i)),
      p = fun i => (bipro.desc (f i)).ker := by
  let c := P.rowConsole J X
  let S := c.rawTake p
  let f i := (c.side i).inv ≫ₐ (P.eval i).map S.proj ≫ₐ aid _
  refine ⟨P.q S.quot, fun i j => bipro.incl (fun _ => X.rep i) j ≫ₐ f i, funext fun i => ?_⟩
  have h := (P.eval i).carries (c.side i) (.refl _) S.proj
  replace h := h.subVia_ker (P.eval_exact i)
  rw [S.ker_proj, c.eval_rawTake] at h
  rw [← bipro.desc_seq, bipro.desc_incl_id, Mor.aid_seq]
  exact h

/-- Present a family of columns as ranges, with bounded source. -/
theorem columns_exists_range_lift (p : ∀ i, Sb (copies J (X.rep i))) :
    ∃ (Y : P.cat) (f : ∀ i, J → Mor (Y.rep i) (X.rep i)),
      p = fun i => (bipro.lift (f i)).range := by
  let c := P.rowConsole J X
  let S := c.rawTake p
  let f i := aid _ ≫ₐ (P.eval i).map S.incl ≫ₐ (c.side i).hom
  refine ⟨P.q S.obj, fun i j => f i ≫ₐ bipro.proj (fun _ => X.rep i) j, funext fun i => ?_⟩
  have h := (P.eval i).carries (.refl _) (c.side i) S.incl
  replace h := h.subVia_range (P.eval_exact i)
  rw [S.range_incl, c.eval_rawTake] at h
  rw [← bipro.seq_lift, bipro.lift_proj_id, Mor.seq_aid]
  exact h

end OAI.NumberTheory.Langlands.ULPlan
