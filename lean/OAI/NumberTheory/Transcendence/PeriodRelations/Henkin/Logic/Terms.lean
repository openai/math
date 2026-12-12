module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic.Contexts

/-!
# Evaluation and substitution
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic

open Effective

universe u

variable {S : Sig.{u}} {V W U X Y : S.I → Type u} {M N : Str S}
variable {Γ Δ : S.Ctx} {i : S.I}

namespace Term

theorem app_eq_op (r : S.Op Γ i)
    (xs : (j : Fin Γ.length) → Term S V (Γ.get j)) :
    app r xs = op r (Tup.tab xs) :=
  congrArg (app r) (funext (Tup.get_tab xs)).symm

/-- Induction over applications with tuple arguments. -/
@[elab_as_elim]
theorem inductionOp {motive : (i : S.I) → Term S V i → Prop}
    (var : ∀ {i} (v : V i), motive i (.var v))
    (op : ∀ {Γ i} (r : S.Op Γ i) (xs : Tup (Term S V) Γ),
      (∀ j, motive _ (xs.get j)) → motive i (Term.op r xs))
    {i} (t : Term S V i) : motive i t := by
  induction t with
  | var v => exact var v
  | app r xs ih =>
    rw [app_eq_op]
    apply op
    simpa only [Tup.get_tab] using ih

section fold
variable (f : (Γ : S.Ctx) → (i : S.I) → S.Op Γ i → Tup X Γ → X i)
variable (v : ∀ i, V i → X i)

@[simp] theorem fold_var (x : V i) : (var x).fold f v = v i x := rfl

theorem fold_app (r : S.Op Γ i)
    (xs : (j : Fin Γ.length) → Term S V (Γ.get j)) :
    (app r xs).fold f v = f _ _ r (Tup.tab fun j => (xs j).fold f v) := rfl

@[simp] theorem fold_op (r : S.Op Γ i) (xs : Tup (Term S V) Γ) :
    (op r xs).fold f v = f _ _ r (xs.map fun _ => fold f v) := by
  rw [op, fold_app]
  congr 1
  apply Tup.ext; simp only [Tup.get_tab, Tup.get_map, implies_true]

end fold

@[simp] theorem eval_var (v : ∀ i, V i → M.X i) (x : V i) :
    (var x).eval M v = v i x := rfl

theorem eval_app (v : ∀ i, V i → M.X i) (r : S.Op Γ i)
    (xs : (j : Fin Γ.length) → Term S V (Γ.get j)) :
    (app r xs).eval M v = M.op r (Tup.tab fun j => (xs j).eval M v) := rfl

@[simp] theorem eval_op (v : ∀ i, V i → M.X i) (r : S.Op Γ i) (xs : Tup (Term S V) Γ) :
    (op r xs).eval M v = M.op r (xs.map fun _ => eval M v) :=
  fold_op (fun _ _ => M.op) v r xs

@[simp] theorem sub_var (s : ∀ i, V i → Term S W i) (x : V i) :
    (var x).sub s = s i x := rfl

theorem sub_app (s : ∀ i, V i → Term S W i) (r : S.Op Γ i)
    (xs : (j : Fin Γ.length) → Term S V (Γ.get j)) :
    (app r xs).sub s = op r (Tup.tab fun j => (xs j).sub s) := rfl

@[simp] theorem sub_op (s : ∀ i, V i → Term S W i) (r : S.Op Γ i)
    (xs : Tup (Term S V) Γ) :
    (op r xs).sub s = op r (xs.map fun _ => sub s) :=
  fold_op (fun _ _ => op) s r xs

@[simp] theorem sub_id (t : Term S V i) : t.sub (fun _ => var) = t := by
  induction t using inductionOp with
  | var => rfl
  | op r xs ih =>
    rw [sub_op]
    congr 1
    apply Tup.ext
    simpa only [Tup.get_map] using ih

theorem fold_sub (f : (Γ : S.Ctx) → (i : S.I) → S.Op Γ i → Tup X Γ → X i)
    (v : ∀ i, W i → X i) (s : ∀ i, V i → Term S W i) (t : Term S V i) :
    (t.sub s).fold f v = t.fold f (fun i x => (s i x).fold f v) := by
  induction t using inductionOp with
  | var => rfl
  | op r xs ih =>
    rw [sub_op, fold_op, fold_op]
    congr 1
    apply Tup.ext
    simpa only [Tup.get_map] using ih

@[simp] theorem sub_sub (t : Term S V i) (s : ∀ i, V i → Term S W i)
    (s' : ∀ i, W i → Term S U i) :
    (t.sub s).sub s' = t.sub (fun i x => (s i x).sub s') :=
  fold_sub (fun _ _ => op) s' s t

@[simp] theorem eval_sub (v : ∀ i, W i → M.X i) (s : ∀ i, V i → Term S W i)
    (t : Term S V i) :
    (t.sub s).eval M v = t.eval M (fun i x => (s i x).eval M v) :=
  fold_sub (fun _ _ => M.op) v s t

end Term

namespace Atom

@[simp] theorem holds_eq (v : ∀ i, V i → M.X i) (x y : Term S V i) :
    (eq x y).Holds M v ↔ x.eval M v = y.eval M v := Iff.rfl

@[simp] theorem sub_eq (s : ∀ i, V i → Term S W i) (x y : Term S V i) :
    (eq x y).sub s = eq (x.sub s) (y.sub s) := rfl

@[simp] theorem sub_id (a : Atom S V) : a.sub (fun _ => Term.var) = a := by
  cases a; simp only [sub_eq, Term.sub_id]

@[simp] theorem sub_sub (a : Atom S V) (s : ∀ i, V i → Term S W i)
    (s' : ∀ i, W i → Term S U i) :
    (a.sub s).sub s' = a.sub (fun i x => (s i x).sub s') := by
  cases a; simp only [sub_eq, Term.sub_sub]

@[simp] theorem holds_sub (v : ∀ i, W i → M.X i) (s : ∀ i, V i → Term S W i)
    (a : Atom S V) :
    (a.sub s).Holds M v ↔ a.Holds M (fun i x => (s i x).eval M v) := by
  cases a; simp only [sub_eq, holds_eq, Term.eval_sub]

theorem holds_sub_atVar (v : ∀ i, W i → M.X i) (xs : Tup (Term S W) Γ)
    (a : Atom S (Var Γ)) :
    (a.sub xs.atVar).Holds M v ↔ a.Holds M (xs.map fun _ => Term.eval M v).atVar := by
  rw [holds_sub, Tup.atVar_map]

end Atom

namespace Str

@[simp] theorem sat_nil (xs : Tup M.X Γ) : M.sat [] xs := by simp [sat]

@[simp] theorem sat_cons (a : Atom S (Var Γ)) (g : Guard S Γ) (xs : Tup M.X Γ) :
    M.sat (a :: g) xs ↔ a.Holds M xs.atVar ∧ M.sat g xs := by simp [sat]

@[simp] theorem sat_append (g g' : Guard S Γ) (xs : Tup M.X Γ) :
    M.sat (g ++ g') xs ↔ M.sat g xs ∧ M.sat g' xs := by
  simp [sat, or_imp, forall_and]

theorem sat_map_sub (g : Guard S Γ) (ts : Tup (Term S (Var Δ)) Γ) (xs : Tup M.X Δ) :
    M.sat (g.map (Atom.sub ts.atVar)) xs ↔
      M.sat g (ts.map fun _ => Term.eval M xs.atVar) := by
  simp [sat]

end Str

namespace Hom

variable (h : Hom M N)

theorem eval (v : ∀ i, V i → M.X i) (t : Term S V i) :
    h.f i (t.eval M v) = t.eval N (fun i x => h.f i (v i x)) := by
  induction t using Term.inductionOp with
  | var => rfl
  | op r xs ih =>
    rw [Term.eval_op, Term.eval_op, h.op]
    congr 1
    apply Tup.ext
    simpa only [Tup.get_map] using ih

theorem holds {a : Atom S V} {v : ∀ i, V i → M.X i} (ha : a.Holds M v) :
    a.Holds N (fun i x => h.f i (v i x)) := by
  cases a
  rw [Atom.holds_eq] at ha ⊢
  rw [← h.eval, ← h.eval, ha]

theorem sat {g : Guard S Γ} {xs : Tup M.X Γ} (hg : M.sat g xs) :
    N.sat g (xs.map h.f) := by
  intro a ha
  rw [Tup.atVar_map]
  exact h.holds (hg a ha)

end Hom
