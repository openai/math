module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic.Terms
public import OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic.EffectiveTuples

/-!
# Effective syntax
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic

open Effective

universe u

variable {S : Sig.{u}} {V : S.I → Type u} {Γ : S.Ctx} {i : S.I}

namespace Term

@[effect] theorem can_var :
    Can (ALL (S : Sig.{u}) (V : S.I → Type u) [∀ i, ERep (V i)] (i : S.I),
      INPUT v : V i, getE (var (V := V) v)) := by
  eff_intro' S V i v
  eff_change getE false ∧ₑ getE v
  eff

@[effect] theorem can_app :
    Can (ALL (S : Sig.{u}) (V : S.I → Type u) [∀ i, ERep (V i)] (i : S.I),
      INPUT (Γ : S.Ctx) (r : S.Op Γ i), INPUT xs, getE (app (V := V) r xs)) := by
  eff_intro' S V i Γ r xs
  eff_change getE true ∧ₑ getE Γ ∧ₑ getE r ∧ₑ getE xs
  eff

@[effect] theorem can_op :
    Can (ALL (S : Sig.{u}) (V : S.I → Type u) [∀ i, ERep (V i)] (i : S.I),
      INPUT (Γ : S.Ctx) (r : S.Op Γ i), INPUT xs, getE (op (V := V) r xs)) := by
  unfold op
  eff

def tag : Term S V i → Bool
  | .var _ => false
  | .app _ _ => true

def payload [∀ i, ERep (V i)] : Term S V i → ETask
  | .var x => getE x
  | .app (Γ := Γ) r xs => getE Γ ∧ₑ getE r ∧ₑ getE xs

theorem getE_eq [∀ i, ERep (V i)] (t : Term S V i) :
    getE t = (getE t.tag ∧ₑ t.payload) := by cases t <;> rfl

@[effect] theorem can_split :
    Can (ALL (S : Sig.{u}) (V : S.I → Type u) [∀ i, ERep (V i)] (i : S.I),
      INPUT t : Term S V i, ALL A : ETask,
      eCase (INPUT x, ALL _ : t = .var x, A) ⟶ₑ
      eCase (INPUT (Γ : S.Ctx) (r : S.Op Γ i), INPUT xs,
        ALL _ : t = .op r xs, A) ⟶ₑ
      splitOnE t A) := by
  eff_intro' S V i (t,ht) A +k +l eff_stop
  eff_change A
  rw [getE_eq] at ht
  eff_cases h : t.tag = false
  · eff
  · obtain ⟨x,rfl⟩ : ∃ x, t = .var x := by cases t; exact ⟨_,rfl⟩; cases h
    eff_apply k x rfl
    eff_apply ht eff_snd
  · obtain ⟨Γ,r,xs,rfl⟩ :
        ∃ Γ, ∃ r : S.Op Γ i, ∃ xs, t = .op r xs := by
      induction t using inductionOp with
      | var => exact (h rfl).elim
      | op => exact ⟨_,_,_,rfl⟩
    eff_change getE true ∧ₑ getE Γ ∧ₑ getE r ∧ₑ getE xs at ht
    eff_apply l Γ r xs rfl <;> eff

def height : {i : S.I} → Term S V i → ℕ
  | _, .var _ => 0
  | _, .app _ xs => (Finset.univ.sup fun j => height (xs j)) + 1

theorem height_op (r : S.Op Γ i) (xs : Tup (Term S V) Γ) :
    (op r xs).height = (Finset.univ.sup fun j => (xs.get j).height) + 1 := rfl

theorem lt_height_op (r : S.Op Γ i) (xs : Tup (Term S V) Γ) (j) :
    (xs.get j).height < (op r xs).height := by
  rw [height_op]
  apply Nat.lt_succ_of_le
  exact Finset.le_sup (f := fun k => (xs.get k).height) (Finset.mem_univ j)

@[effect] theorem can_fold :
    Can (ALL (S : Sig.{u}) (V : S.I → Type u) [∀ i, ERep (V i)]
      (X : S.I → Type u) [∀ i, ERep (X i)],
      INPUT f, INPUT (v : ∀ i, V i → X i) (i : S.I) (t : Term S V i), getE (t.fold f v)) := by
  eff_intro' S V X f v
  eff_rec ih on i t => t.height
  eff_destruct! t with [x] [Γ r xs]
  · rw [fold_var]
    eff
  · rw [fold_op]
    eff_have : getE (xs.map fun _ => fold f v)
    · eff_intro j
      rw [Tup.get_map]
      eff_apply ih _ _ (lt_height_op r xs j) <;> eff
    eff

@[effect] theorem can_sub :
    Can (ALL (S : Sig.{u}) (V : S.I → Type u) [∀ i, ERep (V i)]
      (W : S.I → Type u) [∀ i, ERep (W i)],
      INPUT (s : ∀ i, V i → Term S W i) (i : S.I) (t : Term S V i), getE (t.sub s)) := by
  unfold sub
  eff

@[effect] theorem can_eval :
    Can (ALL (S : Sig.{u}) (V : S.I → Type u) [∀ i, ERep (V i)]
      (M : Str S) [∀ i, ERep (M.X i)],
      getE (fun (Γ : S.Ctx) (i : S.I) (r : S.Op Γ i) => M.op r) ⟶ₑ
      INPUT (v : ∀ i, V i → M.X i) (i : S.I) (t : Term S V i), getE (t.eval M v)) := by
  unfold eval
  eff

theorem op_inj (r s : S.Op Γ i) (xs ys : Tup (Term S V) Γ) :
    op r xs = op s ys ↔ r = s ∧ ∀ j, xs.get j = ys.get j := by
  simp [op, funext_iff]

@[effect] theorem can_semiEq :
    Can (ALL (S : Sig.{u}) (V : S.I → Type u) [∀ i, ERep (V i)],
      S.data ⟶ₑ (INPUT i, semiEqE (V i)) ⟶ₑ
      INPUT i, semiEqE (Term S V i)) := by
  eff_intro' S V
  eff_rec ih on i t => t.height
  eff_intro u
  eff_destruct! t with [x] [Γ r xs] <;> eff_destruct! u with [y] [Δ s ys]
  · rw [Term.var.injEq]
    eff
  · simp [op]
    eff
  · simp [op]
    eff
  · eff_cases h : Γ = Δ
    · eff
    · subst Δ
      rw [op_inj]
      eff_have : INPUT j, semi (xs.get j = ys.get j)
      · eff_intro j
        eff_apply ih _ _ (lt_height_op r xs j) (ys.get j) <;> eff
      eff
    · have hne : op r xs ≠ op s ys := by
        intro e
        simp only [op, Term.app.injEq] at e
        exact h e.1
      rw [eq_false hne]
      eff

abbrev Short (S : Sig.{u}) (V : S.I → Type u) (n : ℕ) (i : S.I) :=
  {t : Term S V i // t.height ≤ n}

def next (n : ℕ) :
    (V i ⊕ (Σ Γ, S.Op Γ i × Tup (Short S V n) Γ)) → Short S V (n+1) i
  | .inl x => ⟨.var x, Nat.zero_le _⟩
  | .inr ⟨_,r,xs⟩ => ⟨.op r (xs.map fun _ => Subtype.val), by
      rw [height_op]
      apply Nat.succ_le_succ
      apply Finset.sup_le
      intro j _
      rw [Tup.get_map]
      exact (xs.get j).2⟩

theorem next_surjective (n : ℕ) :
    Function.Surjective (next (S := S) (V := V) (i := i) n) := by
  rintro ⟨t,h⟩
  induction t using inductionOp with
  | var x => exact ⟨.inl x,rfl⟩
  | @op Γ i r xs _ =>
    let ys : Tup (Short S V n) Γ := .tab fun j =>
      ⟨xs.get j, Nat.le_of_lt_succ ((lt_height_op r xs j).trans_le h)⟩
    refine ⟨.inr ⟨Γ,r,ys⟩, Subtype.ext (congrArg (Term.op r) ?_)⟩
    simp [ys, Tup.map_tab]

@[effect] theorem can_enum :
    Can (ALL (S : Sig.{u}) (V : S.I → Type u) [∀ i, ERep (V i)],
      S.data ⟶ₑ (INPUT i, enumerate (V i)) ⟶ₑ
      INPUT i, enumerate (Term S V i)) := by
  eff_intro' S V
  eff_have : INPUT n i, enumerate (Short S V n i)
  · eff_rec ih on n => n
    eff_destruct! n with [] [m]
    · eff_intro i
      eff_enum fun x => (⟨.var x, Nat.le_refl 0⟩ : Short S V 0 i)
      · rintro ⟨t,h⟩
        cases t with
        | var x => exact ⟨x,rfl⟩
        | app => simp [height] at h
      · eff
      · eff_intro x
        eff_change getE (var (V := V) x)
        eff
    · eff_have := ih m (Nat.lt_succ_self m)
      · eff
      eff_intro i
      eff_enum next m
      · exact next_surjective m
      · eff
      · eff_intro a
        eff_destruct! a with [x] [b]
        · eff_change getE (var (V := V) x)
          eff
        · eff_change getE (op b.2.1 (b.2.2.map fun _ => Subtype.val))
          eff
  eff_intro i
  eff_enum fun p : Σ n, Short S V n i => p.2.val
  · exact fun t => ⟨⟨t.height,t,le_rfl⟩,rfl⟩
  · eff
  · eff

end Term

namespace Atom

def unpack : (Σ i, Term S V i × Term S V i) → Atom S V
  | ⟨_,x,y⟩ => .eq x y

theorem unpack_pack (a : Atom S V) : unpack a.pack = a := by cases a; rfl

@[effect] theorem can_eq :
    Can (ALL (S : Sig.{u}) (V : S.I → Type u) [∀ i, ERep (V i)],
      INPUT i, INPUT (x y : Term S V i), getE (eq x y)) := by
  eff_intro' S V i x y
  eff_rep
  rw [pack]
  eff

@[effect] theorem can_pack :
    Can (ALL (S : Sig.{u}) (V : S.I → Type u) [∀ i, ERep (V i)],
      INPUT a : Atom S V, getE a.pack) := by
  eff_intro' S V (a,h)
  eff_apply h

@[effect] theorem can_enum :
    Can (ALL (S : Sig.{u}) (V : S.I → Type u) [∀ i, ERep (V i)],
      S.data ⟶ₑ (INPUT i, enumerate (V i)) ⟶ₑ enumerate (Atom S V)) := by
  eff_intro' S V
  eff_enum unpack
  · exact fun a => ⟨_,unpack_pack a⟩
  · eff
  · eff_intro (p,h)
    eff_apply h

@[effect] theorem can_semiEq :
    Can (ALL (S : Sig.{u}) (V : S.I → Type u) [∀ i, ERep (V i)],
      S.data ⟶ₑ (INPUT i, semiEqE (V i)) ⟶ₑ semiEqE (Atom S V)) := by
  eff_intro' S V a b
  rw [← Function.LeftInverse.injective unpack_pack |>.eq_iff]
  eff

@[effect] theorem can_split :
    Can (ALL (S : Sig.{u}) (V : S.I → Type u) [∀ i, ERep (V i)],
      INPUT a : Atom S V, ALL A : ETask,
      eCase (INPUT i, INPUT (x y : Term S V i), ALL _ : a = .eq x y, A) ⟶ₑ
      splitOnE a A) := by
  eff_intro' S V a A +k eff_stop
  eff_apply k a.pack.1 a.pack.2.1 a.pack.2.2 (unpack_pack a).symm <;> eff

@[effect] theorem can_sub :
    Can (ALL (S : Sig.{u}) (V : S.I → Type u) [∀ i, ERep (V i)]
      (W : S.I → Type u) [∀ i, ERep (W i)],
      INPUT (s : ∀ i, V i → Term S W i) (a : Atom S V), getE (a.sub s)) := by
  eff_intro' S V W s a
  eff_destruct! a with [i x y]
  rw [sub_eq]
  eff

@[effect] theorem can_holds :
    Can (ALL (S : Sig.{u}) (V : S.I → Type u) [∀ i, ERep (V i)]
      (M : Str S) [∀ i, ERep (M.X i)],
      M.data ⟶ₑ INPUT (v : ∀ i, V i → M.X i) (a : Atom S V), semi (a.Holds M v)) := by
  eff_intro' S V M v a
  eff_destruct! a with [i x y]
  rw [holds_eq]
  eff

end Atom

@[effect] theorem Str.can_sat :
    Can (ALL (S : Sig.{u}) (M : Str S) [∀ i, ERep (M.X i)],
      M.data ⟶ₑ INPUT (Γ : S.Ctx) (g : Guard S Γ) (x : Tup M.X Γ), semi (M.sat g x)) := by
  unfold Str.sat
  eff

namespace Alt

@[effect] theorem can_mk :
    Can (ALL (S : Sig.{u}) (Γ : S.Ctx), INPUT Δ g, getE (mk (Γ := Γ) Δ g)) := by
  eff_intro S Γ Δ g
  eff_rep
  unfold pack
  eff

@[effect] theorem can_fields :
    Can (ALL (S : Sig.{u}) (Γ : S.Ctx), INPUT a : Alt S Γ, getE a.ctx ∧ₑ getE a.post) := by
  eff_intro S Γ (a,h)
  eff_apply h

@[effect] theorem can_pack :
    Can (ALL (S : Sig.{u}) (Γ : S.Ctx), INPUT a : Alt S Γ, getE a.pack) := by
  eff_intro S Γ (a,h)
  eff_apply h

@[effect] theorem can_enum :
    Can (ALL (S : Sig.{u}), S.data ⟶ₑ INPUT Γ, enumerate (Alt S Γ)) := by
  eff_intro' S Γ
  eff_enum fun p : Σ Δ, Guard S (Δ ++ Γ) => mk p.1 p.2
  · exact fun a => ⟨a.pack,rfl⟩
  · eff
  · eff

@[effect] theorem can_semiEq :
    Can (ALL (S : Sig.{u}), S.data ⟶ₑ INPUT Γ, semiEqE (Alt S Γ)) := by
  eff_intro' S Γ a b
  have h : Function.LeftInverse (fun p => mk p.1 p.2) (pack (S := S) (Γ := Γ)) := fun _ => rfl
  rw [← h.injective.eq_iff]
  eff

end Alt

namespace Law

@[effect] theorem can_mk :
    Can (ALL (S : Sig.{u}), INPUT Γ g as, getE (mk (S := S) Γ g as)) := by
  eff_intro S Γ g as
  eff_rep
  unfold pack
  eff

@[effect] theorem can_fields :
    Can (ALL (S : Sig.{u}), INPUT l : Law S, getE l.ctx ∧ₑ getE l.pre ∧ₑ getE l.alts) := by
  eff_intro S (l,h)
  eff_apply h

@[effect] theorem can_pack :
    Can (ALL (S : Sig.{u}), INPUT l : Law S, getE l.pack) := by
  eff_intro S (l,h)
  eff_apply h

@[effect] theorem can_enum :
    Can (ALL (S : Sig.{u}), S.data ⟶ₑ enumerate (Law S)) := by
  eff_intro' S
  eff_enum fun p : Σ Γ, Guard S Γ × List (Alt S Γ) => mk p.1 p.2.1 p.2.2
  · exact fun l => ⟨l.pack,rfl⟩
  · eff
  · eff

@[effect] theorem can_semiEq :
    Can (ALL (S : Sig.{u}), S.data ⟶ₑ semiEqE (Law S)) := by
  eff_intro' S l l'
  have h : Function.LeftInverse (fun p => mk p.1 p.2.1 p.2.2) (pack (S := S)) := fun _ => rfl
  rw [← h.injective.eq_iff]
  eff

end Law

namespace Rule

@[effect] theorem can_mk :
    Can (ALL (S : Sig.{u}), INPUT Γ g, ALL as, (INPUT a, semi (as a)) ⟶ₑ
      getE (mk (S := S) Γ g as)) := by
  eff_intro S Γ g as h
  eff_change getE Γ ∧ₑ getE g ∧ₑ (INPUT a, semi (as a))
  eff

@[effect] theorem can_fields :
    Can (ALL (S : Sig.{u}), INPUT r : Rule S, r.re) := by
  eff_intro S (r,h)
  eff_apply h

end Rule

@[effect] theorem Law.can_rule :
    Can (ALL (S : Sig.{u}), S.data ⟶ₑ INPUT l : Law S, getE l.rule) := by
  unfold Law.rule
  eff
