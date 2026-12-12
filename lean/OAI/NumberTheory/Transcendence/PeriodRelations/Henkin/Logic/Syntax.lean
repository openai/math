module

public import OAI.NumberTheory.Transcendence.Eff.Finite
public import OAI.NumberTheory.Transcendence.Eff.MoreTools

/-!
# Languages for the coherent chase
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic

open Effective

universe u

section tuples
variable {I : Type u}

/-- Heterogeneous tuple in a list-indexed context. -/
def Tup (X : I → Type u) : List I → Type u
  | [] => PUnit
  | i :: is => X i × Tup X is

namespace Tup
variable {X Y Z : I → Type u} {Γ Δ : List I} {i : I}

def nil : Tup X [] := .unit
def cons (x : X i) (xs : Tup X Γ) : Tup X (i :: Γ) := (x, xs)
def head (xs : Tup X (i :: Γ)) : X i := xs.1
def tail (xs : Tup X (i :: Γ)) : Tup X Γ := xs.2
def map (f : ∀ i, X i → Y i) : {Γ : List I} → Tup X Γ → Tup Y Γ
  | [], _ => .nil
  | _ :: _, xs => .cons (f _ xs.head) (map f xs.tail)
def append : {Γ : List I} → Tup X Γ → Tup X Δ → Tup X (Γ ++ Δ)
  | [], _, y => y
  | _ :: _, x, y => .cons x.head (append x.tail y)

/-- Coordinate via Fin. -/
def get : {Γ : List I} → Tup X Γ → (j : Fin Γ.length) → X (Γ.get j)
  | [], _, j => Fin.elim0 j
  | _ :: _, xs, j => Fin.cases xs.head (fun l => get xs.tail l) j

def tab : {Γ : List I} → ((j : Fin Γ.length) → X (Γ.get j)) → Tup X Γ
  | [], _ => .nil
  | _ :: _, f => .cons (f 0) (tab (fun l => f l.succ))

end Tup

end tuples

section

/-- Many-sorted first-order signature with tasks representing sorts and symbols. -/
structure Sig where
  I : Type u
  Op : List I → I → Type u
  [repI : ERep I]
  [repOp : ∀ Γ i, ERep (Op Γ i)]

attribute [instance] Sig.repI Sig.repOp

abbrev Sig.Ctx (S : Sig.{u}) := List S.I

structure Str (S : Sig.{u}) where
  X : S.I → Type u
  [ne : ∀ i, Nonempty (X i)]
  op {Γ : S.Ctx} {i} : S.Op Γ i → Tup X Γ → X i

attribute [instance] Str.ne

variable {S : Sig.{u}}

structure Hom (M N : Str S) where
  f : ∀ i, M.X i → N.X i
  op {Γ i} (r : S.Op Γ i) (x : Tup M.X Γ) : f i (M.op r x) = N.op r (x.map f)

inductive Term (S : Sig.{u}) (V : S.I → Type u) : S.I → Type u
| var {i} : V i → Term S V i
| app {Γ : S.Ctx} {i} : S.Op Γ i → ((j : Fin Γ.length) → Term S V (Γ.get j)) → Term S V i

variable {V : S.I → Type u}

def Term.op {Γ : S.Ctx} {i} (r : S.Op Γ i) (args : Tup (Term S V) Γ) : Term S V i :=
  .app r args.get

/-- Recursion. -/
def Term.fold {X : S.I → Type u} (op : (Γ : S.Ctx) → (i : S.I) → S.Op Γ i → Tup X Γ → X i)
    (init : ∀ i, V i → X i) : {i : S.I} → Term S V i → X i
  | _, .var x => init _ x
  | _, .app r xs => op _ _ r (Tup.tab (fun j => fold op init (xs j)))

def Term.eval (M : Str S) (v : ∀ i, V i → M.X i) {i} (t : Term S V i) : M.X i :=
  t.fold (fun _ _ => M.op) v

/-- Substitution. -/
def Term.sub {W : S.I → Type u} (s : ∀ i, V i → Term S W i) {i} (t : Term S V i) :
    Term S W i :=
  t.fold (fun _ _ => Term.op) s

inductive Atom (S : Sig.{u}) (V : S.I → Type u)
| eq {i} (x y : Term S V i)

def Atom.Holds (M : Str S) (v : ∀ i, V i → M.X i) : Atom S V → Prop
  | .eq x y => x.eval M v = y.eval M v

def Atom.sub {W : S.I → Type u} (s : ∀ i, V i → Term S W i) : Atom S V → Atom S W
  | .eq x y => .eq (x.sub s) (y.sub s)

end

section

structure Var {I : Type u} (Γ : List I) (i : I) : Type u where
  ix : Fin Γ.length
  eq : Γ.get ix = i

def Tup.atVar {I : Type u} {X : I → Type u} {Γ : List I} (xs : Tup X Γ)
    (i : I) (v : Var Γ i) : X i :=
  v.eq ▸ xs.get v.ix

/-- Guard: finite conjunction of atoms in context Γ. -/
abbrev Guard (S : Sig.{u}) (Γ : S.Ctx) := List (Atom S (Var Γ))

def Str.sat {S : Sig.{u}} (M : Str S) {Γ} (g : Guard S Γ) (x : Tup M.X Γ) : Prop :=
  ∀ a ∈ g, a.Holds M x.atVar

/-- Alternative binding an additional context, appended on the left. -/
structure Alt (S : Sig.{u}) (Γ : S.Ctx) where
  ctx : S.Ctx
  post : Guard S (ctx ++ Γ)

/-- Law: universally on context, pre implies the disjunction over alternatives,
each existentially quantified. Thus a coherent sequent. -/
structure Law (S : Sig.{u}) where
  ctx : S.Ctx
  pre : Guard S ctx
  alts : List (Alt S ctx)

/-- Infinitary variant. -/
structure Rule (S : Sig.{u}) where
  ctx : S.Ctx
  pre : Guard S ctx
  alts : Alt S ctx → Prop

variable {S : Sig.{u}}

/-- Law as rule. -/
def Law.rule (l : Law S) : Rule S := ⟨l.ctx,l.pre,(· ∈ l.alts)⟩

def Str.Obeys (M : Str S) (r : Rule S) : Prop :=
  ∀ x, M.sat r.pre x → ∃ a, r.alts a ∧ ∃ y, M.sat a.post (Tup.append y x)

/-- Finitary coherent theory. -/
abbrev Thy (S : Sig.{u}) := Law S → Prop

def Str.Models (M : Str S) (T : Thy S) : Prop :=
  ∀ l, T l → M.Obeys l.rule

/-- Lifting property of a homomorphism at a rule. -/
def Hom.Lifts {M N : Str S} (h : Hom M N) (r : Rule S) : Prop :=
  ∀ x, M.sat r.pre x → ∀ a, r.alts a → ∀ y, N.sat a.post (Tup.append y (x.map h.f)) →
    ∃ z, M.sat a.post (Tup.append z x) ∧ z.map h.f = y

def Hom.LiftsAll {M N : Str S} (h : Hom M N) (T : Thy S) : Prop :=
  ∀ l, T l → h.Lifts l.rule

end

section Effective

/-- Tup represented via Fin-indexed access. When working with it, use the `Tup`
head consistently (avoid the underlying products). -/
instance {I : Type u} (X : I → Type u) [∀ i, ERep (X i)] (Γ : List I) : ERep (Tup X Γ) :=
  .via Tup.get

instance {I : Type u} (Γ : List I) (i : I) : ERep (Var Γ i) := .via Var.ix

variable {S : Sig.{u}} {V : S.I → Type u}

def Term.task [∀ i, ERep (V i)] : {i : S.I} → Term S V i → ETask
  | _, .var x => getE false ∧ₑ getE x
  | _, .app (Γ := Γ) r xs => getE true ∧ₑ getE Γ ∧ₑ getE r ∧ₑ (INPUT j, task (xs j))

instance [∀ i, ERep (V i)] (i : S.I) : ERep (Term S V i) := ⟨Term.task⟩

def Atom.pack : Atom S V →
    (Σ i, Term S V i × Term S V i)
  | .eq x y => ⟨_,x,y⟩

instance [∀ i, ERep (V i)] : ERep (Atom S V) := .via Atom.pack

def Alt.pack {Γ} (a : Alt S Γ) : Σ Δ, Guard S (Δ ++ Γ) := ⟨a.ctx,a.post⟩

instance (Γ : S.Ctx) : ERep (Alt S Γ) := .via Alt.pack

def Law.pack (l : Law S) : Σ Γ, Guard S Γ × List (Alt S Γ) := ⟨l.ctx,l.pre,l.alts⟩

instance : ERep (Law S) := .via Law.pack

/-- Effectivity task on signature. Enumeration, equality on sorts, semidecision of
equality on symbols. -/
def Sig.data (S : Sig.{u}) : ETask :=
  enumerate S.I ∧ₑ decEqE S.I ∧ₑ
  (INPUT Γ i, enumerate (S.Op Γ i) ∧ₑ semiEqE (S.Op Γ i))

/-- Effectivity of structure. -/
def Str.data (M : Str S) [∀ i, ERep (M.X i)] : ETask :=
  (INPUT i, enumerate (M.X i) ∧ₑ semiEqE (M.X i)) ∧ₑ
  (INPUT (Γ : S.Ctx) (i : S.I) (r : S.Op Γ i) (x : Tup M.X Γ), getE (M.op r x))

/-- A theory is given by a semi-decision procedure for membership.
(Thus also searchable and enumerable given signature data.) -/
def Thy.re (T : Thy S) : ETask := INPUT l, semi (T l)

def Rule.re (r : Rule S) : ETask :=
  getE r.ctx ∧ₑ getE r.pre ∧ₑ (INPUT a, semi (r.alts a))

instance : ERep (Rule S) := ⟨Rule.re⟩

end Effective
