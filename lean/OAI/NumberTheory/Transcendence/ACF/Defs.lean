module

public import OAI.NumberTheory.Transcendence.Eff.MatrixDefs
public import OAI.NumberTheory.Transcendence.Eff.RealDefs
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# ACF: effective transfer (interface definitions)

The worlds represent algebraically closed fields equipped with an
interpretation of constant symbols (indexed by qbar).
An effective description of a proposition at such a world consists
of a propositional combination of polynomial equations in the
constant symbols which evaluates there to that proposition.

Uniform descriptions are of particular interest: we can decide in
characteristic zero, compute bounds for spreading to large
characteristic, etc.

In addition to just propositions, we also allow variables and symbolic
descriptions of various kinds of objects.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ACF

open Effective

structure World where
  K : Type
  [field : Field K]
  [closed : IsAlgClosed K]
  /-- Interpretation of the constant symbols. No constraint. -/
  ι : qbar → K

attribute [instance] World.field World.closed

namespace World

abbrev complex : World := { K := ℂ, ι := Subtype.val }

abbrev alg : World := { K := qbar, ι := id }

abbrev emb {K : Type} [Field K] [IsAlgClosed K] (ι : qbar →+* K) : World :=
  { K := K, ι := ι }

end World

/-- A formula for constructible sets as finite unions of basic pieces
(equations, inequations). -/
abbrev Formula (X : Type) := List (List (MvPolynomial X ℤ) × List (MvPolynomial X ℤ))

def holds {X K : Type} [CommRing K] (φ : Formula X) (v : X → K) : Prop :=
  ∃ c ∈ φ, (∀ f ∈ c.1, MvPolynomial.aeval v f = 0) ∧
    (∀ f ∈ c.2, MvPolynomial.aeval v f ≠ 0)

variable {w : World}

/-- The values of some (initial segment of) variable symbols in a world. -/
structure Scene (w : World) where
  n : ℕ
  vars : Fin n → w.K

namespace Scene

def empty (w : World) : Scene w where
  n := 0
  vars := Fin.elim0

/-- Extension by some more variables. -/
def push (Γ δ : Scene w) : Scene w where
  n := Γ.n + δ.n
  vars := Fin.append Γ.vars δ.vars

def accepts (Γ : Scene w) (x : ℕ → w.K) : Prop :=
  ∀ i, x i.val = Γ.vars i

lemma push_accepts {Γ δ : Scene w} {x : ℕ → w.K}
    (h : (Γ.push δ).accepts x) : Γ.accepts x := by
  intro i
  simpa [push] using h (Fin.castAdd δ.n i)

end Scene

def arity (Γ : Scene w) : ETask := getE Γ.n

/-- A symbolic representation. At a given scene, there is a task for
"giving x". We ask that a solution stays a solution upon adding new
variables to the context. -/
class SRep (w : World) (X : Type) where
  task : Scene w → X → ETask
  weaken : ∀ Γ δ x r, Solves (task Γ x) r → Solves (task (Γ.push δ) x) r

/-- Give a symbolic description in a context. -/
def sd {X : Type} [SRep w X] (Γ : Scene w) (x : X) : ETask :=
  ⟨(SRep.task Γ x).criterion⟩

/-- Constants and variable symbols. -/
abbrev Symbols := qbar ⊕ ℕ

def interp (w : World) (x : ℕ → w.K) : Symbols → w.K := Sum.elim w.ι x

namespace SRep

/-- Return a formula which at this scene gives the right truth value. -/
instance prop : SRep w Prop where
  task Γ p :=
    FIND φ : Formula Symbols, ∀ x, Γ.accepts x → (holds φ (interp w x) ↔ p)
  weaken := by
    rintro _ _ _ _ ⟨φ, h, s⟩
    exact ⟨φ, fun x hx => h x (Scene.push_accepts hx), s⟩

/-- Single out the value by a formula. -/
instance elem : SRep w (no_index w.K) where
  task Γ a :=
    FIND φ : Formula (Symbols ⊕ Unit),
      ∀ x, Γ.accepts x → ∀ y, (holds φ (Sum.elim (interp w x) (fun _ => y)) ↔ a = y)
  weaken := by
    rintro _ _ _ _ ⟨φ, h, s⟩
    exact ⟨φ, fun x hx => h x (Scene.push_accepts hx), s⟩

@[implicit_reducible] def via {X Y : Type} [SRep w Y] (f : X → Y) : SRep w X where
  task Γ x := sd Γ (f x)
  weaken Γ δ x := weaken Γ δ (f x)

instance subtype {X : Type} [SRep w X] (p : X → Prop) : SRep w (Subtype p) :=
  via Subtype.val

instance unit : SRep w Unit where
  task _ _ := idleE
  weaken _ _ _ _ h := h

instance prod {X Y : Type} [SRep w X] [SRep w Y] : SRep w (X × Y) where
  task Γ x := sd Γ x.1 ∧ₑ sd Γ x.2
  weaken Γ δ x _ h := ⟨weaken Γ δ x.1 _ h.1, weaken Γ δ x.2 _ h.2⟩

instance pi {I : Type} [ERep I] {X : I → Type} [∀ i, SRep w (X i)] :
    SRep w ((i : I) → X i) where
  task Γ x := INPUT i, sd Γ (x i)
  weaken Γ δ x _ h i a ha := weaken Γ δ (x i) _ (h i a ha)

instance units {X : Type} [Monoid X] [SRep w X] : SRep w Xˣ where
  task Γ x := sd Γ x.val ∧ₑ sd Γ x⁻¹.val
  weaken Γ δ x _ h := ⟨weaken Γ δ x.val _ h.1, weaken Γ δ x⁻¹.val _ h.2⟩

instance matrix {m n X : Type} [ERep m] [ERep n] [SRep w X] :
    SRep w (Matrix m n X) where
  task Γ x := INPUT i j, sd Γ (x i j)
  weaken Γ δ x _ h i a ha j b hb := weaken Γ δ (x i j) _ (h i a ha j b hb)

instance nat : SRep w ℕ where
  task _ x := getE x
  weaken _ _ _ _ h := h

instance int : SRep w ℤ where
  task _ x := getE x
  weaken _ _ _ _ h := h

instance mvPolynomial {I : Type} [ERep I] : SRep w (MvPolynomial I (no_index w.K)) where
  task Γ f :=
    (FIND s, f.support ⊆ s) ∧ₑ
    INPUT i, sd Γ (f.coeff i)
  weaken Γ δ f _ h :=
    ⟨h.1, fun i a ha => weaken Γ δ (f.coeff i) _ (h.2 i a ha)⟩

end SRep

/-- Give a symbolic description of a proposition (no variables). -/
def desc (w : World) (p : Prop) := sd (Scene.empty w) p

/-- Uniform description over all worlds. -/
def describe (p : World → Prop) := ALL w, desc w (p w)

/-- Give a parametrization suitable for symbolic quantification.
A superset `s` can first be used and the quantification then restricted by a formula. -/
def presentSub {X : Type} [SRep w X] (s : Set X) : ETask :=
  SOME n : ℕ, getE n ∧ₑ
    SOME f : (Fin n → w.K) → X,
      ensureE (Set.range f = s) (
        ALL (Γ : Scene w) (x : Fin n → w.K), arity Γ ⟶ₑ sd Γ x ⟶ₑ sd Γ (f x))

/-- Ability to quantify a type. -/
def present (w : World) (X : Type) [SRep w X] := presentSub (w := w) (Set.univ : Set X)

/-- Ability to express equality symbolically on a type. -/
def equality (w : World) (X : Type) [SRep w X] : ETask :=
  ALL (Γ : Scene w) (x y : X), arity Γ ⟶ₑ sd Γ x ⟶ₑ sd Γ y ⟶ₑ sd Γ (x = y)

/-- A symbolic conditional. Regardless of the truth of the condition,
the two inputs to the branch are both to be provided. -/
def branch (w : World) (X : Type) [SRep w X] : ETask :=
  ALL (Γ : Scene w) (p : Prop) [Decidable p] (x y : X),
    arity Γ ⟶ₑ sd Γ p ⟶ₑ sd Γ x ⟶ₑ sd Γ y ⟶ₑ sd Γ (if p then x else y)

end OAI.NumberTheory.Transcendence.ACF
