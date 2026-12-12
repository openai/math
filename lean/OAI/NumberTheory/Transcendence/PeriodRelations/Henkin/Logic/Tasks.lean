module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic.Syntax

/-!
# Coherent chase: task interfaces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic

open Effective

universe u

section Chase

/-- Admissible single leg in a zigzag witnessing reachability. Backward steps have
to lift witnesses of *each alternative*, and be surjective on sorts. -/
def Step {S : Sig.{u}} (T : Thy S) (r : Rule S) (M N : Str S) : Prop :=
  Nonempty (Hom M N) ∨
  ∃ h : Hom N M, (∀ i, Function.Surjective (h.f i)) ∧ h.LiftsAll T ∧ h.Lifts r

/-- Semantic hypothesis of chase lemma.

It isn't necessary to impose modeling hypotheses on intermediate structures. -/
def Reach {S : Sig.{u}} (T : Thy S) (r : Rule S) : Prop :=
  ∃ M : Str S, M.Models T ∧ M.Obeys r ∧
    ∀ N : Str S, N.Models T → (∀ i, Countable (N.X i)) →
      Relation.ReflTransGen (Step T r) M N

/-- Effective model task. -/
def model {S : Sig.{u}} (T : Thy S) (r : Rule S) : ETask :=
  SOME M : Str S, ensureE (M.Models T ∧ M.Obeys r)
    (SOME e : ∀ i, ERep (M.X i), @Str.data _ M e)

/-- Effective chase lemma (assembly node). -/
def Chase : Prop :=
  Can (ALL (S : Sig.{u}) (T : Thy S) (r : Rule S) (_ : Reach T r),
    S.data ⟶ₑ T.re ⟶ₑ getE r ⟶ₑ model T r)

end Chase

section Book
universe v

/-- A stage for compiling a coherent theory.

`W` is some domain of signature-structures, perhaps with evidence or interpretations.
`arrow` chooses which homomorphisms are required to lift. -/
structure Stage (S : Sig.{u}) where
  W : Type v
  str : W → Str S
  arrow : ∀ x y, Hom (str x) (str y) → Prop

variable {S : Sig.{u}} (a : Stage.{u,v} S)

/-- `T` presents `P` over stage `a`. -/
structure Stage.Presents (P : a.W → Prop) (T : Thy S) : Prop where
  iff : ∀ x, (a.str x).Models T ↔ P x
  lifts {x y} (h : Hom (a.str x) (a.str y)) (ok : a.arrow x y h)
      (px : P x) (py : P y) : h.LiftsAll T

/-- Compile an r.e. theory presenting the property. -/
def book (P : a.W → Prop) : ETask :=
  SOME T, ensureE (a.Presents P T) T.re

/-- Restrict stage. -/
def Stage.on (P : a.W → Prop) : Stage S where
  W := {x // P x}
  str x := a.str x
  arrow x y := a.arrow x y

/-- Symbolic representation at a variable valuation.
With this representation we can extract terms. -/
@[implicit_reducible] def Str.rep (M : Str S) {Γ} (x : Tup M.X Γ) (i : S.I) : ERep (M.X i) :=
  ⟨fun z => FIND t : Term S (Var Γ) i, t.eval M x.atVar = z⟩

/-- Compile a guard for a proposition at a variable valuation. -/
def Str.guard (M : Str S) {Γ} (x : Tup M.X Γ) (p : Prop) : ETask :=
  FIND g, M.sat g x ↔ p

end Book
