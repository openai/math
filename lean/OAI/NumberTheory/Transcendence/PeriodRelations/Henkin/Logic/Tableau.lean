module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic.Tasks
public import OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic.Contexts

/-!
# Coherent proof calculus: finite tableau

A tableau for a closed existential conclusion is a finite list of lines.
Each line proves that a context (list of atom assumptions using numbered
free variables; read existentially) implies our conclusion. The rules:

* Leaf: conclusion is immediate from the context (there's a substitution
  for the existential variables witnessing this).
* Application of an axiom (theory or logical equality) at terms for which
  the premisses are in the context. For each alternative, need another line,
  lower height, extending context according to that alternative (using
  fresh variables).

Height lets us amalgamate the certificates by concatenation.

This file specifies the syntax and verification predicate, and states the
results on the calculus used for matrix proof-finding.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic.Tableau

open Effective

universe u
variable {S : Sig.{u}}

/-- Numbered variables, available at every sort. -/
abbrev NL (_ : S.I) := ULift.{u} ℕ

abbrev Word (S : Sig.{u}) := Term S NL
abbrev Bundle (S : Sig.{u}) := Tup (Word S)
abbrev Glyph (S : Sig.{u}) := Atom S NL
abbrev Cond (S : Sig.{u}) := List (Glyph S)

/-- Instance of a guard at terms. -/
def plug {Γ} (g : Guard S Γ) (x : Bundle S Γ) : Cond S :=
  g.map (Atom.sub x.atVar)

section Fresh

/-- Variable occurrences. -/
def occ {i} (t : Word S i) : List (Σ i : S.I, NL i) :=
  t.fold (fun _ _ _ xs => (List.ofFn xs.get).flatten)
    (fun j v => [⟨j, v⟩])

def bundleOcc {Γ} (x : Bundle S Γ) :=
  (List.ofFn (fun j => occ (x.get j))).flatten

def glyphOcc : Glyph S → List (Σ i : S.I, NL i)
  | .eq x y => occ x ++ occ y

def condOcc (c : Cond S) := c.flatMap glyphOcc

def bound {Γ} (c : Cond S) (x : Bundle S Γ) : ℕ :=
  ((condOcc c ++ bundleOcc x).map (fun k => k.2.down + 1)).foldr max 0

/-- Fresh variable tuple starting at n. -/
def fresh (Γ : S.Ctx) (n : ℕ) : Bundle S Γ :=
  Tup.tab (fun j => .var ⟨n + j.val⟩)

/-- Extend context by an alternative, using successive fresh variables. -/
def child {Γ} (c : Cond S) (x : Bundle S Γ) (a : Alt S Γ) : Cond S :=
  c ++ plug a.post ((fresh a.ctx (bound c x)).append x)

end Fresh

section Logical

/-! Logical axiom schemas for equality. Schema parameters always
visible in the Law: sorts/context and symbol read off from conclusion. -/

/-- Horn law. -/
def horn {Γ} (g : Guard S Γ) (q : Atom S (Var Γ)) : Law S :=
  ⟨Γ, g, [⟨[], [q]⟩]⟩

def vars (Γ : S.Ctx) : Tup (Term S (Var Γ)) Γ :=
  Tup.tab (fun j => .var ⟨j, rfl⟩)

/-- x=x -/
def reflLaw (i : S.I) : Law S :=
  let x := (vars [i]).head
  horn [] (.eq x x)

/-- x=y, x=z imply y=z -/
def cancelLaw (i : S.I) : Law S :=
  let v := vars [i,i,i]
  let x := v.head
  let y := v.tail.head
  let z := v.tail.tail.head
  horn [.eq x y, .eq x z] (.eq y z)

/-- Componentwise x=y implies f(x)=f(y) -/
def congrLaw {Γ i} (f : S.Op Γ i) : Law S :=
  let x := (vars (Γ ++ Γ)).left
  let y := (vars (Γ ++ Γ)).right
  horn (List.ofFn (fun j => .eq (x.get j) (y.get j))) (.eq (.op f x) (.op f y))

/-- Logical axioms. -/
def logic : Thy S := fun l =>
  (∃ i, l = reflLaw i) ∨
  (∃ i, l = cancelLaw i) ∨
  (∃ Γ i, ∃ f : S.Op Γ i, l = congrLaw f)

def aug (T : Thy S) : Thy S := fun l => T l ∨ logic l

end Logical

section Lines

/-- Application data on a line. -/
abbrev Inst (S : Sig.{u}) := Σ l : Law S, Bundle S l.ctx

/-- Line format, with W specifying the witness format for leaf certificates. -/
abbrev Line (S : Sig.{u}) (W : Type u) := ℕ × Cond S × (W ⊕ Inst S)

variable {W : Type u}

/-- Single line justified among the others. For a leaf, `target` computes
from the witness a list of atoms which must occur among the assumptions.
For an application of an axiom, all child contexts must occur as lines of
strictly smaller height. -/
def Justified (T : Thy S) (target : W → Cond S)
    (p : List (Line S W)) : Line S W → Prop
  | (_, c, .inl w) => target w ⊆ c
  | (h, c, .inr i) =>
    aug T i.1 ∧
    plug i.1.pre i.2 ⊆ c ∧
    ∀ a ∈ i.1.alts, ∃ r ∈ p, r.2.1 = child c i.2 a ∧ r.1 < h

def Checked (T : Thy S) (target : W → Cond S)
    (p : List (Line S W)) : Prop :=
  ∀ r ∈ p, Justified T target p r

def Cert (T : Thy S) (target : W → Cond S)
    (c : Cond S) (p : List (Line S W)) : Prop :=
  Checked T target p ∧ ∃ r ∈ p, r.2.1 = c

end Lines

/-- Proof format for existential conclusions. -/
abbrev Proof (S : Sig.{u}) (Γ : S.Ctx) := List (Line S (Bundle S Γ))

/-- Verification predicate. -/
def Proves (T : Thy S) {Γ} (g : Guard S Γ) (p : Proof S Γ) : Prop :=
  Cert T (plug g) [] p

/-- Validity of the existential closure of a guard. -/
def Valid (T : Thy S) {Γ} (g : Guard S Γ) : Prop :=
  ∀ M : Str S, M.Models T → ∃ x, M.sat g x

/-- Tasks for proof search. -/
def proofs (T : Thy S) : ETask :=
  INPUT (Γ : S.Ctx) (g : Guard S Γ),
    (INPUT p, semi (Proves T g p)) ∧ₑ
    semi (Valid T g) ∧ₑ
    (ALL _ : Valid T g, FIND p, Proves T g p)

/-- Soundness and effective completeness (assembly node). -/
def ProofSearch : Prop :=
  (∀ (S : Sig.{u}) (T : Thy S) Γ (g : Guard S Γ) p, Proves T g p → Valid T g) ∧
  Can (ALL (S : Sig.{u}) (T : Thy S), S.data ⟶ₑ T.re ⟶ₑ proofs T)
