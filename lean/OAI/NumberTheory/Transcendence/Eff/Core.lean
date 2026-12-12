module

public import Mathlib.Computability.PartrecCode

/-!
# Effectiveness via lazy realizability

Logic for working with algorithms: partial recursive functions on naturals,
on arbitrary (promised) domains and up to possibly many-valued specifications.
Supports higher-order functions, dependent types, quotients, data that have many
codes, etc. No choice of low-level encoding has to propagate beyond a
corresponding I/O lemma.

## Reading statements

* `ETask` is an algorithmic task; `Can A` means solvable.
* `A ⟶ₑ B`: reduce B to A, i.e. compute B given A. `A ∧ₑ B`: do both.
* `ALL x, A x`: single solution that works for all x. Does NOT give the
  algorithm a code for x! `SOME x, A x`: solve the task for some x.
* `getE x`: produce x, relative to a representation (`ERep`, typically
  inferred). `INPUT x, A x` is `ALL x, getE x ⟶ₑ A x`.
* `FIND x, p x`: produce some x satisfying p.
* `Eff x` is `Can (getE x)`, computability. For functions: computes outputs
  from inputs (uniformly). You can use proofs as inputs (domain promises),
  Prop as output (DECIDES a predicate; for r.e., use `semi`), even return
  an `ETask` (in which case read 'produce' as 'solve').

E.g., `Eff (fun (x : ℕ) (_ : Good x) => FIND y : ℕ, Spec x y)` means existence of
a partial recursive function on ℕ which on each good x returns some satisfactory y.

As usual with computability statements, take care which parameters the algorithm
must be uniform in; e.g., `∀ x : ℕ, Eff (f x)` for `f : ℕ → ℕ` is vacuous;
use `Eff f` or `Can (INPUT x, getE (f x))`.

## Semantics

A task specifies a success criterion on a *computation*, a `Part ℕ`. In
particular solving a task needn't involve halting, unless the specification
calls for it. Application inputs are provided as program numbers (to allow
laziness, dovetailing etc.; it is not required that the algorithm preserve
extensional equality).

`ALL`, `SOME` and `INPUT` support either unparenthesized arguments (possibly with
a common type), or parenthesized arguments and instance binders.
Like ∃ binder syntax, the type in a binder group is *duplicated*: avoid capture
(e.g. don't write `(x y : T x)`).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective
open Nat.Partrec (Code)
universe u v
variable {α : Sort u}

/-! ### Operational semantics -/

def ueval (i n : ℕ) : Part ℕ :=
  (Denumerable.ofNat Code i).eval n

theorem ueval_spec (i n : ℕ) :
    ueval i n = (Denumerable.ofNat Code i).eval n := by exact rfl

/-- Argument passed to a procedure. The redundant field `out` is for defeqs. -/
structure EArg where
  num : ℕ
  out : Part ℕ
  spec : ueval num 0 = out

/-- Call a procedure with an argument. -/
def callE (f : Part ℕ) (x : ℕ) : Part ℕ := f.bind fun i => ueval i x

theorem callE_spec (f : Part ℕ) (x : ℕ) :
    callE f x = f.bind (fun i => ueval i x) := by exact rfl

/-! ### Tasks -/

structure ETask where
  criterion : Part ℕ → Prop

@[expose] section

def Solves (A : ETask) (r : Part ℕ) : Prop := A.criterion r

/-- Existence of a solution. Note every individual result (including divergence)
can be implemented by a program. -/
def Can (A : ETask) : Prop := ∃ r, Solves A r

/-- Produce x. -/
class ERep (α : Sort u) where
  task : α → ETask

def getE [ERep α] (x : α) : ETask := ERep.task x

def Eff [ERep α] (x : α) : Prop := Can (getE x)

def eArrow (A B : ETask) : ETask :=
  ⟨fun f => ∀ x : EArg, Solves A x.out → Solves B (callE f x.num)⟩

scoped infixr:25 " ⟶ₑ " => eArrow

def eBoth (A B : ETask) : ETask :=
  ⟨fun f => Solves A (callE f 0) ∧ Solves B (callE f 1)⟩

scoped infixr:35 " ∧ₑ " => eBoth

def eAll (tasks : α → ETask) : ETask :=
  ⟨fun r => ∀ x, Solves (tasks x) r⟩

def eSome (tasks : α → ETask) : ETask :=
  ⟨fun r => ∃ x, Solves (tasks x) r⟩

def eInput [ERep α] (tasks : α → ETask) : ETask :=
  eAll fun x => getE x ⟶ₑ tasks x

/-- Require `p` to hold and do `A`. -/
def ensureE (p : Prop) (A : ETask) : ETask :=
  ⟨fun r => p ∧ Solves A r⟩

def eFind [ERep α] (p : α → Prop) : ETask :=
  eSome fun x => ensureE (p x) (getE x)

/-- Semidecision problem: halt iff p. -/
def semi (p : Prop) : ETask :=
  ⟨fun r => r.Dom ↔ p⟩

/-- No requirements. -/
def idleE : ETask := ⟨fun _ => True⟩

instance repProof (p : Prop) : ERep p := ⟨fun _ => idleE⟩

instance repNat : ERep ℕ :=
  ⟨fun n => ⟨fun r => r = Part.some n⟩⟩

/-- Decision problem: return 1 if true, 0 if false. -/
instance repProp : ERep Prop :=
  ⟨fun p => @ite ETask p (Classical.propDecidable _) (getE (1 : ℕ)) (getE (0 : ℕ))⟩

instance repTask : ERep ETask := ⟨fun A => A⟩

instance repFun {β : α → Type v} [ERep α] [∀ x, ERep (β x)] :
    ERep ((x : α) → β x) :=
  ⟨fun f => eInput fun x => getE (f x)⟩

end

open Lean

syntax ebPlain := "(" binderIdent+ " : " term ")"
syntax ebInst := "[" (atomic(ident " : "))? term "]"
syntax ebBracketed := ebPlain <|> ebInst
syntax ebMany := ebBracketed+
syntax ebOne := binderIdent+ (" : " term)?
syntax ebinders := ebOne <|> ebMany

meta def expandEBinders (combinator : Name) (bs : Syntax) (body : Syntax) : MacroM Syntax := do
  let op := mkCIdentFrom (← getRef) combinator
  if bs[0].getKind == ``ebOne then
    let b := bs[0]
    expandExplicitBindersAux op b[0].getArgs (if b[1].isNone then none else some b[1][1]) body
  else
    bs[0][0].getArgs.foldrM (fun b tail => do
      if b[0].getKind == ``ebInst then
        if b[0][1].isNone then
          return (← `($op (fun [$(⟨b[0][2]⟩)] => $(⟨tail⟩)))).raw
        else
          return (← `($op (fun [$(⟨b[0][1][0]⟩) : $(⟨b[0][2]⟩)] => $(⟨tail⟩)))).raw
      else
        expandExplicitBindersAux op b[0][1].getArgs (some b[0][3]) tail)
      body

scoped macro "ALL " bs:ebinders ", " A:term : term => do
  return ⟨← expandEBinders ``eAll bs A⟩

scoped macro "SOME " bs:ebinders ", " A:term : term => do
  return ⟨← expandEBinders ``eSome bs A⟩

scoped macro "INPUT " bs:ebinders ", " A:term : term => do
  return ⟨← expandEBinders ``eInput bs A⟩

scoped macro "FIND " x:ident ", " p:term : term =>
  `(eFind fun $x:ident => $p)

scoped macro "FIND " x:ident " : " ty:term ", " p:term : term =>
  `(eFind fun $x:ident : $ty => $p)

end OAI.NumberTheory.Transcendence.Effective
