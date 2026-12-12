module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecExpression
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Spec
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison

/-! # External corroboration for thm:J

A concrete finite input and output format as in `One/A/Codec`.
The algorithms are partial recursive functions ℕ → ℕ;
no programs as inputs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.External

open Effective Codec Deep Matrix Groups

/-- Payload is a program code. -/
def procedure {α : Sort*} (inp outp : α → Format) : Format :=
  ⟨fun c => ∀ x i, (inp x).accepts i →
    ∃ o ∈ (Denumerable.ofNat Nat.Partrec.Code c).eval i, (outp x).accepts o⟩

/-- A denominator and a program computing the numerator modulo any
positive integer. -/
def adele (x : (p : Nat.Primes) → ℚ_[p]) : Format :=
  provide fun a : ℕ => .nat a ∧ₙ provide fun z : ZHat =>
    require (0 < a ∧ ∀ p, a * x p = z p) (procedure
      (fun k : ℕ+ => .nat k)
      (fun k => .nat (ZHat.mod k z).val))

variable {K : IntermediateField ℚ ℂ} {n : Type}

def entryLabel (l : Label n) : Label (Bool × n × n) :=
  .prod .bool (l.prod l)

/-- Output the field and one representative per component.
Each gives a program for Galois action, and all adelic entries. -/
def components [DecidableEq n] [Fintype n] (l : Label n) (X : Sys K n) : Format :=
  .field X.componentField ∧ₙ provide fun r : Representatives K =>
    require (r.LeftTransversal X.componentField) <|
      table (.fin r.d) fun i =>
        procedure .coeff (fun x => .coeff ((r.σ i).val x)) ∧ₙ
        table (entryLabel l) fun j =>
          adele fun p => glEntries (X.rhoAdic p (r.σ i)) j

def model (l : Label n) (G : Model n) : Format :=
  .list (.poly (entryLabel l) .int) G.eqns

def cover (l : Label n) {G : Model n} (c : Cover G) : Format :=
  .nat c.m ∧ₙ model (.fin c.m) c.H ∧ₙ .vec l (Label.fin c.m).index c.loc

variable [DecidableEq n] [Fintype n]

def row (l : Label n) {G : Model n} {c : Cover G} (w : Row c) : Format :=
  (.matrix (.fin c.m) (.fin c.m) .coeff w.B.val ∧ₙ
    .matrix (.fin c.m) (.fin c.m) .coeff w.B.inv) ∧ₙ
  .list (.matrix l l .nat) w.centers

def report (l : Label n) (r : Report n) : Format :=
  model l r.G ∧ₙ cover l r.cover ∧ₙ
  .nat r.b ∧ₙ .nat r.a ∧ₙ .list (row l) r.rows

def exactImage [NumberField K] (l : Label n) (X : Sys K n) : Format :=
  provide fun r => require (CorrectFor X r) (report l r)

/-- Input as in thm:A plus basis matrix (columns of new basis).
The fitted system is for the specification only (not input data).
No need to specify completion frames. -/
structure Input (pp : PP) extends Problem where
  sys : Sys K i
  fits : expr.Fits pp sys
  basis : GL i ℚ

namespace Input
variable {pp : PP} (x : Input pp)

/-- Target system in the new basis. -/
def target : Sys x.K x.i := framed x.sys x.basis

def fmt : Format :=
  x.toProblem.input ∧ₙ .matrix x.i.label x.i.label .rat x.basis.val

end Input

/-- Components on every input; adelic image with stability promise. -/
structure ExternalJ (pp : PP) : Prop where
  input_admits (x : Input pp) : x.fmt.Admits
  components : Codec.Algorithm Input.fmt (fun x : Input pp => components x.i.label x.target)
  image : Codec.Algorithm
    (fun x : {x : Input pp // Stable x.target} => x.val.fmt)
    (fun x => exactImage x.val.i.label x.val.target)

def Theorem : Prop := ExternalJ comparisonPP

end OAI.NumberTheory.Transcendence.MumfordTate.J.External
