module

public import OAI.Tactic.RelationalAlgebra.Compiler.Guards
public import OAI.Tactic.RelationalAlgebra.Compiler.Input

/-!
# Replay scalar proofs

Read the equational closure and deduction DAG from the generated
certificate (assumed well-formed), emitting kernel proofs.

We emit a declaration per universal consequence (`Job`). Some are
unary checks discharged earlier through the SIMD backend (passed in as
`ScalarWorld.checks`); others are symbolic derivations from smaller
jobs using closure steps.

Sharing strategy:

* Direct terms and proofs as `Expr` DAGs.
* Combinator-style proofs to handle arbitrary sharing across steps of
  hypothetical reasoning (see `Guards.lean`).
* Within each job, work under the conjunction of all hypotheses,
  to avoid syntactic noise from entering many binders. Curry once at
  the end. Theorems exported by this pass have implication spines
  using `Render.Imp` (abbreviation); apply as usual.
-/

public section

namespace OAI.Tactic.RelationalAlgebra.Compiler

open Lean

namespace Render

theorem cg1 (A R : Type) (f : A → R) (a a' : A) :
    a = a' → f a = f a' := by
  intro h; cases h; rfl

theorem cg2 (A B R : Type) (f : A → B → R) (a : A) (b : B) (a' : A) (b' : B) :
    a = a' → b = b' → f a b = f a' b' := by
  intro h h'; cases h; cases h'; rfl

theorem cg3 (A B C R : Type) (f : A → B → C → R) (a : A) (b : B) (c : C)
    (a' : A) (b' : B) (c' : C) :
    a = a' → b = b' → c = c' → f a b c = f a' b' c' := by
  intro h h' h''; cases h; cases h'; cases h''; rfl

theorem curryNil (c : Prop) (p : True → c) : c :=
  p ⟨⟩

theorem curryCons (c h t pack : Prop) (k : (pack → c) → t) (p : h ∧ pack → c) :
    Imp h t :=
  fun x => k fun xs => p ⟨x, xs⟩

theorem discharge (p c : Prop) (f : (True → p) → c) (h : p) : c :=
  f fun _ => h

meta section

/-! ## Input format -/

inductive Arg
  | param (n : Nat)
  | term (t : Nat)
  | col (i : Nat)
  | sorted (i : Nat)
  | factRef (i : Nat)
  | trueRefl

def Arg.read : RD Arg := do
  match ← nat with
  | 0 => return .param (← nat)
  | 1 => return .term (← nat)
  | 2 => return .col (← nat)
  | 3 => return .sorted (← nat)
  | 4 => return .trueRefl
  | _ => return .factRef (← nat)

inductive Rule
  | hyp
  | refl
  | symm
  | trans (mid : Nat)
  | congr
  | refute
  | apply (thmId : Nat) (args : Array Nat)
  | unfoldRow (col idx : Nat)
  | call (name : String) (args : Array Arg)
deriving Inhabited

def Rule.read : RD Rule := do
  match ← nat with
  | 0 => return .hyp
  | 1 => return .refl
  | 2 => return .symm
  | 3 => return .trans (← nat)
  | 4 => return .congr
  | 5 => return .refute
  | 6 => return .apply (← nat) (← array nat)
  | 7 => return .unfoldRow (← nat) (← nat)
  | _ => return .call (← string) (← array Arg.read)

/-- A proof step (of a scalar equation). -/
structure Row where
  lhs : Nat
  rhs : Nat
  deps : Array Nat
  rule : Rule
deriving Inhabited

structure Job where
  id : Nat
  vars : Array Nat
  hyps : Array Nat
  concl : Nat
  /-- Empty for a check. Otherwise final entry proves conclusion. -/
  rows : Array Nat

structure Program where
  db : Std.HashMap Nat Row
  jobs : Array Job

def Program.read : RD Program := do
  let n ← nat
  let mut db := Std.HashMap.emptyWithCapacity n
  for _ in [:n] do
    let id ← nat
    db := db.insert id ⟨← nat, ← nat, ← array nat, ← Rule.read⟩
  let jobs ← array do
    return (⟨← nat, ← array nat, ← array nat, ← nat, ← array nat⟩ : Job)
  return ⟨db, jobs⟩

/-! ## Shared term templates

All expressions are built in one fixed context:

* variable slots, starting at bvar 1;
* delayed packed hypothesis at bvar 0 (absent in scalar terms).

The hypothesis binder is closed first, and then each job picks its
variable binders (variables not occurring in the statement default to
zero). There should not be too many variable slots since every job
builds an instantiation array.
-/

structure Ctx where
  world : ScalarWorld
  program : Program
  terms : Std.HashMap Nat Expr
  /-- Variable node ID → slot (bvar index after closing the hypothesis binder) -/
  slots : Std.HashMap Nat Nat
  defaults : Array Expr

def mkCtx (world : ScalarWorld) (program : Program) : CoreM Ctx := do
  let mut terms : Std.HashMap Nat Expr := Std.HashMap.emptyWithCapacity world.terms.size
  let mut slots := {}
  let mut defaults := #[]
  for id in world.terms do
    let node := world.info.node id
    let e ← if let .var w _ := node.tag then do
        let slot := defaults.size
        if slot ≥ 100000 then throwError "too many scalar variable slots"
        slots := slots.insert id slot
        defaults := defaults.push (mkLit w 0)
        pure (mkBVar (slot + 1))
      else pure (node.emit default world.info.col (terms[·]!))
    terms := terms.insert id e
  return { world, program, terms, slots, defaults }

namespace Ctx
variable (c : Ctx)

def term (id : Nat) : Expr := c.terms[id]!

def node (id : Nat) : Node := c.world.info.node id

def type (id : Nat) : Expr := mkBV (c.node id).tag.width

def holds (id : Nat) : Expr := mkHolds (c.term id)

def thmName (id : Nat) : Name :=
  (c.world.ns ++ `fact).appendIndexAfter id

/-! ## Steps -/

private def mkCongr (lhs rhs : Nat) : Expr :=
  let n := c.node lhs
  let lemma := match n.args.size with
    | 1 => ``cg1
    | 2 => ``cg2
    | _ => ``cg3
  let f := mkAppN (mkConst lemma) (n.args.map c.type)
  let f := mkApp2 f (c.type lhs) (n.tag.head default c.world.info.col)
  let f := mkAppN f (n.args.map c.term)
  mkAppN f ((c.node rhs).args.map c.term)

private def reflTrue :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

private def arg : Arg → Expr
  | .param n => mkRawNatLit n
  | .term t => c.term t
  | .col i => (c.world.info.col i).col
  | .sorted i => c.world.sorted[i]!
  | .factRef i => mkConst (c.thmName i)
  | .trueRefl => reflTrue

private def mkCall (name : String) (args : Array Arg) (α a b : Expr) : Expr :=
  let e := mkAppN (mkConst (.str `OAI.Tactic.RelationalAlgebra.Step name)) (args.map c.arg)
  if name == "assoc" || name == "emptyHigh" then
    mkApp4 (mkConst ``eq_of_heq [Level.one]) α a b e
  else
    e

private def step (hyps : Std.HashMap Nat Expr) (r : Row) (deps : Array Fact) : Fact :=
  let a := c.term r.lhs
  let b := c.term r.rhs
  let α := c.type r.lhs
  let prop := mkApp3 (mkConst ``Eq [Level.one]) α a b
  let applyRule := fun rule => Fact.apply prop rule deps
  match r.rule with
  | .hyp =>
    match hyps[r.lhs]? with
    | some h => ⟨prop, .nil, h⟩
    | none => Fact.hyp r.lhs prop
  | .refl => ⟨prop, .nil, mkApp2 (mkConst ``Eq.refl [Level.one]) α a⟩
  | .symm =>
    applyRule (mkApp3 (mkConst ``Eq.symm [Level.one]) α b a)
  | .trans mid =>
    applyRule (mkApp4 (mkConst ``Eq.trans [Level.one]) α a (c.term mid) b)
  | .congr =>
    applyRule (c.mkCongr r.lhs r.rhs)
  | .refute =>
    Fact.refute prop r.lhs a deps[0]!
  | .apply id xs =>
    applyRule (mkAppN (mkConst (c.thmName id)) (xs.map c.term))
  | .unfoldRow col idx =>
    applyRule (mkApp c.world.unfolds[col]! (c.term idx))
  | .call name args =>
    applyRule (c.mkCall name args α a b)

/-! ## Job closure -/

/-- Projections from the right-spine conjunction (bvar 0 applied to True.intro). -/
private def projections (job : Job) : Std.HashMap Nat Expr := Id.run do
  let mut out := {}
  let mut pack := mkApp (mkBVar 0) (mkConst ``True.intro)
  for h in job.hyps do
    out := out.insert h (.proj ``And 0 pack)
    pack := .proj ``And 1 pack
  return out

private def body (job : Job) : Expr := Id.run do
  let hyps := projections job
  let mut facts := Std.HashMap.emptyWithCapacity job.rows.size
  for id in job.rows do
    let r := c.program.db[id]!
    let v := c.step hyps r (r.deps.map (facts[·]!))
    facts := facts.insert id v
  return facts[job.rows.back!]!.proof

structure Spine where
  stmt : Expr
  pack : Expr
  curry : Expr

/-- Curried proposition, conjunction of hypotheses, combinator to
transform a proof from the conjunction into a curried proof. -/
private def spine (job : Job) : Spine :=
  let concl := c.holds job.concl
  let nil := ⟨concl, trueExpr, mkApp (mkConst ``curryNil) concl⟩
  job.hyps.foldr (fun id s =>
    let h := c.holds id
    { stmt := mkImpType h s.stmt
      pack := mkAndType h s.pack
      curry := mkApp5 (mkConst ``curryCons) concl h s.stmt s.pack s.curry }) nil

private def substVars (job : Job) : Array Expr := Id.run do
  let mut subst := c.defaults
  for i in [:job.vars.size] do
    let slot := c.slots[job.vars[i]!]!
    subst := subst.set! slot (mkBVar (job.vars.size - i - 1))
  return subst

private def varInfo (id : Nat) : Nat × Nat :=
  match (c.node id).tag with
  | .var w i => (w, i)
  | _ => panic! "expected scalar variable"

/-- Prove via packed hypotheses, then discharge and curry:

    (fun pf : (True → Pack) → C => curry (discharge Pack C pf))
      (fun hyps : True → Pack => ...)

The extra True argument and the pf binder ensure all scalar terms (in
Pack and C, curry and proof body) occur at the same binder depth +1.
This helps expression sharing during kernel checking. -/
private def prove (job : Job) (s : Spine) : Expr :=
  let d := mkForall `triv .default trueExpr s.pack
  let pf := mkLambda `hyps .default d (c.body job)
  let concl := c.holds job.concl
  let type := mkForall `hyps .default d concl
  let k := mkApp s.curry (mkApp3 (mkConst ``discharge) s.pack concl (mkBVar 0))
  mkApp (mkLambda `pf .default type k) pf

def emitJob (job : Job) : CoreM TheoremRef := do
  if job.vars.size > 100000 then throwError "too many scalar job variables"
  let name := c.thmName job.id
  let subst := c.substVars job
  let s := c.spine job
  -- In the spine the pack bvar 0 is unused; remove it there.
  let stmt := (s.stmt.lowerLooseBVars 1 1).instantiate subst
  let type := job.vars.foldr (fun x => mkForall `v .default (c.type x)) stmt
  let proof :=
    if job.rows.isEmpty then
      c.world.checks[job.id]!
    else
      let pf := (c.prove job s).instantiate subst
      job.vars.foldr (fun x => mkLambda `v .default (c.type x)) pf
  let (type, proof) := ShareCommon.shareCommon' (type, proof)
  discard <| addTheorem name type proof
  return { name, vars := job.vars.map c.varInfo }

def run : CoreM Export := do
  let info := c.world.info
  let mut thms := info.thms
  for job in c.program.jobs do
    let ref ← c.emitJob job
    thms := thms.insert job.id ref
  return { info with thms }

end Ctx
end
end Render

/-- Read scalar proof bytecode; when run, emit declarations and return
metadata extended with the emitted theorem references. -/
meta def render : RD (ScalarWorld → CoreM Export) := do
  let program ← Render.Program.read
  return fun world => do
    let ctx ← Render.mkCtx world program
    ctx.run

end OAI.Tactic.RelationalAlgebra.Compiler
