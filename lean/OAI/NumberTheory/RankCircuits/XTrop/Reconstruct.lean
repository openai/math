module
public meta import OAI.NumberTheory.RankCircuits.Trop.Cdcl

/-!
Proof reconstruction from CDCL, based on `Tropic.Cdcl`, with extra
abstraction for term sharing. Aim that a recursively reused subproof
isn't nested under lambdas in the caller. That way, after abstracting
more variables (like theorem arguments), the subproof has the same
offset at all uses.
-/

public meta section

set_option autoImplicit true

namespace OAI.NumberTheory.RankCircuits.Tropic.X.Reconstruct

open Lean Cdcl

private def clauseType (s : State) (c : Clause) : Expr :=
  let arr a := mkForall `_ .default (s.prop a)
  if c.oriented then c.prem.pop.foldr arr (s.prop c.prem.back!.flip)
  else c.prem.foldr arr (mkConst ``False)

/-- Apply a clause when all its premises are proven. -/
private def clash (c : Clause) (pr : Expr) (ps : Array Expr) : Expr :=
  if c.oriented then
    let r := mkAppN pr ps.pop
    if c.prem.back!.neg then mkApp ps.back! r else mkApp r ps.back!
  else mkAppN pr ps

/-- Apply a clause when all premises except `l.flip` are proven (dummy
arguments for that premise). For contraposition, generate a little lemma
so that premise proofs are not nested under abstractions. -/
private def one (s : State) (c : Clause) (pr : Expr) (l : Lit) (ps : Array Expr) :
    Expr := Id.run do
  let skip := l.flip
  if c.oriented && c.prem.back! == skip && !(c.prem.pop.contains skip) then
    return mkAppN pr ps.pop
  let arity := c.prem.foldl (fun n a => if a == skip then n else n+1) 0
  let mut args := #[]
  let mut types := #[]
  let mut kept := #[]
  for a in c.prem, p in ps do
    if a == skip then
      args := args.push (mkBVar 0)
    else
      args := args.push (mkBVar (arity-kept.size))
      kept := kept.push p
      types := types.push (s.prop a)
  let mut body := lam #[s.prop skip] (clash c (mkBVar (arity+1)) args)
  if !l.neg then
    body := mkApp2 (mkConst ``Classical.byContradiction) (s.prop l) body
  let th := lam #[clauseType s c] (lam types body)
  return mkAppN (mkApp th pr) kept

private inductive Need where
  | clause (i : Nat)
  | root (l : Lit)
deriving BEq, Hashable

private abbrev M := StateT (Std.HashMap Need Expr) Builder


private structure Deps where
  vars : Std.HashMap Need Expr := {}
  names : Array Expr := #[]
  types : Array Expr := #[]
  args : Array Expr := #[]

private def takeDep (s : State) (call : Need → M Expr) (what : Need) :
    StateT Deps M Expr := do
  if let some x := (← get).vars[what]? then return x
  let ty ← match what with
  | .clause id =>
    let c := s.clauses[id]!
    if let .givenClause p := c.just then return p
    pure (clauseType s c)
  | .root l => pure (s.prop l)
  let p ← liftM (call what)
  let x := mkFVar (← mkFreshFVarId)
  modify fun d =>
    ⟨d.vars.insert what x, d.names.push x, d.types.push ty, d.args.push p⟩
  return x

private def close (body : Expr) (d : Deps) : Expr :=
  mkAppN (lam d.types (body.abstract d.names)) d.args

private def derive [Monad m] (s : State) (need : Need → m Expr) (id : Nat)
    (goal : Option Lit) (ctx : Std.HashMap Lit Expr) : m Expr := do
  let pr ← need (.clause id)
  let c := s.clauses[id]!
  let ps ← c.prem.mapM fun a => do
    if some a.flip == goal then return default
    if let some p := ctx[a]? then return p
    need (.root a)
  return match goal with
  | some l => one s c pr l ps
  | none => clash c pr ps

private def rup [Monad m] (s : State) (need : Need → m Expr)
    (prem : Array Lit) (chain : Array (Lit × Nat)) (conflict : Nat) : m Expr := do
  let mut ctx : Std.HashMap Lit Expr := {}
  for a in prem, i in [:prem.size] do
    ctx := ctx.insert a (mkBVar (prem.size-1-i))
  for (l,reason) in chain do
    ctx := ctx.insert l (← derive s need reason (some l) ctx)
  return lam (prem.map s.prop) (← derive s need conflict none ctx)

private partial def prove (s : State) (depth : Nat) (what : Need) : M Expr := do
  if let some p := (← get)[what]? then return p
  if depth > 512 then throwError "xtrop: proof too deep"
  let call := prove s (depth+1)
  let p ← match what with
  | .root l =>
    derive s call (s.assigned l).reason.get! (some l) {}
  | .clause id =>
    let c := s.clauses[id]!
    match c.just with
    | .givenClause p => pure p
    | .theory make => liftM make
    | .rup chain conflict =>
      if c.prem.isEmpty then rup s call c.prem chain conflict
      else
        let (p,d) ← (rup s (takeDep s call) c.prem chain conflict).run {}
        pure (close p d)
  modify fun cache => cache.insert what p
  return p

def run (s : State) (f : FieldCtx) (id : Nat) : CoreM Expr :=
  Builder.run f <| (prove s 0 (.clause id)).run' {}

end OAI.NumberTheory.RankCircuits.Tropic.X.Reconstruct
