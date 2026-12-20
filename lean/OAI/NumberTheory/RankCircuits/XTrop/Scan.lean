module

public meta import OAI.NumberTheory.RankCircuits.Trop.Parse
public meta import OAI.NumberTheory.RankCircuits.Cash.Frontend
public meta import OAI.NumberTheory.RankCircuits.XTrop.Adapter
public meta import OAI.NumberTheory.RankCircuits.XTrop.Label

/-!
Expression parser for xtrop; here, basic operations.

Parts of the parser are unchanged from Trop/Parse. This choice is to
let us have an extended parser for combining with Cash, without
perturbing a stable tactic high in the dependency graph.
-/

public meta section
set_option autoImplicit true

namespace OAI.NumberTheory.RankCircuits.Tropic.X

open Lean Meta

structure Config extends parsing : Parse.Config where
  cash : Bool := false
  grids : Bool := true
  integers : Bool := false
  tier : Option Nat := none
  effort : Nat := 300000
  pairs : Nat := 600
  powLimit : Nat := 6
  check : Bool := false

structure Hook extends Parse.Hook where
  setup : FieldCtx → Label.Setup := Label.Setup.std
  seed : Expr → MetaM (Label.Seed Expr) := fun _ => pure {}

namespace Scan

structure Flags extends Config where
  toUnfold : NameSet := {}

private def explicit? (flags : Flags) (e : Expr) : MetaM (Option Expr) := do
  if flags.toUnfold.isEmpty then return none
  match e.getAppFn with
  | .const n _ =>
    if flags.toUnfold.contains n then withTransparency .all (delta? e)
    else return none
  | .fvar id =>
    if flags.toUnfold.contains id.name then
      if let some v := (← id.getDecl).value? then
        let v ← instantiateMVars v
        if !v.hasExprMVar then return some (mkAppN v e.getAppArgs)
    return none
  | _ => return none

def step? (flags : Flags) (e : Expr) : MetaM (Option Expr) := do
  let t := e.cleanupAnnotations
  if t != e then return some t
  if let some t ← Parse.step? flags.parsing e then return some t
  explicit? flags e

def form (e : Expr) : MetaM Parse.Form := do
  if let .forallE _ p q _ := e then
    if !q.hasLooseBVars && (← isProp p) then return .imp p q
    return .atom
  return match_expr e with
    | Not p => .un p
    | And p q => .and p q
    | Or p q => .or p q
    | Iff p q => .iff p q
    | True => .tt
    | False => .ff
    | Eq k x y => .eq k x y
    | LE.le k _ x y => .order k false false ``Op.le x y
    | LT.lt k _ x y => .order k true false ``Op.lt x y
    | GE.ge k _ x y => .order k false true ``Op.ge x y
    | GT.gt k _ x y => .order k true true ``Op.gt x y
    | Growth.Grow k _ _ g x y => .cmp k g x y
    | _ => .atom

private def field? (cfg : Flags) (k : Expr) : MetaM (Option FieldCtx) := do
  if cfg.cash then
    if let some l ← Cash.preferred? k then
      if let some f ← Parse.field? l then return some f
  Parse.field? k

/-- Guess the carrier from goals/hypotheses in order. -/
partial def inferField? (cfg : Flags) (hintTypes : Array Expr) (props : List Expr) : MetaM (Option FieldCtx) := do
  for k in hintTypes do
    if let some f ← field? cfg k then return some f
  if let some f ← go props {} {} then return some f
  if cfg.cash then Parse.field? (mkConst ``Rat) else return none
where
  go (props : List Expr) (seen tried : Std.HashSet Expr) : MetaM (Option FieldCtx) := do
    Lean.Core.checkSystem "xtrop"
    let e::rest := props | return none
    if seen.contains e then return ← go rest seen tried
    let seen := seen.insert e
    if let some e' ← step? cfg e then return ← go (e'::rest) seen tried
    match ← form e with
    | .un p => go (p::rest) seen tried
    | .and p q | .or p q | .iff p q => go (p::q::rest) seen tried
    | .imp p q => go (q::p::rest) seen tried
    | .eq k .. | .order k .. | .cmp k .. =>
      if !tried.contains k then
        if let some f ← field? cfg k then return some f
      go rest seen (tried.insert k)
    | _ => go rest seen tried

structure Context where
  f : FieldCtx
  flags : Flags
  hook : Hook

def Context.setup (ctx : Context) := ctx.hook.setup ctx.f

def Context.base (ctx : Context) : Cash.Base :=
  ⟨ctx.f.u,ctx.f.type,ctx.f.fn ``NF.setup⟩

inductive Pending where
  | trigger (e : Expr) (f : Name) (ns : Array Name)
  | rule (e : Expr) (rules : List Cash.Rule)

structure State where
  dag : Dag.State
  chain : NatChain.Calls := {}
  parsed : Std.HashMap Expr Lit := {}
  known : Std.HashMap Expr Var := {}
  atoms : Std.HashMap Expr Var := {}
  checks : Std.HashMap (Expr × Expr) Bool := {}
  labels : Label.Data := {}
  lifts : Std.HashMap Expr (Option Adapter) := {}
  extra : Std.HashMap Nat Dag.Recipe := {}
  pending : Array Pending := #[]

abbrev M := ReaderT Context (StateRefT State Canon.M)

def dag (t : Dag.M α) : M α :=
  modifyGet fun s =>
    let (x,d) := t.run s.dag
    (x,{ s with dag := d })

def input (t : Input.M α) : M α := dag (Dag.input t)

def checkEq (x y : Expr) (mode : TransparencyMode := .instances) : M Bool := do
  if x == y then return true
  -- cache used with one mode per task
  if let some b := (← get).checks[(x,y)]? then return b
  let b ← withTransparency mode (isDefEq x y)
  modify fun s => { s with checks := s.checks.insert (x,y) b }
  return b

def fn (n : Name) : M Expr := return (← read).f.fn n

def checkK (x : Expr) : M Bool := do checkEq x (← read).f.type

def pend (e : Expr) : M Unit := do
  if (← read).flags.triggers then
    if let some f := e.getAppFn.constName? then
      if let some ns := (triggers.getState (← getEnv)).find? f then
        modify fun s => { s with pending := s.pending.push (.trigger e f ns) }

def canonical (e : Expr) (isProp := false) : M Expr := do
  let c := (← read).flags
  if (if isProp then c.canonProp else c.canon) then
    liftM <| Canon.canon c.zetaDelta isProp c.canonDepth e
  else return e

def depthConfig : M Parse.Config := return (← read).flags.parsing

def adapter (X : Expr) : M (Option Adapter) := do
  if !(← read).flags.cash then return none
  if let some r := (← get).lifts[X]? then return r
  let r ← adapter? (← read).f X
  modify fun s => { s with lifts := s.lifts.insert X r }
  return r

def labels (f : Label.Data → Label.Data) : M Unit :=
  modify fun s => { s with labels := f s.labels }

end Scan
end OAI.NumberTheory.RankCircuits.Tropic.X
