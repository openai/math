module

public import OAI.NumberTheory.RankCircuits.Trop.Basic
public meta import OAI.NumberTheory.RankCircuits.Trop.Attr
public meta import OAI.NumberTheory.RankCircuits.Trop.Parse
public meta import OAI.NumberTheory.RankCircuits.Trop.Search
public import OAI.NumberTheory.RankCircuits.Trop.Expand
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Elab.ConfigEval

namespace OAI.NumberTheory.RankCircuits.Tropic

open Lean Meta Elab Tactic

public section

syntax (name := tropTac) "trop" Lean.Parser.Tactic.optConfig
  (ppSpace &"over" ppSpace term:max)? (ppSpace &"only")? (" [" term,* "]")? : tactic

end

meta section

public structure Config extends Parse.Config where
  ring : Bool := false
  powLimit : Nat := 6
  ringSteps : Nat := 500
  -- Optional extra sanity check on proof generation (not needed for
  -- soundness: like other tactic proofs these go through the kernel).
  check : Bool := false

private declare_config_elab elabConfig Config

private def ensure (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasExprMVar then throwError "trop: got metavariables in {e}"
  return e

private def solve (hook : Parse.Hook) (cfg : Config) (auto : Bool) (goal : Expr) (type? : Option Expr)
    (args : Array Expr) : MetaM Expr := do
  unless ← isProp goal do throwError "trop: expected proposition"
  let mut facts := #[]
  let mut hints := #[]
  let mut firstHintType := none
  for a in args do
    let a ← ensure (← hook.arg (← ensure a))
    let k ← ensure (← inferType a)
    if ← isProp k then facts := facts.push (k,a)
    else
      hints := hints.push a
      if firstHintType.isNone then firstHintType := some k
  if auto then
    for d in ← getLCtx do
      if !d.isImplementationDetail then
        let t ← instantiateMVars d.type
        if !t.hasExprMVar && (← isProp t) then
          facts := facts.push (t,d.toExpr)
  let f? ← if let some k := type? <|> firstHintType then
      Parse.field? (← ensure k)
    else Parse.inferField? cfg.toConfig (goal :: facts.toList.map Prod.fst)
  let some f := f? | throwError "trop: could not infer a linearly ordered field; try `over K`"
  let neg := mkFVar (← mkFreshFVarId)
  let cutoff := if cfg.ring then min cfg.powLimit 64 else 0
  let s ← Parse.run ⟨f,cfg.toConfig,hook⟩ cutoff goal neg facts hints
  let p := if cfg.ring then Expand.expand s cfg.ringSteps else s.p
  let some pr ← refute p | throwError "trop: failed to find contradiction"
  let proof := lam #[mkNot goal] (pr.abstract #[neg])
  ensure (mkApp2 (mkConst ``Classical.byContradiction) goal proof)

public def proveMeta (hook : Parse.Hook) (config : Config) (auto : Bool) (goal : Expr)
    (k : Option Expr) (args : Array Expr) : MetaM Expr := do
  let goal ← ensure goal
  let proof ← withNewMCtxDepth (solve hook config auto goal k args)
  let mctx ← getMCtx
  if (proof.findLevelMVar? fun u => (mctx.findLevelDecl? u).isNone).isSome then
    throwError "trop: unresolved level metavariables"
  if config.check then
    Meta.check proof
    unless ← isDefEq (← inferType proof) goal do throwError "trop: invalid proof type"
  return proof

public def evalTropWith (hook : Parse.Hook) : Tactic := fun stx => withMainContext do
  let `(tactic| trop $cfg:optConfig $[over $k]? $[only%$onlyTk]? $[[$args,*]]?) := stx
    | throwUnsupportedSyntax
  let config ← elabConfig cfg
  let g ← getMainGoal
  let k ← k.mapM (fun t => Term.withSynthesize (Term.elabType t))
  let args ← (args.map (·.getElems) |>.getD #[]).mapM (fun t => elabTerm t none)
  g.checkNotAssigned `trop
  let proof ← proveMeta hook config onlyTk.isNone (← g.getType) k args
  g.assign proof
  replaceMainGoal []

@[tactic tropTac]
public def evalTrop : Tactic := evalTropWith {}

end

end OAI.NumberTheory.RankCircuits.Tropic
