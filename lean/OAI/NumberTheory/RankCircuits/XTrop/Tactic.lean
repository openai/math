module

public import OAI.NumberTheory.RankCircuits.Trop.Tactic
public import OAI.NumberTheory.RankCircuits.XTrop.Dependency
public import OAI.NumberTheory.RankCircuits.XTrop.Augment
public import OAI.NumberTheory.RankCircuits.XTrop.Adapter
public import OAI.NumberTheory.RankCircuits.Cash.Field
public meta import OAI.NumberTheory.RankCircuits.XTrop.Props
public meta import OAI.NumberTheory.RankCircuits.XTrop.Solve

/-!
Variant of the trop frontend (based closely on Trop/Tactic).
-/
namespace OAI.NumberTheory.RankCircuits.Tropic.X

open Lean Meta Elab Tactic

public section

syntax (name := xtropTac) &"xtrop" Lean.Parser.Tactic.optConfig
  (ppSpace &"over" ppSpace term:max)? (ppSpace &"only")? (" [" term,* "]")?
  (colGt " unfold" " [" ident,* "]")? : tactic

end

meta section

private declare_config_elab elabConfig Config

private def ensure (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasExprMVar then throwError "xtrop: got metavariables in {e}"
  return e

private def solve (hook : Hook) (cfg : Scan.Flags) (auto : Bool) (goal : Expr) (type? : Option Expr)
    (args : Array Expr) : MetaM Expr := do
  unless ← isProp goal do throwError "xtrop: expected proposition"
  let mut facts := #[]
  let mut hints := #[]
  let mut hintTypes := #[]
  for a in args do
    let a ← ensure (← hook.arg (← ensure a))
    let k ← ensure (← inferType a)
    if ← isProp k then facts := facts.push (k,a)
    else
      hints := hints.push a
      hintTypes := hintTypes.push k
  if auto then
    for d in ← getLCtx do
      if !d.isImplementationDetail then
        let t ← instantiateMVars d.type
        if !t.hasExprMVar then
          if ← isProp t then facts := facts.push (t,d.toExpr)
  let f? ← if let some k := type? then
      Parse.field? (← ensure k)
    else Scan.inferField? cfg hintTypes (goal :: facts.toList.map Prod.fst)
  let some f := f? | throwError "xtrop: could not infer a linearly ordered field; try `over K`"
  let neg := mkFVar (← mkFreshFVarId)
  let (s,hs) ← Scan.run ⟨f,cfg,hook⟩ goal neg facts hints
  let some pr ← X.refute s hs cfg.tier cfg.pairs cfg.effort
    | throwError "xtrop: failed to find contradiction"
  let pr := Lean.ShareCommon.shareCommon pr
  let proof := lam #[mkNot goal] (pr.abstract #[neg])
  unless ← processPostponed false do throwError "xtrop: unresolved universe constraints"
  ensure (mkApp2 (mkConst ``Classical.byContradiction) goal proof)

/-- Meta entry point for `xtrop`, as `trop`. Arguments should be
fully elaborated (local context also preferably metavariable-free).
Custom hooks must respect parser invariants including the chosen field.
-/
public def proveMeta (hook : Hook) (config : Config) (auto : Bool) (goal : Expr)
    (k : Option Expr) (args : Array Expr) (toUnfold : NameSet := {}) : MetaM Expr := do
  let goal ← ensure goal
  let proof ← withNewMCtxDepth (solve hook ⟨config,toUnfold⟩ auto goal k args)
  let mctx ← getMCtx
  if (proof.findLevelMVar? fun u => (mctx.findLevelDecl? u).isNone).isSome then
    throwError "xtrop: unresolved level metavariables"
  if config.check then
    Meta.check proof
    unless ← isDefEq (← inferType proof) goal do throwError "xtrop: invalid proof type"
  return proof

public def evalXTropWith (hook : Hook) : Tactic := fun stx => withMainContext do
  let `(tactic| xtrop $cfg:optConfig $[over $k]? $[only%$onlyTk]?
      $[[$args,*]]? $[unfold [$ds,*]]?) := stx
    | throwUnsupportedSyntax
  let config ← elabConfig cfg
  let g ← getMainGoal
  let k ← k.mapM (fun t => Term.withSynthesize (Term.elabType t))
  let args ← (args.map (·.getElems) |>.getD #[]).mapM (fun t => elabTerm t none)
  g.checkNotAssigned `xtrop
  let us ← Cash.resolveUnfold (ds.map (·.getElems) |>.getD #[])
  let proof ← proveMeta hook config onlyTk.isNone (← g.getType) k args us
  g.assign proof
  replaceMainGoal []

@[tactic xtropTac]
public def evalXTrop : Tactic := evalXTropWith {}

end

end OAI.NumberTheory.RankCircuits.Tropic.X
