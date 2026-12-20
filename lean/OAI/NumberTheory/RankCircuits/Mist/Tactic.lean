module
public meta import OAI.NumberTheory.RankCircuits.Mist.Parser
public meta import OAI.NumberTheory.RankCircuits.Mist.Search
public meta import Lean.Elab.ConfigEval
public meta import Lean.Elab.Tactic.ElabTerm

public section
namespace OAI.NumberTheory.RankCircuits.Mist

open Lean Meta Elab Tactic

/-- Exact multiplication and inequality reasoning on real numbers.
`mist`, `mist [facts]`, `mist only [facts]`. -/
syntax (name := mistTac) &"mist" Lean.Parser.Tactic.optConfig
  (ppSpace &"only")? (" [" term,* "]")?
  (ppSpace &"unfold" " [" ident,* "]")? : tactic

meta section

private structure Config extends parse : Parser.Config where
  check : Bool := false

private declare_config_elab evalConfig Config

private def doneExpr (x : Expr) : MetaM Expr := do
  let x ← instantiateMVars x
  if x.hasExprMVar then throwError "mist: unresolved metavariables in {x}"
  return x

private def proveCore (ctx : Parser.Ctx) (auto : Bool) (args : Array Expr) (goal : Expr) :
    MetaM Expr := do
  unless ← isProp goal do throwError "mist: goal not a proposition"
  let mut facts := #[]
  let mut hints := #[]
  for x in args do
    let x ← doneExpr x
    let p ← doneExpr (← inferType x)
    if ← isProp p then facts := facts.push (p,x) else hints := hints.push x
  if auto then
    for h in ← getLCtx do
      if !h.isImplementationDetail then
        let p ← instantiateMVars h.type
        if !p.hasExprMVar && (← isProp p) then
          facts := facts.push (p,h.toExpr)

  let neg := mkFVar (← mkFreshFVarId)
  let pb ← Parser.run ctx goal neg facts hints
  let some refutation ← Search.run pb | throwError "mist: failed"
  let h := mkLambda `h .default (mkNot goal) (refutation.abstract #[neg])
  doneExpr (mkApp2 (mkConst ``Classical.byContradiction) goal h)

@[tactic mistTac]
def evalMist : Tactic := fun stx => withMainContext do
  let `(tactic| mist $cfg:optConfig $[only%$tok]? $[[$xs,*]]? $[unfold [$ns,*]]?) := stx
    | throwUnsupportedSyntax
  let c ← evalConfig cfg
  let xs ← (xs.map (·.getElems) |>.getD #[]).mapM fun x => elabTerm x none
  let mut unfolds : NameSet := {}
  for n in (ns.map (·.getElems) |>.getD #[]) do
    unfolds := unfolds.insert (← realizeGlobalConstNoOverloadWithInfo n)
  let g ← getMainGoal
  g.checkNotAssigned `mist
  let p ← doneExpr (← g.getType)
  let h ← withNewMCtxDepth (proveCore ⟨c.parse, unfolds⟩ tok.isNone xs p)
  let m ← getMCtx
  if (h.findLevelMVar? fun u => (m.findLevelDecl? u).isNone).isSome then
    throwError "mist: unresolved level metavariables"
  if c.check then Meta.check h
  g.assign h
  replaceMainGoal []

end
end OAI.NumberTheory.RankCircuits.Mist
