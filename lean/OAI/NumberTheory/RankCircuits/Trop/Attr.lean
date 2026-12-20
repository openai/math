module

public meta import Lean.Meta.Basic
public meta import Lean.Util.FindLevelMVar
public meta import Lean.Meta.SynthInstance

public meta section

namespace OAI.NumberTheory.RankCircuits.Tropic

open Lean Meta

/-- `@[trop_unfold]` allows `trop` to unfold a definition at head position
during parsing of propositions or field terms. -/
syntax (name := _root_.trop_unfold) "trop_unfold" : attr

/-- `@[trop_trigger f]` on a lemma allows the `trop` tactic to use instances
of that lemma when parsing propositions or field terms headed by `f`.
Triggered on the first occurrence of `f` in the conclusion (or, if absent,
in a binder). Forward instantiation; premises are allowed. -/
syntax (name := _root_.trop_trigger) "trop_trigger " ident : attr

initialize orderUnfold : TagAttribute ←
  registerTagAttribute `trop_order_unfold "unfold order on this type when parsing in trop"

initialize unfolds : SimpleScopedEnvExtension Name NameSet ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun s n => s.insert n }

initialize triggers : SimpleScopedEnvExtension (Name × Name) (NameMap (Array Name)) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun s (f,n) => s.insert f (((s.find? f).getD #[]).push n) }

initialize registerBuiltinAttribute {
  name := `trop_unfold
  descr := "unfold during trop parsing"
  add := fun n _ k => unfolds.add n k }

private def pattern? (f : Name) (args : Array Expr) (body : Expr) : MetaM (Option Expr) := do
  let test (e : Expr) := e.isAppOf f && !e.hasLooseBVars
  if let some e := body.find? test then return some e
  for arg in args do
    if let some e := (← inferType arg).find? test then return some e
  return none

initialize registerBuiltinAttribute {
  name := `trop_trigger
  descr := "trop rule triggered by a head constant"
  add := fun n stx k => do
    let f ← resolveGlobalConstNoOverload stx[1]
    MetaM.run' do
      let ty := (← getConstInfo n).type
      unless ← isProp ty do throwError "expected a lemma"
      let (args,_,body) ← forallMetaTelescope ty
      unless (← pattern? f args body).isSome do
        throwError "trop: couldn't find pattern with head {f} in type"
    triggers.add (f,n) k }

/-- Try triggering one rule. Return a lemma specialized at a prefix of
its arguments, and the (defeq) instantiated pattern if closed
(otherwise the trigger expression itself). -/
def trigger? (e : Expr) (f rule : Name) : MetaM (Option (Expr × Expr)) := do
  let old ← getMCtx
  withNewMCtxDepth <| withTransparency .instances do
    unless (← getEnv).contains rule do return none
    let lemmaExpr ← mkConstWithFreshMVarLevels rule
    let (args,infos,body) ← forallMetaTelescope (← inferType lemmaExpr)
    let some pat ← pattern? f args body | return none
    unless e.getAppNumArgs == pat.getAppNumArgs do return none
    unless ← isDefEq (← inferType pat) (← inferType e) do return none
    unless ← isDefEq pat e do return none
    for x in args, bi in infos do
      if bi.isInstImplicit && !(← x.mvarId!.isAssigned) then
        let ty ← instantiateMVars (← inferType x)
        if !ty.hasExprMVar then
          if let .some v ← trySynthInstance ty then
            discard <| isDefEq x v
    let mut proof := lemmaExpr
    for x in args do
      let v ← instantiateMVars x
      if v.hasExprMVar then break
      proof := mkApp proof v
    proof ← instantiateMVars proof
    if (proof.findLevelMVar? fun u => (old.findLevelDecl? u).isNone).isSome then return none
    let pat ← instantiateMVars pat
    return some (proof, if pat.hasMVar then e else pat)

end OAI.NumberTheory.RankCircuits.Tropic
