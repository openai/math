module
public meta import Lean.Meta.SynthInstance
public meta import Lean.Util.FindLevelMVar

/-! Instantiating trigger lemmas for mist. -/

public meta section

namespace OAI.NumberTheory.RankCircuits.Mist

open Lean Meta

initialize registerTraceClass `mist
initialize registerTraceClass `mist.steps
initialize registerTraceClass `mist.rule

namespace Trigger

/-- Lemma instantiated on real **atom** matching LHS (default) or RHS of first comparison. -/
syntax (name := _root_.mist_rule) "mist_rule" (ppSpace (&"lhs" <|> &"rhs"))? : attr

structure Entry where
  head : Name
  arity : Nat
  tail : Option Name
  name : Name
  rhs : Bool
  deriving Inhabited

initialize ext : SimpleScopedEnvExtension Entry (NameMap (Array Entry)) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun s t => s.insert t.head (((s.find? t.head).getD #[]).push t) }

private partial def telescope (ty : Expr) (acc : Array (Expr × BinderInfo) := #[]) :
    MetaM (Array (Expr × BinderInfo) × Expr) := do
  let .forallE _ d b bi := ty.consumeMData | return (acc,ty)
  if !bi.isInstImplicit && !b.hasLooseBVars && (← isProp d) then return (acc,ty)
  let u ← mkFreshExprMVar d
  telescope (b.instantiate1 u) (acc.push (u,bi))

private partial def pattern? (p : Expr) (rhs : Bool) : Option Expr :=
  let recu t := pattern? t rhs
  let p := p.consumeMData
  match p with
  | .forallE _ d b _ => recu d <|> (if b.hasLooseBVars then none else recu b)
  | _ =>
    match_expr p with
    | And a b => recu a <|> recu b
    | Or a b => recu a <|> recu b
    | Not a => recu a
    | Iff a b => recu a <|> recu b
    | _ =>
      if [``Eq,``Ne,``LE.le,``LT.lt,``GE.ge,``GT.gt].contains (p.getAppFn.constName?.getD default) then
        some (if rhs then p.appArg! else p.appFn!.appArg!)
      else none

initialize registerBuiltinAttribute {
  name := `mist_rule
  descr := "trigger lemma for mist"
  add := fun n stx k => do
    let rhs := (stx.find? (fun x => x.isAtom && x.getAtomVal == "rhs")).isSome
    let e ← MetaM.run' do
      let ty := (← getConstInfo n).type
      unless ← isProp ty do throwError "mist_rule: expected a theorem"
      let (_,p) ← telescope ty
      let some pat := pattern? p rhs | throwError "mist_rule: no comparison"
      let pat := pat.headBeta
      let some head := pat.getAppFn.constName? | throwError "mist_rule: expected const head"
      let tail := if pat.isApp then pat.appArg!.headBeta.getAppFn.constName? else none
      return {head,arity := pat.getAppNumArgs,tail,name := n,rhs : Entry}
    ext.add e k }

def entries (x : Expr) (env : Environment) : Array Entry :=
  (x.getAppFn.constName?.bind fun n => (ext.getState env).find? n).getD #[]

/-- Match after normalizing last argument head externally. -/
def instantiate? (x : Expr) (e : Entry) : MetaM (Option (Expr × Expr)) := do
  if x.getAppNumArgs != e.arity then return none
  if let some n := e.tail then
    if x.appArg!.getAppFn.constName? != some n then return none
  trace[mist.rule] "try {e.name} on {x}"
  let mctx ← getMCtx
  withNewMCtxDepth <| withTransparency .instances do
    unless (← getEnv).contains e.name do return none
    let l ← mkConstWithFreshMVarLevels e.name
    let (args,p) ← telescope (← inferType l)
    let some pat := pattern? p e.rhs | return none
    let pat := pat.headBeta
    unless ← isDefEq pat.getAppFn x.getAppFn do return none
    for a in pat.getAppArgs, b in x.getAppArgs do
      unless ← isDefEq a b do return none
    for (a,bi) in args do
      if bi.isInstImplicit && !(← a.mvarId!.isAssigned) then
        let t ← instantiateMVars (← inferType a)
        if !t.hasExprMVar then
          if let .some z ← trySynthInstance t then
            discard <| isDefEq a z
    let h ← instantiateMVars (mkAppN l (args.map (·.1)))
    if h.hasExprMVar then return none
    if (h.findLevelMVar? fun u => (mctx.findLevelDecl? u).isNone).isSome then return none
    trace[mist.rule] "using {h}"
    let p ← instantiateMVars p
    if p.hasExprMVar || (p.findLevelMVar? fun u => (mctx.findLevelDecl? u).isNone).isSome then
      return none
    return some (p,h)

end Trigger
end OAI.NumberTheory.RankCircuits.Mist
