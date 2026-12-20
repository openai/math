module

public meta import OAI.NumberTheory.RankCircuits.Cash.Build

/-!
The simple `cash_rule` attribute for extending the tactic.

Keys are syntactic: head symbol of the left hand side, plus optionally
head symbol of its last argument. Matching itself is by unification at
`.instances` transparency. In particular this intentionally does not
have `simp`'s handling of definitional variants.
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.Cash

open Lean Meta

structure Rule where
  name : Name
  /-- none = rewrite; some = generate fact (false: trigger last arg; true: penultimate). -/
  fact : Option Bool
  /-- Specialize to ambient Setup before matching; for builtin rules
  with the single universe and first parameters (K)[Setup K]. -/
  atField : Bool := false
  deriving Inhabited

structure Head where
  name : Name
  arity : Nat
deriving BEq, Hashable, Inhabited

def head? (e : Expr) : Option Head := do
  return ⟨← e.getAppFn.consumeMData.constName?, e.getAppNumArgs⟩

structure Triggers where
  rw : List Rule := []
  facts : List Rule := []

abbrev RuleMap := Std.HashMap (Head × Option Head) Triggers

initialize ruleExt : SimpleScopedEnvExtension (Head × Option Head × Rule) RuleMap ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun m (h, k, r) =>
      let key := (h, k)
      let e := m.getD key {}
      if r.fact.isSome then m.insert key {e with facts := r :: e.facts}
      else m.insert key {e with rw := r :: e.rw}
  }

partial def trigger (fact : Option Bool) (type : Expr) : Option Expr := do
  match fact with
  | none => return (← type.eq?).2.1
  | some left =>
    if type.isAppOfArity ``And 2 || type.isAppOfArity ``Or 2 then
      return ← trigger fact (type.getAppArgs[0]!)
    let .app (.app _ x) y := type.consumeMData | none
    return if left then x else y

/-- A rewrite or fact-generation rule for the `cash` tactic. -/
syntax (name := «cash_rule») "cash_rule" (&"rhs")? (&"lhs")? (&"atField")? : attr

initialize registerBuiltinAttribute {
  name := `«cash_rule»
  descr := "a cash tactic rule"
  add := fun decl stx kind => MetaM.run' do
    let fact : Option Bool :=
      if stx[1].getNumArgs != 0 then some false
      else if stx[2].getNumArgs != 0 then some true else none
    let atField := stx[3].getNumArgs != 0
    let info ← getConstInfo decl
    if atField then
      let [u] := info.levelParams | throwError "cash_rule atField expects one universe"
      let l := Level.param u
      let expected := mkApp (mkConst ``Proof.Setup [l]) (.bvar 0)
      unless info.type.isForall && info.type.bindingDomain! == .sort (.succ l) &&
          info.type.bindingBody!.isForall && info.type.bindingBody!.bindingDomain! == expected do
        throwError "cash_rule atField expects K : Type u and Setup K"
    forallTelescope info.type fun _ t => do
      let some key := trigger fact t | throwError "bad cash_rule type {t}"
      let some h := head? key | throwError "cash_rule trigger needs constant head symbol"
      ruleExt.add (h, key.getAppArgs.back?.bind head?, ⟨decl, fact, atField⟩) kind
}

def triggers (e : Expr) : MetaM Triggers := do
  let some h := head? e | return {}
  let m := ruleExt.getState (← getEnv)
  let a := m.getD (h, none) {}
  if let some k := e.getAppArgs.back?.bind head? then
    if let some b := m[(h, some k)]? then
      return ⟨b.rw ++ a.rw, b.facts ++ a.facts⟩
  return a

initialize registerTraceClass `cash.rule

structure Assertion where
  type : Expr
  pf : Expr

/-- Match arguments in order via unification under the (one or two)
heads used for indexing. Compared with unifying the entire expression,
this helps avoid reductions and accidental semantic matches. -/
def matchHead (depth : Nat) (key e : Expr) : MetaM Bool :=
  match depth with
  | 0 => isDefEq key e
  | d+1 => do
    if (head? key).isNone then return ← isDefEq key e
    unless head? key == head? e do return false
    let us := key.getAppFn.consumeMData.constLevels!
    let vs := e.getAppFn.consumeMData.constLevels!
    for u in us, v in vs do
      unless ← isLevelDefEq u v do return false
    let x := key.getAppArgs
    for a in x, b in e.getAppArgs, i in [:x.size] do
      if i+1 == x.size then
        return ← matchHead d a b
      unless ← isDefEq a b do return false
    return true

def Rule.apply? (b : Base) (r : Rule) (e : Expr) : MetaM (Option Assertion) :=
  withNewMCtxDepth <| withReducibleAndInstances do
    if !(← getEnv).contains r.name then return none
    let lem ← if r.atField then pure (b.app r.name) else mkConstWithFreshMVarLevels r.name
    let (xs, bis, t) ← forallMetaTelescope (← inferType lem)
    let some key := trigger r.fact t | throwError "cash_rule trigger disappeared"
    unless ← matchHead 2 key e do
      trace[cash.rule] "no match {r.name} on {e}"
      return none
    for x in xs, bi in bis do
      if bi.isInstImplicit && !(← x.mvarId!.isAssigned) then
        let type ← instantiateMVars (← inferType x)
        let some inst ← synthInstance? type | return none
        unless ← isDefEq x inst do return none
    unless ← processPostponed false do return none
    let pf ← instantiateMVars (mkAppN lem xs)
    let type ← instantiateMVars t
    if ← hasAssignableMVar pf <||> hasAssignableMVar type then return none
    trace[cash.rule] "{r.name} on {e}"
    return some ⟨type, pf⟩
