module

public meta import Lean.Meta.WHNF

namespace OAI

/-!
# Attributes for the jet smoothness tactic

See `OAI.Yamabe.Manifolds.Jet.Basic` for documentation. This file is independent of
the geometric definitions; in particular, it need not change as
the tactic evolves.
-/

public meta section

namespace Yamabe.Manifolds.Jet
open Lean Meta

/-- Marks a predicate supported by the jet tactic. -/
syntax (name := _root_.jet_goal) &"jet_goal" ppSpace ident (ppSpace num)? : attr
/-- Marks a definitional wrapper of a jet predicate. -/
syntax (name := _root_.jet_abbrev) &"jet_abbrev" : attr
/-- Adds a rule to the jet tactic. -/
syntax (name := _root_.jet) &"jet" (ppSpace prio)? : attr
/-- A rule to split at a function composition. -/
syntax (name := _root_.jet_split) &"jet_split" ppSpace ident ppSpace ident (ppSpace num)? : attr

structure GoalSpec where
  fnIdx : Nat
  arity : Nat
  deriving Inhabited

/-- Discrimination key used for retrieval of jet rules.
Rigid head uses the full name; generic pattern uses `none`. -/
structure Key where
  pred : Name
  head? : Option Name := none
  arity : Nat := 0
  deriving Inhabited, BEq, Hashable

structure Rule where
  name : Name
  key : Key
  priority : Nat
  deriving Inhabited

structure SplitRule where
  name : Name
  pred : Name
  innerIdx : Nat
  outerIdx : Nat
  outerPrefix : Nat
  deriving Inhabited

inductive Entry where
  | goal (pred : Name) (s : GoalSpec)
  | wrapper (pred : Name)
  | rule (r : Rule)
  | split (r : SplitRule)
  deriving Inhabited

def Entry.name : Entry → Name
  | .goal n _ => n
  | .wrapper n => n
  | .rule r => r.name
  | .split r => r.name

structure Data where
  goals : NameMap GoalSpec := {}
  wrappers : NameSet := {}
  rules : PHashMap Key (List Rule) := {}
  splits : NameMap (List SplitRule) := {}
  deriving Inhabited

initialize ext : SimpleScopedEnvExtension Entry Data ← registerSimpleScopedEnvExtension {
  initial := {}
  addEntry d e := match e with
    | .goal pred s => {d with goals := d.goals.insert pred s}
    | .wrapper pred => {d with wrappers := d.wrappers.insert pred}
    | .rule r => {d with rules := d.rules.insert r.key (r :: d.rules.findD r.key [])}
    | .split r => {d with splits := d.splits.insert r.pred (r :: d.splits.getD r.pred [])}
  exportEntry? _ e :=
    if isPrivateName e.name then ⟨none, none, some e⟩
    else .uniform (some e)
}

/-- Strip head annotations and beta/let. -/
def headNorm (e : Expr) : Expr :=
  go 500 e
where
  go : Nat → Expr → Expr
  | 0, e => e
  | n+1, e => match e.getAppFn with
    | .lam .. => if e.isApp then go n e.headBeta else e
    | .mdata _ f => go n (mkAppN f e.getAppArgs)
    | .letE _ _ v b _ => go n (mkAppN (b.instantiate1 v) e.getAppArgs)
    | _ => e

/-- Expand `[jet_abbrev]` wrappers at the head.
Does not reduce under binders. -/
def unwrap (d : Data) (e : Expr) : MetaM Expr := go 100 e
where
  go : Nat → Expr → MetaM Expr
  | 0, e => pure e
  | n+1, e => do
    let e := headNorm e
    let some c := e.getAppFn.constName? | return e
    unless d.wrappers.contains c do return e
    let info ← getConstInfo c
    unless info.hasValue do
      throwError "jet: wrapper {c} must be exposed"
    go n (mkAppN (info.value!.instantiateLevelParams info.levelParams e.getAppFn.constLevels!) e.getAppArgs)

/-- Compute the conclusion and binder names. -/
def conclusion (d : Data) (ty : Expr) : MetaM (Expr × Array Name) :=
  go 1024 ty #[]
where
  go : Nat → Expr → Array Name → MetaM (Expr × Array Name)
  | 0, ty, ns => pure (ty,ns)
  | n+1, ty, ns => do
    match ← unwrap d ty with
    | .forallE k _ body _ => go n body (ns.push k)
    | ty' => return (ty',ns)

/-- Body of the focused function in η-long form to `arity`. -/
def etaBody (fn : Expr) (arity : Nat) : Expr :=
  headNorm <| mkAppN (fn.liftLooseBVars 0 arity)
    (Array.ofFn (fun i : Fin arity => .bvar (arity-1-i.val)))

def goal? (d : Data) (ty : Expr) : Option (Name × GoalSpec × Expr) := do
  let c ← ty.getAppFn.constName?
  let spec ← d.goals.get? c
  if spec.fnIdx < ty.getAppNumArgs then
    return (c, spec, ty.getArg! spec.fnIdx)
  else none

def key (pred : Name) (body : Expr) : Key :=
  match body.getAppFn with
  | .const name _ => ⟨pred, some name, body.getAppNumArgs⟩
  | _ => { pred }

private def binderIdx (names : Array Name) (nm : Name) : MetaM Nat := do
  let some i := names.findIdx? fun n => n.eraseMacroScopes == nm.eraseMacroScopes
    | throwError "jet: binder {nm} not found"
  return i

private def forDecl (name : Name) (kind : AttributeKind)
    (mk : Data → Expr → Array Name → MetaM Entry) : CoreM Unit :=
  MetaM.run' <| withExporting (isExporting := kind != .local && !isPrivateName name) do
    let info ← getConstInfo name
    let d := ext.getState (← getEnv)
    let (ty, names) ← conclusion d info.type
    ext.add (← mk d ty names) kind

initialize registerBuiltinAttribute {
  name := `jet_goal
  descr := "Marks a predicate supported by the jet tactic"
  applicationTime := .afterCompilation
  add name stx kind :=
    forDecl name kind fun _ _ names => do
      let `(attr| jet_goal $fn:ident $[$a:num]?) := stx | throwError "jet: unexpected syntax"
      return .goal name ⟨← binderIdx names fn.getId, a.map TSyntax.getNat |>.getD 1⟩
}

initialize registerBuiltinAttribute {
  name := `jet_abbrev
  descr := "Marks a definitional wrapper of a jet predicate"
  applicationTime := .afterCompilation
  add name _ kind := ext.add (.wrapper name) kind
}

initialize registerBuiltinAttribute {
  name := `jet
  descr := "Adds a rule to the jet tactic"
  applicationTime := .afterCompilation
  add name stx kind := do
    let priority ← getAttrParamOptPrio stx[1]
    forDecl name kind fun d ty _ => do
      let some (pred, spec, fn) := goal? d ty
        | throwError "jet: expected conclusion to be a [jet_goal] predicate"
      return .rule ⟨name, key pred (etaBody fn spec.arity), priority⟩
}

initialize registerBuiltinAttribute {
  name := `jet_split
  descr := "A jet rule to split at a function composition"
  applicationTime := .afterCompilation
  add name stx kind :=
    forDecl name kind fun d ty names => do
      let `(attr| jet_split $g:ident $h:ident $[$a:num]?) := stx | throwError "jet: unexpected syntax"
      let some (pred,_,_) := goal? d ty
        | throwError "jet: expected conclusion to be a [jet_goal] predicate"
      return .split ⟨name, pred,
        ← binderIdx names g.getId, ← binderIdx names h.getId,
        a.map TSyntax.getNat |>.getD 0⟩
}

end Yamabe.Manifolds.Jet

end

end OAI
