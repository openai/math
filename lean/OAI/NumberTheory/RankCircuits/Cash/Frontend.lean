module

public import OAI.NumberTheory.RankCircuits.Cash.ParseLemmas
public meta import OAI.NumberTheory.RankCircuits.Cash.Parse

public meta section
namespace OAI.NumberTheory.RankCircuits.Cash

open Lean Meta Elab Tactic

/-- Options for `cash`. -/
structure Config extends Search.Params where
  zeta : Bool := true
  expand : Nat := 8
  checkProof : Bool := false

declare_config_elab elabConfig Config

def mkCtx? (r : Parse.Reduce) (K : Expr) : MetaM (Option Parse.Ctx) := do
  let some u ← Parse.level? K | return none
  let some field ← synthInstance? (mkApp (mkConst ``Field [u]) K) | return none
  let some order ← synthInstance? (mkApp (mkConst ``LinearOrder [u]) K) | return none
  let ctor := mkApp3 (mkConst ``Proof.Setup.mk [u]) K field order
  let ty ← whnf (← inferType ctor)
  let some h ← synthInstance? ty.bindingDomain! | return none
  return some { u, K, setup := mkApp ctor h, field, order, reduce := r }

def preferred? (X : Expr) : MetaM (Option Expr) := do
  let some u ← Parse.level? X | return none
  let some e ← synthInstance? (mkApp (mkConst ``Preferred [u]) X) | return none
  let e ← withTransparency .all (whnf e)
  if e.isAppOfArity ``Preferred.mk 2 then return some e.appArg!
  return none

def select (r : Parse.Reduce) (over : Option Expr)
    (types : Array Expr) : MetaM Parse.Ctx := do
  if let some K := over then
    let some b ← mkCtx? r K | throwError "cash: couldn't synthesize ordered field for {K}"
    return b
  let mut rejected : ExprSet := {}
  for X in types do
    if !rejected.contains X then
      if let some K ← preferred? X then
        if let some b ← mkCtx? r K then return b
      if let some b ← mkCtx? r X then return b
      rejected := rejected.insert X
  let some b ← mkCtx? r (mkConst ``Rat)
    | throwError "cash: couldn't even use ℚ as fallback field"
  return b

initialize registerTraceClass `cash.model

def ratStr (r : Rat) : String :=
  if r.num.natAbs.log2 > 256 || r.den.log2 > 256 then "[large]" else toString r

def report (b : Parse.Ctx) (s : Parse.State) (e : Search.Failure) : MetaM Expr := do
  if ← isTracingEnabledFor `cash.model then
    trace[cash.model] "pseudo-model: individual atom values at last leaf (NOT multiplicative):"
    let lp := e.leaf.lp
    let y₀ := (LP.cell lp 0).y
    for i in [:s.atoms.size] do
      let y := (LP.cell lp (Key.atom i)).y/y₀
      trace[cash.model] "{s.atoms[i]!} = {ratStr y}"
  throwError "cash failed over {b.K}{if e.outOfSplits then " (out of splits)" else ""}. \
    See cash docs for advice or set trace.cash.model."

/-- Gather inequality from each local declaration, newest first. -/
def locals (r : Parse.Reduce) : MetaM (Array Parse.Claim) := do
  let mut out := #[]
  for e in (← getLocalHyps).reverse do
    let type ← instantiateMVars (← inferType e)
    out := (← Parse.gather r type e out).1
  return out

def proveMeta (goal : Expr) (cfg : Config := {}) (extras : Array Expr := #[])
    (useHyps : Bool := true) (toUnfold : NameSet := {})
    (field? : Option Expr := none) : MetaM Expr :=
  withNewMCtxDepth do
    let r : Parse.Reduce := { zeta := cfg.zeta, expand := cfg.expand, unfold := toUnfold }
    unless ← isProp goal do throwError "cash: expected proposition"
    let neg := mkApp (mkConst ``Not) goal
    let x := Expr.fvar (← mkFreshFVarId)
    let mut cs := (← Parse.gather r neg x).1
    let mut hints := #[]
    for e in extras do
      let type ← instantiateMVars (← inferType e)
      if ← isProp type then
        cs := (← Parse.gather r type e cs).1
      else
        hints := hints.push e
    let ambient ← if useHyps then locals r else pure #[]
    let b ← select r field? <| cs.map Parse.Claim.type ++ (← hints.mapM inferType) ++ ambient.map Parse.Claim.type
    cs := cs ++ ambient
    let collect : Parse.M Unit := do
      discard <| Parse.addAll cs
      for h in hints do Parse.hint h
      Parse.flush
    let (_, s) ← (collect b).run {}
    trace[cash] "field {b.K}, {s.atoms.size} atoms, {s.facts.size} facts, {s.clauses.size} clauses"
    match ← Search.search s.toProblem cfg.toParams with
    | .error e => report b s e
    | .ok cert =>
      let pf := Build.finish ⟨b.toBase, s.atoms⟩ cert.pf
      let pf := Lean.ShareCommon.shareCommon pf
      let pf := mkApp2 (mkConst ``Classical.byContradiction) goal
        (mkLambda `h .default neg (pf.abstract #[x]))
      if cfg.checkProof then Meta.check pf
      unless ← processPostponed false do throwError "cash: unresolved universe constraints"
      let pf ← instantiateMVars pf
      if ← hasAssignableMVar pf then throwError "cash: unresolved metavariables"
      return pf

def resolveUnfold (ids : Array Ident) : TermElabM NameSet := do
  let mut s := {}
  for i in ids do
    let n ← match ← Term.resolveId? i (withInfo := true) with
      | some (.const c _) => pure c
      | some (.fvar f) => pure f.name
      | _ => throwError "cash: unknown unfold name"
    s := s.insert n
  return s

open Lean.Parser.Tactic

syntax (name := tacticCash) &"cash" optConfig (&" only")?
  (" [" term,* "]")?
  (colGt " unfold" " [" ident,* "]")?
  (colGt &" over " term:max)? : tactic

elab_rules : tactic
 | `(tactic| cash $c:optConfig $[only%$o]? $[[$ts,*]]?
             $[unfold [$ds,*]]? $[over $k]?) =>
    closeMainGoalUsing ``tacticCash fun goal _ => do
      let cfg ← elabConfig c
      let extras ← (ts.map (·.getElems) |>.getD #[]).mapM fun t => elabTerm t none
      let field? ← k.mapM fun t => Term.withSynthesize (Term.elabType t)
      let un ← resolveUnfold (ds.map (·.getElems) |>.getD #[])
      proveMeta (← instantiateMVars goal) cfg (← extras.mapM instantiateMVars) o.isNone
        un (← field?.mapM instantiateMVars)
