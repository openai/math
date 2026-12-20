module

public import OAI.NumberTheory.RankCircuits.Cash
public import OAI.NumberTheory.RankCircuits.Cash.L.Nums
public meta import OAI.NumberTheory.RankCircuits.Cash.L.Plan

/-! Extension of cash parser for lcash. -/

public meta section
namespace OAI.NumberTheory.RankCircuits.Cash.L

open Lean Proof
open Meta

structure Config extends Params where
  zeta : Bool := true
  expand : Nat := 8
  checkProof : Bool := false

declare_config_elab elabConfig Config

abbrev ExtraMap := Std.HashMap (Head × Option Head) (List Rule)

initialize extraExt : SimpleScopedEnvExtension (Head × Option Head × Rule) ExtraMap ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun m (h,k,r) => m.alter (h,k) fun l => some (r :: l.getD [])
  }

/-- Additional facts rule like cash_rule rhs (use lhs to trigger on LHS). -/
syntax (name := «lcash_rule») "lcash_rule" (&"lhs")? : attr

initialize registerBuiltinAttribute {
  name := `«lcash_rule»
  descr := "extra fact rule for lcash"
  add := fun decl stx kind => MetaM.run' do
    let fact := some (stx[1].getNumArgs != 0)
    forallTelescope (← getConstInfo decl).type fun _ ty => do
      let some key := trigger fact ty | throwError "bad lcash_rule type {ty}"
      let some h := head? key | throwError "lcash_rule trigger needs constant head symbol"
      extraExt.add (h, key.getAppArgs.back?.bind head?, ⟨decl, fact, false⟩) kind
}

def rules (x : Expr) : MetaM (List Rule) := do
  let standard := (← triggers x).facts
  let some h := head? x | return standard
  let m := extraExt.getState (← getEnv)
  let es := standard ++ m.getD (h,none) []
  if let some k := x.getAppArgs.back?.bind head? then return es ++ m.getD (h,some k) []
  return es

open Parse

namespace Input

/-- Assertion: comparison or disjunction thereof. -/
inductive Disj
 | one (v : View)
 | or (p q : Expr) (a b : Disj)

def Disj.types : Disj → Array Expr → Array Expr
  | .one v, es => es.push v.data.X
  | .or _ _ a b, es => b.types (a.types es)

partial def disj (r : Reduce) (type : Expr) : MetaM (Option Disj) :=
  withIncRecDepth do
    Core.checkSystem "lcash disjunction"
    let e ← r.head type
    if e.isAppOfArity ``Or 2 then
      let p := e.appFn!.appArg!
      let q := e.appArg!
      let some a ← disj r p | return none
      return (← disj r q).map (Disj.or p q a)
    return (← view r e).map Disj.one

partial def take (r : Reduce) (type pf : Expr) (out : Array (Disj × Expr) := #[]) :
    MetaM (Array (Disj × Expr)) :=
  withIncRecDepth do
    Core.checkSystem "lcash take"
    let e ← r.head type
    if e.isAppOfArity ``And 2 then
      let out ← take r e.appFn!.appArg! (.proj ``And 0 pf) out
      return ← take r e.appArg! (.proj ``And 1 pf) out
    if let some d ← disj r e then return out.push (d,pf)
    return out

/-- Append literals. Also how to derive False given complementary evidence
and a proof of the original assertion (may use bvar 0). -/
abbrev Refute := Array Ev → Expr → Build Expr

def leaf (t : Transform) (i : Nat) : Refute := fun es pf =>
  let f := Ev.ofFact ⟨t.lit,{pf := t.f pf}⟩
  (f.meet es[i]!).bot.pf

def elim (p q : Expr) (x y : Refute) : Refute := fun es pf => do
  return mkApp6 (mkConst ``Or.elim) p q (mkConst ``False) pf
    (mkLambda `h .default p (← x es (.bvar 0)))
    (mkLambda `h .default q (← y es (.bvar 0)))

def emit : Disj → Array Lit → M (Option (Refute × Array Lit))
  | .one v, ls => do
    let some d ← adapter v.data.X | return none
    let i := ls.size
    if let some t ← single v d then return some (leaf t i, ls.push t.lit)
    -- disequality
    let x := v.data.x
    let y := v.data.y
    let a ← transform d .gt x y
    let b ← transform d .gt y x
    let lt := mkApp3 (mkConst ``Proof.cmp [d.u]) d.X d.order (kindExpr .gt)
    let f := elim (mkApp2 lt x y) (mkApp2 lt y x) (leaf a i) (leaf b (i+1))
    let g := fun es pf => f es (mkApp5 (mkConst ``neCases [d.u]) d.X d.order x y (v.lift pf))
    return some (g, (ls.push a.lit).push b.lit)
  | .or p q a b, ls => do
    let some (x,ls) ← emit a ls | return none
    let some (y,ls) ← emit b ls | return none
    return some (elim p q x y, ls)

def add (cs : Array (Disj × Expr)) (ws : Array Wide := #[]) : M (Array Wide) := do
  let mut ws := ws
  for (c,pf) in cs do
    if let .one v := c then
      discard <| parseView v pf
    else if let some (f, ls) ← emit c #[] then
      if ls.size > 200 then throwError "lcash: clause too wide"
      ws := ws.push ⟨ls,fun es => f es pf⟩
  return ws

end Input

def law? (b : Ctx) : MetaM (Option Theory) := do
  let some law ← synthInstance? (mkApp3 (mkConst ``Law [b.u]) b.K b.field b.order)
    | return none
  return some {law}

def select (r : Reduce) (field? : Option Expr) (types : Array Expr) :
    MetaM (Ctx × Theory) := do
  let real := mkConst ``Real
  if field?.isNone then
    -- prefer law fields other than ℝ, such as hyperreals
    let mut seen : ExprSet := {}
    for X in types do
      unless seen.contains X do
        seen := seen.insert X
        let K := (← preferred? X).getD X
        unless ← withReducibleAndInstances (isDefEq K real) do
          if let some b ← mkCtx? r K then
            if let some t ← law? b then return (b,t)
  let K := field?.getD real
  let some b ← mkCtx? r K | throwError "lcash needs ordered field (tried {K})"
  let some t ← law? b | throwError "lcash needs log law on {K}"
  return (b,t)

def logSymbol (t : Theory) : MetaM Name := withTransparency .all do
  let e ← whnf t.law
  if e.isAppOf ``Law.mk then
    if let .const n _ := e.getAppArgs[3]! then return n
  throwError "lcash: Law instance should expose unary log function"

def complete (t : Theory) (wide : Array Wide) : M Input := do
  -- Close on fact rules and process logs (arguments may trigger new facts).
  let b ← read
  let sym ← logSymbol t
  let mut seen : ExprSet := {}
  let mut pts := #[]
  let mut wide := wide
  let mut i := 0
  while i < (← get).queue.size do
    Core.checkSystem "lcash facts"
    let x := (← get).queue[i]!
    if x.isAppOfArity sym 1 then
      let y ← parse x.appArg!
      Parse.seed y.p
      let l ← parse x
      pts := pts.push ⟨y.p, l.p, do
        t.ap ``linkGiven #[y.x, ← vl y.p, ← vl l.p, ← y.pf, ← l.pf]⟩
    for r in (← rules x) do
      if let some a ← r.apply? b.toBase x then
        unless seen.contains a.type do
          seen := seen.insert a.type
          if seen.size > 5000 then throwError "lcash: too many facts"
          wide ← Input.add (← Input.take b.reduce a.type a.pf) wide
    i := i+1
  -- Include shapes' operands as seeds too; Parse adds result seed.
  let mut done : Std.HashSet (Vec × Vec) := {}
  let mut prods := #[]
  for sh in (← get).shapes do
    if let .mul _ p _ q := sh then
      unless done.contains (p,q) || done.contains (q,p) do
        done := done.insert (p,q)
        prods := prods.push (p,q)
        Parse.seed p
        Parse.seed q
  return { (← get) with given := pts, prods, wide }

initialize registerTraceClass `lcash.model

def report (w : World) (e : Unsolved) : MetaM Expr := do
  if ← isTracingEnabledFor `lcash.model then
    trace[lcash.model] "atom values (not multiplicative):"
    let lp := e.node.lp
    let y0 := (LP.cell lp 0).y
    for i in [:w.atoms.size] do
      let y := (LP.cell lp (Key.atom i)).y
      trace[lcash.model] "{w.atoms[i]!} = {ratStr (y / y0)}"
  throwError "lcash failed over {w.K}{if e.timeout then " (split limit)" else ""}. \
    See cash docs for advice, trace.lcash.model for diagnostics"

def proveMeta (goal : Expr) (cfg : Config := {}) (extras : Array Expr := #[])
    (useHyps : Bool := true) (toUnfold : NameSet := {})
    (field? : Option Expr := none) : MetaM Expr :=
  withNewMCtxDepth do
    let r : Reduce := { zeta := cfg.zeta, expand := cfg.expand, «unfold» := toUnfold }
    unless ← isProp goal do throwError "lcash: expected proposition"
    let neg := mkApp (mkConst ``Not) goal
    let x := Expr.fvar (← mkFreshFVarId)
    let mut cs ← Input.take r neg x
    let mut hints := #[]
    for e in extras do
      let type ← instantiateMVars (← inferType e)
      if ← isProp type then
        cs ← Input.take r type e cs
      else
        hints := hints.push e
    if useHyps then
      for e in (← getLocalHyps).reverse do
        let type ← instantiateMVars (← inferType e)
        cs ← Input.take r type e cs
    let (b,t) ← select r field? <| cs.foldl (fun es c => c.1.types es) #[] ++ (← hints.mapM inferType)
    let collect : M Input := do
      let wide ← Input.add cs
      for h in hints do hint h
      complete t wide
    let (s, state) ← (collect b).run {}
    let w : World := ⟨b.toBase, state.atoms⟩
    trace[lcash] "field {b.K}, {w.atoms.size} atoms, {s.facts.size} facts, {s.clauses.size} clauses"
    match ← run t w s cfg.toParams with
    | .error e => report w e
    | .ok pf =>
      let pf := Lean.ShareCommon.shareCommon pf
      let pf := mkApp2 (mkConst ``Classical.byContradiction) goal
        (mkLambda `h .default neg (pf.abstract #[x]))
      if cfg.checkProof then Meta.check pf
      unless ← processPostponed false do throwError "lcash: unresolved universe constraints"
      let pf ← instantiateMVars pf
      if ← hasAssignableMVar pf then throwError "lcash: unresolved metavariables"
      return pf

open Elab Tactic
open Lean.Parser.Tactic

syntax (name := tacticLCash) &"lcash" optConfig (&" only")?
  (" [" term,* "]")?
  (colGt " unfold" " [" ident,* "]")?
  (colGt &" over " term:max)? : tactic

elab_rules : tactic
 | `(tactic| lcash $c:optConfig $[only%$o]? $[[$ts,*]]?
             $[unfold [$ds,*]]? $[over $k]?) =>
    closeMainGoalUsing ``tacticLCash fun goal _ => do
      let cfg ← elabConfig c
      let extras ← (ts.map (·.getElems) |>.getD #[]).mapM fun t => elabTerm t none
      let field? ← k.mapM fun t => Term.withSynthesize (Term.elabType t)
      let un ← resolveUnfold (ds.map (·.getElems) |>.getD #[])
      proveMeta (← instantiateMVars goal) cfg (← extras.mapM instantiateMVars) o.isNone
        un (← field?.mapM instantiateMVars)
