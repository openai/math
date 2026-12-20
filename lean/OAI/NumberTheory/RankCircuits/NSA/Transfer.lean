/- Changed for OAI.NumberTheory.EllipticRank: bounded-history NSA model. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Shadow

public meta section
namespace OAI.NumberTheory.RankCircuits.NSA
open Transfer
open Lean Meta
namespace TransferMeta

/-!
# Transfer tactic and star quotation
-/

open Elab Tactic


def telescope (cs : Array Var) (term : Expr) : Expr :=
  cs.foldr (init := term) fun v b =>
    mkForall v.name v.bi v.shTy.term (b.abstract #[v.s])

def runStandardize (g : MVarId) (hyps : Array FVarId) (keep : Bool) : MetaM MVarId :=
  g.withContext do
  g.checkNotAssigned `standardize
  let goal ← instantiateMVars (← g.getType)
  unless ← isProp goal do throwError "transfer goal must be a proposition"
  let go : ParseM Shadow := do
    for h in hyps do
      unless ← isProp (← h.getType) do throwError "expected proof, got {mkFVar h}"
      discard <| parse .proof (mkFVar h)
    parse .prop goal
  let (s,st) ← go #[] {}
  let cs := st.captures
  let type := telescope cs s.term
  validate type
  let subgoal ← mkFreshExprSyntheticOpaqueMVar type (← g.getTag)
  let pf ← finishProof cs goal s (mkAppN subgoal (varsOf cs))
  validate pf
  g.assign pf
  let mut g := subgoal.mvarId!
  unless keep do
    let clear := (cs.map Var.x).filter Expr.isFVar
    unless clear.isEmpty do
      let clear ← collectForwardDeps clear false
      let preserve := (← getLCtx).getFVarIds.filter fun id => !clear.contains (.fvar id)
      g ← g.cleanup preserve false
  let (ids,g') ← g.introNP cs.size
  for id in ids, v in cs do
    if let .fvar baseId := v.x then
      pushInfoLeaf (.ofFVarAliasInfo { id, baseId, userName := v.name })
  return g'


end TransferMeta

/-- Prove an internal goal by transfer; optional `with` lists proof hypotheses
to also transfer. Hyper variables are shadowed by standard variables of the
same names. By default try to clear old variables and hypotheses depending on
them; `standardize +keep ...` inhibits this. -/
scoped syntax (name := standardize) &"standardize" (" +" noWs &"keep")?
    (" with" (ppSpace colGt ident)+)? : tactic

namespace TransferMeta
open Elab Tactic

@[tactic standardize] def evalStandardize : Tactic := fun stx =>
  withMainContext do
    let hyps ← if stx[2].getNumArgs == 0 then pure #[] else
      stx[2][1].getArgs.mapM getFVarId
    liftMetaTactic fun g => return [← runStandardize g hyps (stx[1].getNumArgs != 0)]


/-! ### Quotation compiler -/

private partial def visitDeps (cs : Array Var) (seen : Array Var) (term : Expr) :
    MetaM (Array Var) := withIncRecDepth do
  let mut seen := seen
  for id in (collectFVars {} term).fvarIds do
    if let some v := cs.find? (·.s == .fvar id) then
      unless seen.any (·.s == v.s) do
        seen := (← visitDeps cs seen v.shTy.term).push v
  return seen

structure Pack where
  u : Level := .zero
  g : Expr := mkConst ``PUnit [one]
  e : Expr := mkConst ``Prog.empty
  s : Shadow := emptyShadow
  fields : Array Var := #[]

def Pack.isEmpty (p : Pack) := p.fields.isEmpty

/-- Close a standard term over a pack. -/
def Pack.abstract (p : Pack) (term : Expr) :=
  let (_,fields) := p.fields.foldr (init := (Expr.bvar 0,[])) fun v (e,xs) =>
    let n := if v.type.univ.isSome then ``Sigma else ``Subtype
    (.proj n 0 e, Expr.proj n 1 e :: xs)
  mkLambda `ρ .default p.g <| term.replaceFVars (varsOf p.fields) fields.toArray

def Pack.push (p : Pack) (v : Var) : Pack :=
  let a := p.abstract v.shTy.term
  let i := v.type.obj
  let (u,n) := match v.type.univ with
    | some l => (mkLevelMax' p.u l,``Prog.push)
    | none => (p.u,``Prog.assumeProof)


  let us := p.u :: v.type.univ.toList
  { u,
    g := mkApp2 (pairFn us).1 p.g a,
    e := mkApp5 (mkConst n us) p.g a i p.e v.x,
    s := pushShadow us p.g a i p.e v.x p.s v.shadow,
    fields := p.fields.push v }

def packFor (cs : Array Var) (terms : Array Expr) : MetaM Pack := do
  return (← terms.foldlM (visitDeps cs) #[]).foldl Pack.push {}

structure Target where
  type : HTy
  shadow : Shadow

def fixedObj (t : Expr) (u : Level) :=
  mkApp (mkConst ``fixed [u]) t

def universeObj (u : Level) :=
  fixedObj (.sort u.succ) u.succ

def defEq (x y : Expr) : MetaM Bool :=
  withNewMCtxDepth <| isDefEq x y

/-- Close a standard type (or proposition) to an internal one. -/
def closeType (cs : Array Var) (t : Expr) (l : Option Level) : MetaM Target := do
  if let some u := l then
    if let some v := cs.find? (·.s == t.consumeMData) then
      if ← defEq v.type.obj (universeObj u) then
        return ⟨⟨v.x,l⟩,v.shadow⟩
  let p ← packFor cs #[t]
  let (i,pf) := if p.isEmpty then
    match l with
    | some u =>
      (fixedObj t u,mkApp2 (staged ``tr_std [u.succ]) (.sort u.succ) t)
    | none =>
      (mkApp (mkConst ``Use) t,mkApp (staged ``tr_const) t)
  else


    let f := p.abstract t
    let (n,k) := if l.isSome then (``Prog.readType,``Prog.rep_readType)
      else (``Prog.readProp,``Prog.tr_readProp)
    let op := fun hd => mkApp3 hd p.g f p.e
    let us := p.u :: l.toList
    (op (mkConst n us),mkApp2 (op (staged k us)) p.s.seq p.s.pf)
  return ⟨⟨i,l⟩,t,seqIn cs t,pf⟩

def closeAt (cs : Array Var) (target : Target) (term ty : Expr) : MetaM Expr := do
  let i := target.type.obj
  let some u := target.type.univ
    | finishProof cs i target.shadow term
  if let some v := cs.find? (·.s == term.consumeMData) then
    if ← defEq v.type.obj i then return v.x
  let p ← packFor cs #[term,ty]
  if p.isEmpty then
    if ← defEq (fixedObj ty u) i then
      return mkApp2 (mkConst ``std [u]) ty term
  let f := p.abstract term
  let a := p.abstract ty
  let args := fun hd => mkApp5 hd p.g a f p.e i
  let op := fun n => args (mkConst n [p.u,u])
  let pf := mkApp3 (args (staged ``Prog.fits [p.u,u])) p.s.seq p.s.pf target.shadow.pf
  return mkApp (op ``Prog.read) (← close cs (op ``Prog.Fits) pf)


def emit (cs : Array Var) (expected : Option Target) (term : Expr) : MetaM Expr := do
  let ty ← instantiateMVars (← inferType term)
  if let .sort l ← whnf ty then
    let l ← normalizeLevel l
    if l.isZero then
      -- The term is a proposition. Unless data explicitly expected,
      -- output an actual proposition.
      if expected.isNone then return (← closeType cs term none).type.obj
    else if let some u ← decLevel? l then
      let wantObj ← match expected with
      | some t => defEq (universeObj u) t.type.obj
      | none => pure true
      if wantObj then return (← closeType cs term (some u)).type.obj
  let target ← match expected with
  | some t => pure t
  | none =>
    let l? ← if ← isProp ty then pure none else some <$> getDecLevel ty
    closeType cs ty l?
  closeAt cs target term ty



/-! ### Quotation front-end -/

structure Alias where
  name : Name
  expr : Expr
  origin : Option FVarId := none

def parseAlias (a : Alias) (ty : HTy) : ParseM Alias := do
  let s ← parse (if ty.univ.isSome then .data else .proof) a.expr
  return {a with expr := s.term}

/-- Collect local names mentioned in syntax. -/
def mentions (body : Syntax) (excluded : Array Name) : Term.TermElabM (Array Alias) := do
  let mut aliases := #[]
  let mut seen := excluded
  for stx in body.topDown do
    if stx.isIdent then
      if let some (.fvar id,_) ← resolveLocalName stx.getId then
        let decl ← id.getDecl
        unless decl.isImplementationDetail || seen.contains decl.userName do
          aliases := aliases.push ⟨decl.userName,.fvar id,some id⟩
          seen := seen.push decl.userName
  return aliases

def setup (explicit automatic : Array Alias) (expected : Option Expr) :
    ParseM (Array Alias × Option Target) := do
  let mut aliases ← explicit.mapM fun a => do
    let ty ← instantiateMVars (← inferType a.expr)
    parseAlias a (← classifyType ty)
  for a in automatic do
    let ty ← instantiateMVars (← inferType a.expr)
    if let some t ← classifyType? ty then
      if t.univ.isSome then
        aliases := aliases.push (← parseAlias a t)
      else
        -- Auto-shadow proofs only if translatable.
        try aliases := aliases.push (← parseAlias a t)
        catch _ => pure ()


  if let some ty := expected then
    unless ty.hasExprMVar do
      if let some t ← classifyType? ty then
        return (aliases,some ⟨t,← parse t.mode t.obj⟩)
  return (aliases,none)

def withHidden (cs : Array Var) (k : Term.TermElabM Expr) : Term.TermElabM Expr := do
  -- Validate telescope.
  validate (telescope cs (mkConst ``True))
  let ctx ← cs.foldlM (init := ← getLCtx) fun ctx v => do
    return ctx.mkLocalDecl v.s.fvarId! (← mkFreshUserName v.name) v.shTy.term
  withLCtx ctx (← getLocalInstances) k

def elabFull (body : Syntax) (ty : Option Expr) : Term.TermElabM Expr := do
  let e ← Term.withSynthesize <| Term.elabTermEnsuringType body ty
  let e ← instantiateMVars e
  if e.hasExprMVar then
    throwErrorAt body "unresolved metavariables inside star term:{indentExpr e}"
  return e

def elabWithAliases (aliases : List Alias) (k : Term.TermElabM Expr) : Term.TermElabM Expr :=
  match aliases with
  | [] => k
  | a :: as => do
    validate a.expr
    let ty ← inferType a.expr
    withLetDecl a.name ty a.expr fun x => do
      if let some baseId := a.origin then
        pushInfoLeaf (.ofFVarAliasInfo { id := x.fvarId!, baseId, userName := a.name })
      let e ← elabWithAliases as k
      return e.replaceFVar x a.expr


def elabStar (explicit : Array Alias) (body : Syntax) (expected : Option Expr) :
    Term.TermElabM Expr := do
  let automatic ← mentions body (explicit.map Alias.name)
  let ((aliases,target),st) ← setup explicit automatic expected #[] {}
  let cs := st.captures
  let out ← withHidden cs do
    let ty := target.map (·.shadow.term)
    if let some t := ty then validate t
    let e ← elabWithAliases aliases.toList (elabFull body ty)
    emit cs target (← instantiateMVars e)
  validate out
  return out

end TransferMeta

syntax starSlot := ident " := " term

/-- Write a standard term and evaluate internally. Automatically shadows
locals of internal types mentioned in syntax, and proofs whose propositions
can be transferred. Also accepts named internal expressions in brackets.
Fully elaborates the term (no holes left); uses an internal expected type,
if known. -/
scoped syntax:max (name := starQuote)
  "★" ("[" starSlot,* "]")? "(" term ")" : term

namespace TransferMeta
open Elab

@[term_elab starQuote] def elabQuote : Term.TermElab := fun stx expected => do
  let `(★ $[[$slots,*]]? ($body)) := stx | throwUnsupportedSyntax
  let explicit ← match slots with
  | none => pure #[]
  | some ss => ss.getElems.mapM fun s => do
    let `(starSlot| $n:ident := $e) := s | throwUnsupportedSyntax
    return {name := n.getId, expr := ← elabFull e none : Alias}
  elabStar explicit body (← expected.mapM instantiateMVars)

end TransferMeta
end OAI.NumberTheory.RankCircuits.NSA


namespace OAI.NumberTheory.RankCircuits.NSA

-- Abbreviated display only. Captures followed by a function on the
-- dependent pack, nested on the left (initial ()). Omits type parameters;
-- use pp.notation false for the actual term.
scoped syntax:max "★⟦" term,* "; " term "⟧" : term

namespace TransferMeta
open Lean PrettyPrinter.Delaborator SubExpr
open Transfer.Prog

private partial def delabPack : DelabM (Array Term) := withIncRecDepth do
  let e ← getExpr
  if e.isConstOf ``Transfer.Prog.empty then return #[]
  guard <| e.isAppOfArity ``push 5 || e.isAppOfArity ``assumeProof 5
  let xs ← withNaryArg 3 delabPack
  return xs.push (← withNaryArg 4 delab)

def delabRead (arity pos : Nat) : Delab :=
  whenPPOption (fun o => getPPNotation o && !getPPExplicit o) do
    guard <| (← getExpr).getAppNumArgs == arity
    let xs ← withNaryArg (pos + 1) delabPack
    let f ← withNaryArg pos delab
    `(★⟦$xs,*; $f⟧)

@[app_delab Transfer.Prog.read] def delabReadData := delabRead 6 2
@[app_delab readType] def delabReadType := delabRead 3 1
@[app_delab readProp] def delabReadProp := delabRead 3 1

end TransferMeta
end OAI.NumberTheory.RankCircuits.NSA
