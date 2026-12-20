/- Changed for OAI.NumberTheory.EllipticRank: bounded-history NSA model. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Runtime
public meta import Lean

public meta section
namespace OAI.NumberTheory.RankCircuits.NSA
open Transfer ShelfModel
open Lean Meta
namespace TransferMeta

/-!
# Transfer compiler (shared between tactic and term elaborator)

On a hyper expression compute a shadow (standard expression), treating
opaque hyper inputs as captures. Generate proofs relating the original to
the shadow when the captured variables are represented by sequences.
Finally close over all captured variables.
-/

structure Shadow where
  term : Expr  -- expression with shadow variables
  seq  : Expr  -- abstract Sample index, replace vars by sequence vars applied to index
  pf   : Expr  -- Rep (or Tr, Models) proof assuming variables represented
  deriving Inhabited

/-- Hyper data or proof type. -/
structure HTy where
  obj : Expr
  univ : Option Level -- none for prop
  deriving Inhabited

def HTy.type (t : HTy) : Expr :=
  match t.univ with
  | some u => mkApp (mkConst ``Obj.El [u]) t.obj
  | none => t.obj

structure Var where
  name : Name            -- for naming shadow
  bi   : BinderInfo
  x    : Expr            -- original
  type : HTy
  shTy : Shadow          -- shadow of type
  s    : Expr            -- fresh fvar: shadow variable
  y    : Expr            -- fresh fvar: sequence of standard reps
  h    : Expr            -- fresh fvar: repres proof (data only)
  deriving Inhabited


def fresh {m} [Monad m] [MonadNameGenerator m] : m Expr :=
  return mkFVar (← mkFreshFVarId)

def lam (x : Expr) (n : Name) (t b : Expr) : Expr :=
  mkLambda n .default t (b.abstract #[x])

def sampleTy := mkConst ``Sample

/-- Stage placeholder. Synthetic FVar (as with 'y' etc.) not entering the
local context; 'close' binds it for the entire generated proof, 'weaken'
updates it. -/
def stageHole : Expr := mkFVar ⟨`OAI.NumberTheory.RankCircuits.NSA.TransferMeta.StageHole⟩

/-- Reference at the current stage. -/
def staged (n : Name) (us : List Level := []) : Expr := mkApp (mkConst n us) stageHole

def stageAfter (r : Expr) : Expr := mkApp (staged ``Reidx.stage) r

def iLambda (body : Expr) := mkLambda `i .default sampleTy body

def overSample (a : Expr) : Expr :=
  mkForall `i .default sampleTy ((mkApp a (.bvar 0)).headBeta)

def varsOf (ctx : Array Var) : Array Expr := ctx.map Var.s

/-- Evaluate at sequence environment. -/
def seqIn (ctx : Array Var) (t : Expr) : Expr :=
  iLambda <| t.replaceFVars (varsOf ctx) (ctx.map fun v => mkApp v.y (.bvar 0))

def reidxSeq (r y : Expr) :=
  iLambda ((mkApp y (mkApp2 (staged ``Reidx.run) r (.bvar 0))).headBeta)

/-- Weaken sequence environment of ctx by precomposing sequences with r. -/
def weaken (ctx : Array Var) (r e : Expr) : Expr :=
  let (xs,ys) := ctx.foldl (init := (#[],#[])) fun (xs,ys) v =>
    let xs := xs.push v.y
    let ys := ys.push (reidxSeq r v.y)
    if let some u := v.type.univ then
      (xs.push v.h, ys.push
        (mkApp6 (staged ``Rep.reidx [u]) v.type.obj v.shTy.seq v.x v.y v.h r))
    else (xs,ys)
  e.replaceFVars (xs.push stageHole) (ys.push (stageAfter r))


def Var.bindSeq (v : Var) (j a pf : Expr) : Expr :=
  let pf := match v.type.univ with
  | none => pf
  | some u =>
    lam v.h `h (mkApp5 (mkConst ``Rep [u]) j v.type.obj a v.x v.y) pf
  lam v.y `y (overSample a) pf

def bindReidx {m} [Monad m] [MonadNameGenerator m] (ctx : Array Var) (v : Var)
    (pf : Expr) : m Expr := do
  let r ← fresh
  return lam r `r (staged ``Reidx) <|
    v.bindSeq (stageAfter r) (reidxSeq r v.shTy.seq) (weaken ctx r pf)

private def needed (ctx : Array Var) (pf : Expr) : Array Var :=
  let (vs,_) := ctx.foldr (init := ([],collectFVars {} pf)) fun v (vs,fvs) =>
    if fvs.fvarSet.contains v.y.fvarId! || fvs.fvarSet.contains v.h.fvarId! then
      (v :: vs,collectFVars (collectFVars fvs v.shTy.seq) v.shTy.pf)
    else (vs,fvs)
  vs.toArray

/-- Discharge captures. -/
def close {m} [Monad m] [MonadNameGenerator m]
    (ctx : Array Var) (goal pf : Expr) : m Expr := do
  let ctx := needed ctx pf
  if ctx.isEmpty then
    return pf.replaceFVar stageHole (mkConst ``Stage.first)
  let pf := mkApp2 (staged ``doneBase) goal pf
  let (_,b,pf) ← ctx.foldrM (init := (ctx,mkConst ``Stage.first,pf)) fun v (cur,b,pf) => do
    let prev := cur.pop
    if let some u := v.type.univ then
      if v.shTy.seq.isLambda && !v.shTy.seq.bindingBody!.hasLooseBVars then
        let b' := mkApp3 (mkConst ``charge [u]) b v.type.obj v.x
        return (prev,b',mkApp7 (staged ``dischargeFixed [u]) b goal v.type.obj v.x
          v.shTy.seq.bindingBody! v.shTy.pf (v.bindSeq stageHole v.shTy.seq pf))
    let k := match v.type.univ with
    | some u => staged ``discharge [u]
    | none => staged ``dischargeProof
    return (prev,b,mkApp7 k b goal v.type.obj v.x v.shTy.seq v.shTy.pf
      (← bindReidx prev v pf))
  return mkApp3 (mkConst ``doneClose) b goal (lam stageHole `j (mkConst ``Stage) pf)



/-- Unfold a definition during transfer (definition must be exposed). -/
initialize internalAttr : TagAttribute ←
  registerTagAttribute `internal "unfold during transfer"

def weak (e : Expr) : MetaM Expr :=
  withConfig (fun c => { c with transparency := .instances, zetaDelta := true }) do
    return (← whnf e).consumeMData

def internalDataType? (t : Expr) : MetaM (Option HTy) := do
  let t ← weak t
  if t.isAppOfArity ``GermKit.Carrier 1 then
    return some ⟨t.appArg!, some t.getAppFn.constLevels!.head!⟩
  if t.isAppOfArity ``GermKit.U 1 then
    let u := t.getAppFn.constLevels!.head!
    return some ⟨mkApp (mkConst ``fixed [u]) t.appArg!, some u⟩
  return none

def classifyType? (t : Expr) : MetaM (Option HTy) := do
  if let some i ← internalDataType? t then return some i
  if ← isProp t then return some ⟨t,none⟩
  return none

def classifyType (t : Expr) : MetaM HTy := do
  let some i ← classifyType? t | throwError "not an internal type: {t}"
  return i

inductive Mode where
  | data | prop | proof | env
  deriving BEq, Hashable, Inhabited

def HTy.mode (t : HTy) : Mode := if t.univ.isSome then .data else .prop

structure State where
  captures : Array Var := #[]
  cache : Std.HashMap (Mode × Expr) Shadow := {}

abbrev ParseM := ReaderT (Array Var) (StateT State MetaM)

def vars : ParseM (Array Var) :=
  return (← get).captures ++ (← read)

def doneS (term pf : Expr) : ParseM Shadow :=
  return ⟨term,seqIn (← vars) term,pf⟩


def one := Level.succ .zero
def unit := mkConst ``PUnit.unit [one]

private def readProjection (varVal : Expr) (variableId : FVarId) : Expr → Option Expr
  | .fvar id => if id == variableId then some varVal else none
  | .proj _ i arg => do
    let a ← readProjection varVal variableId arg
    if (a.isAppOfArity ``Subtype.mk 4 || a.isAppOfArity ``Sigma.mk 4) && i ≤ 1 then
      return a.getArg! (i+2)
    none
  | _ => none

def readEnv (f e : Expr) : MetaM Expr := do
  let v ← mkFreshFVarId
  return (mkApp f (.fvar v)).headBeta.replace (readProjection e v)

/-- Recursion interface. -/
abbrev Parse := Mode → Expr → ParseM Shadow

def mkVar (parse : Parse) (x : Expr) : ParseM Var := do
  let t ← instantiateMVars (← inferType x)
  let i ← classifyType t
  let s ← parse i.mode i.obj
  let (n,b) ← if let .fvar id := x then do
      let decl ← id.getDecl
      pure (decl.userName,decl.binderInfo)
    else pure (`capture, BinderInfo.default)
  return ⟨n,b,x,i,s,← fresh,← fresh,← fresh⟩

def Var.shadow (v : Var) : Shadow := ⟨v.s,v.y,v.h⟩

def occursBinders (vs : Array Var) (e : Expr) : Bool :=
  !vs.isEmpty && e.hasAnyFVar fun id => vs.any (·.x == .fvar id)

def guardClosed (e : Expr) : ParseM Unit := do
  if occursBinders (← read) e then
    throwError "cannot capture expression depending on quantified variables:{indentExpr e}"


def capture (parse : Parse) (e : Expr) (data : Bool) : ParseM Shadow := do
  guardClosed e
  -- Identify reducibly-equal data captures (helps agree on common shadow types).
  if data && !e.isFVar then
    for v in (← get).captures do
      if v.type.univ.isSome && !v.x.isFVar then
        if ← withNewMCtxDepth (withReducibleAndInstances (isDefEq v.x e)) then
          return v.shadow
  let v ← mkVar parse e
  modify fun st => { st with captures := st.captures.push v }
  return v.shadow

def parseProof (parse : Parse) (e : Expr) : ParseM Shadow := do
  let bs ← read
  if !occursBinders bs e then return ← capture parse e false
  if let some v := bs.find? (·.x == e) then return v.shadow
  -- Lambda-lift dependent proofs.
  let (e',args) := bs.foldr (init := (e,[])) fun v (body,args) =>
    if body.hasAnyFVar (v.x.fvarId! == ·) then
      (lam v.x v.name v.type.type body, v.s :: args)
    else (body,args)
  let r ← parse .proof e'
  doneS (mkAppN r.term args.toArray) default


def parseProofAs (parse : Parse) (p x : Expr) : ParseM Shadow := do
  let z := x.consumeMData
  if z.isFVar then return ← parse .proof z
  parse .proof (mkApp2 (mkConst ``id [.zero]) p x)


def parseQuant (parse : Parse) (existsQ : Bool) (d pred : Expr)
    (n : Name) (bi : BinderInfo) : ParseM Shadow :=
  withLocalDecl n bi d fun x => do
  let v ← mkVar parse x
  let b ← withReader (fun (bs : Array Var) => bs.push v) <|
    parse .prop (mkApp pred x).headBeta
  let st := v.shTy.term
  let sb := b.term.abstract #[v.s]
  let q := mkLambda n bi st sb
  let (term,k) ← match existsQ,v.type.univ with
    | true,none => throwError "Exists over proofs not supported in transfer"
    | true,some u =>
      pure (mkApp2 (mkConst ``Exists [u.succ]) st q,staged ``tr_ex [u])
    | false,l =>
      pure (mkForall n bi st sb,
        l.elim (staged ``tr_imp) fun u => staged ``tr_all [u])
  let os ← vars
  let arg := lam x n d (← bindReidx os v b.pf)
  doneS term (mkApp6 k v.type.obj v.shTy.seq pred (seqIn os q) v.shTy.pf arg)

def parseBinary (parse : Parse) (thm : Name) (f : Expr → Expr → Expr)
    (p q : Expr) : ParseM Shadow := do
  let a ← parse .prop p
  let b ← parse .prop q
  doneS (f a.term b.term)
    (mkApp6 (staged thm) p q a.seq b.seq a.pf b.pf)

def unfolded? (e : Expr) : MetaM (Option Expr) := do
  let .const n _ := e.getAppFn | return none
  unless n == ``Ne || internalAttr.hasTag (← getEnv) n do return none
  let some e ← delta? e | throwError "cannot unfold {n} in transfer (definition exposed?)"
  return some e


def parseRead (parse : Parse) (e : Expr) (fn env : Expr) (thm : Name) :
    ParseM Shadow := do
  guardClosed fn
  let s ← parse .env env
  let body ← readEnv fn s.term
  let pf := mkApp2 (mkAppN (staged thm e.getAppFn.constLevels!) e.getAppArgs)
    s.seq s.pf
  doneS body pf

def parseProp (parse : Parse) (e : Expr) : ParseM Shadow := do
  if let .forallE n d b bi := e then
    if !b.hasLooseBVars && (← isProp d) then
      return ← parseBinary parse ``tr_arrow (mkForall n bi) d b
    return ← parseQuant parse false d (mkLambda n bi d b) n bi
  let hd := e.getAppFn
  match hd.constName?, e.getAppArgs with
  | some ``True, #[] | some ``False, #[] =>
    doneS e (mkApp (staged ``tr_const) e)
  | some ``Use, #[p] =>
    guardClosed p
    doneS p (mkApp (staged ``tr_const) p)
  | some ``Fact, #[p] =>
    let s ← parse .prop p
    return { s with pf := mkApp3 (staged ``tr_fact) p s.seq s.pf }
  | some ``Nonempty, #[d] =>
    let some i ← internalDataType? d | throwError "expected internal type: {d}"
    let s ← parse .data i.obj
    doneS (mkApp hd s.term) (mkApp3 (staged ``tr_nonempty [i.univ.get!]) i.obj s.seq s.pf)
  | some ``Not, #[p] =>
    let a ← parse .prop p
    doneS (mkApp hd a.term) (mkApp3 (staged ``tr_not) p a.seq a.pf)
  | some ``And, #[p,q] => parseBinary parse ``tr_and (mkApp2 hd) p q
  | some ``Or, #[p,q] => parseBinary parse ``tr_or (mkApp2 hd) p q
  | some ``Iff, #[p,q] => parseBinary parse ``tr_iff (mkApp2 hd) p q


  | some ``Exists, #[d,p] =>
    let n := if p.isLambda then p.bindingName! else `x
    parseQuant parse true d p n .default
  | some ``Eq, #[t,x,y] =>
    let some i ← internalDataType? t | throwError "Eq on non-internal type: {t}"
    let s ← parse .data i.obj
    let a ← parse .data x
    let b ← parse .data y
    doneS (mkApp3 hd s.term a.term b.term)
      (mkApp8 (staged ``tr_eq [i.univ.get!]) i.obj s.seq x y a.seq b.seq a.pf b.pf)
  | some ``Prog.readProp, #[_,f,env] =>
    parseRead parse e f env ``Prog.tr_readProp
  | _,_ =>
    let some e ← unfolded? e | throwError "unsupported proposition in transfer:{indentExpr e}"
    parse .prop e

-- Support for NSA.Opack. The named primitives only exist once that
-- module is imported; try translating the external function as lambda,
-- else fall back to the same opaque capture as ipack.
def parseOpack (parse : Parse) (uv : List Level) (a b f : Expr)
    (thm := `OAI.NumberTheory.RankCircuits.NSA.opack_rep) (extra : Array Expr := #[]) : ParseM Shadow :=
  let d := mkApp (mkConst ``Obj.El [uv.head!]) a
  let n := if f.isLambda then f.bindingName! else `x
  withLocalDecl n .default d fun x => do
    let v ← mkVar parse x
    let t ← parse .data b
    let s ← withReader (fun (bs : Array Var) => bs.push v) <|
      parse .data (mkApp f x).headBeta
    let q := lam v.s n v.shTy.term s.term
    let os ← vars
    let arg := lam x n d (← bindReidx os v s.pf)
    doneS q (mkAppN (staged thm uv)
      (#[a, b, f, v.shTy.seq, t.seq, seqIn os q, v.shTy.pf, t.pf, arg] ++ extra))

def parseData (parse : Parse) (e : Expr) : ParseM Shadow := do
  match e.getAppFn.constName?, e.getAppArgs with
  | some `OAI.NumberTheory.RankCircuits.NSA.opack, #[a,b,f] =>
    if occursBinders (← read) e then return ← parseOpack parse e.getAppFn.constLevels! a b f
    try parseOpack parse e.getAppFn.constLevels! a b f
    catch _ => capture parse e true
  | some `OAI.NumberTheory.RankCircuits.NSA.opackOn, #[a,b,p,f] =>
    if occursBinders (← read) e then return ← parseOpack parse e.getAppFn.constLevels! a b f `OAI.NumberTheory.RankCircuits.NSA.opackOn_rep #[p]
    try parseOpack parse e.getAppFn.constLevels! a b f `OAI.NumberTheory.RankCircuits.NSA.opackOn_rep #[p]
    catch _ => capture parse e true
  | some ``GermKit.U.standard, #[a,x] =>
    guardClosed e
    doneS x (mkApp2 (staged ``tr_std e.getAppFn.constLevels!) a x)
  | some ``truthData, #[p] =>
    let s ← parse .prop p
    return { s with pf := mkApp3 (staged ``rep_truthData) p s.seq s.pf }
  | some ``Prog.readType, #[_,f,env] =>
    parseRead parse e f env ``Prog.rep_readType
  | some ``Prog.read, #[_,_,f,env,_,_] =>
    parseRead parse e f env ``Prog.rep_read
  | _,_ =>
    if let some e ← unfolded? e then return ← parse .data e
    if let some v := (← read).find? (·.x == e) then return v.shadow
    capture parse e true


def emptyShadow : Shadow :=
  ⟨unit,iLambda unit,staged ``Prog.models_empty⟩

def pairFn (uv : List Level) : Expr × Expr × Name :=
  match uv with
  | [u] => (mkConst ``Subtype [u.succ], mkConst ``Subtype.mk [u.succ],
      ``Prog.models_assumeProof)
  | _ => (mkConst ``Sigma uv,mkConst ``Sigma.mk uv,``Prog.models_push)

def pushShadow (uv : List Level) (g a i env x : Expr) (s v : Shadow) : Shadow :=
  let (_,pair,thm) := pairFn uv
  let f := mkApp2 pair g a
  let seq := iLambda (mkApp2 f (mkApp s.seq (.bvar 0)).headBeta
      (mkApp v.seq (.bvar 0)).headBeta)
  let pf := mkApp8 (staged thm uv) g a i env x s.seq v.seq s.pf
  ⟨mkApp2 f s.term v.term, seq, if uv.length == 1 then pf else mkApp pf v.pf⟩

def parseEnv (parse : Parse) (e : Expr) : ParseM Shadow := do
  if e.isConstOf ``Prog.empty then return emptyShadow
  let push := e.isAppOf ``Prog.push
  if push || e.isAppOf ``Prog.assumeProof then
    if let #[g,a,i,env,x] := e.getAppArgs then
      guardClosed g
      guardClosed a
      let s ← parse .env env
      let v ← if push then parse .data x else parseProofAs parse i x
      return pushShadow e.getAppFn.constLevels! g a i env x s v
  throwError "bad star environment:{indentExpr e}"


def bump (x : ParseM Shadow) : ParseM Shadow :=
  fun bs st => withIncRecDepth (x bs st)


initialize rewriteExt : SimpleScopedEnvExtension (Name × Name) (NameMap (List Name)) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun s (k,n) => s.insert k (n :: (s.find? k).getD [])
  }

private def ruleKey? (t : Expr) : Option Name := do
  let (_,l,_) ← t.getForallBody.eq?
  l.getAppFn.constName?

initialize registerBuiltinAttribute {
  name := `internal_eq
  descr := "rewrite rule for transfer"
  add := fun n _ k => do
    ensureAttrDeclIsPublic `internal_eq n k
    let some key := ruleKey? (← getConstInfo n).type |
      throwError "expected equality with constant head"
    rewriteExt.add (key,n) k
}

private def matchRewrite? (e : Expr) (n : Name) : MetaM (Option (Expr × Expr)) :=
  withNewMCtxDepth <| withReducibleAndInstances do
    let f ← mkConstWithFreshMVarLevels n
    let (ps,bis,t) ← forallMetaTelescope (← inferType f)
    let some (_,l,r) := t.eq? | return none
    if l.getAppNumArgs != e.getAppNumArgs then return none
    unless ← isDefEq l.getAppFn e.getAppFn do return none
    let mut retry := #[]
    for x in l.getAppArgs, y in e.getAppArgs do
      unless ← isDefEq x y do retry := retry.push (x,y)
    for p in ps, bi in bis do
      if bi.isInstImplicit then
        if (← instantiateMVars p).hasExprMVar then
          if let .some inst ← trySynthInstance (← instantiateMVars (← inferType p)) then
            discard <| isDefEq p inst
    for (x,y) in retry do
      unless ← isDefEq x y do return none

    let h ← instantiateMVars (mkAppN f ps)
    if h.hasExprMVar then return none
    if ← hasAssignableMVar h then return none
    return some (← instantiateMVars r,h)

def parseRewrite (parse : Parse) (mode : Mode) (e : Expr) : ParseM (Option Shadow) := do
  unless mode == .prop || mode == .data do return none
  let some key := e.getAppFn.constName? | return none
  let some rs := (rewriteExt.getState (← getEnv)).find? key | return none
  let some (r,h) ← rs.findSomeM? (fun n => do matchRewrite? e n) | return none
  let s ← parse mode r
  let pf ← if mode == .prop then
      pure (mkApp5 (staged ``tr_rewrite) e r h s.seq s.pf)
    else do
      let t ← classifyType (← instantiateMVars (← inferType e))
      let some u := t.univ | throwError "internal mismatch (rewrite)"
      let a ← parse .data t.obj
      pure (mkApp7 (staged ``rep_rewrite [u]) t.obj e r h a.seq s.seq s.pf)
  return some { s with pf }

partial def parse (mode : Mode) (e : Expr) : ParseM Shadow := bump do
  let key := (mode,e)
  if let some s := (← get).cache[key]? then return s
  Core.checkSystem "transfer"
  let s ← go
  modify fun st => { st with cache := st.cache.insert key s }
  return s
where
  go := do
    if let some s ← parseRewrite parse mode e then return s
    if mode != .proof then
      let w ← weak e
      if w != e then return ← parse mode w
    match mode with
    | .proof => parseProof parse e
    | .data => parseData parse e
    | .prop => parseProp parse e
    | .env => parseEnv parse e

/-- Close a proof via transfer. "proof" is a proof of the shadow of goal
under capture shadows. -/
def finishProof {m} [Monad m] [MonadNameGenerator m]
    (cs : Array Var) (goal : Expr) (s : Shadow) (proof : Expr) : m Expr :=
  close cs goal (mkApp4 (staged ``finish) goal s.seq s.pf (seqIn cs proof))

def validate (e : Expr) : MetaM Unit :=
  withNewMCtxDepth <| Meta.check e .default

end TransferMeta
end OAI.NumberTheory.RankCircuits.NSA
