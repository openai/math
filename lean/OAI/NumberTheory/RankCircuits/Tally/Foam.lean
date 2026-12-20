module

public import OAI.NumberTheory.RankCircuits.Tally.FoamRules

public meta section

namespace OAI.NumberTheory.RankCircuits.Foam

open Lean Meta Elab Tactic
open Growth NSA

structure Config where
  zetaDelta : Bool := false
  side : Bool := false
  sharp : Bool := false
  deriving Inhabited

structure Link where
  res : Expr
  hyp : Expr
  proof : Expr
  deriving Inhabited

structure Info where
  scale : Expr
  res : Bool -- translating residue to hyper
  config : Config

structure Cache where
  memo : Std.HashMap Expr Link := ∅
  sides : Std.HashMap Expr MVarId := ∅
  pending : Array MVarId := #[]

abbrev M := ReaderT Info (StateRefT Cache MetaM)

def need (p : Expr) : M Expr := do
  if let some id := (← get).sides[p]? then return .mvar id
  let e ← mkFreshExprSyntheticOpaqueMVar p
  modify fun s => { s with sides := s.sides.insert p e.mvarId!, pending := s.pending.push e.mvarId! }
  return e

def applyRule (r : Name) (args : Array Expr) : M Link := do
  let mut proof ← mkAppM r args
  if let .forallE _ p _ i ← inferType proof then
    let x ← if i.isInstImplicit then synthInstance p else need p
    proof := mkApp proof x
  let t ← inferType proof
  if t.isAppOfArity ``Matches 3 then
    return ⟨t.getArg! 1, t.getArg! 2, proof⟩
  if t.isAppOfArity ``Iff 2 then
    return ⟨t.getArg! 0, t.getArg! 1, proof⟩
  throwError "bad foam rule result {t}"

partial def head (e : Expr) (zetaDelta : Bool) : MetaM Expr := withIncRecDepth do
  let e' := e.headBeta
  if e' != e then return ← head e' zetaDelta
  let f? ← match e.getAppFn with
    | .mdata _ f => pure (some f)
    | .letE _ _ v f _ => pure (some (f.instantiate1 v))
    | .fvar id => if zetaDelta then id.getValue? else pure none
    | _ => pure none
  let some f := f? | return e
  head (mkAppN f e.getAppArgs) zetaDelta

partial def link (e : Expr) : M Link := withIncRecDepth do
  let e ← head e (← read).config.zetaDelta
  if let some w := (← get).memo[e]? then return w
  let w ← step e
  modify fun s => { s with memo := s.memo.insert e w }
  return w
where
  step (e : Expr) : M Link := do
    let G := (← read).scale
    let res := (← read).res
    let bin (r : Name) (x y : Expr) : M Link := do
      applyRule r #[(← link x).proof, (← link y).proof]
    let atom : M Link := applyRule (if res then ``Matches.of_val else ``Matches.of_res) #[G,e]
    let some n := e.getAppFn.constName? | atom
    match n, e.getAppArgs with
    | ``HAdd.hAdd, #[_,_,_,_,x,y] => bin ``Matches.add x y
    | ``HSub.hSub, #[_,_,_,_,x,y] => bin ``Matches.sub x y
    | ``HMul.hMul, #[_,_,_,_,x,y] => bin ``Matches.mul x y
    | ``HDiv.hDiv, #[_,_,_,_,x,y] => bin ``Matches.div x y
    | ``HPow.hPow, #[_,t,_,_,x,m] =>
      if ← isDefEq t (mkConst ``Nat) then applyRule ``Matches.pow #[(← link x).proof,m]
      else atom
    | ``Min.min, #[_,_,x,y] => bin ``Matches.min x y
    | ``Max.max, #[_,_,x,y] => bin ``Matches.max x y
    | ``Neg.neg, #[_,_,x] => applyRule ``Matches.neg #[(← link x).proof]
    | ``Inv.inv, #[_,_,x] => applyRule ``Matches.inv #[(← link x).proof]
    | ``abs, #[_,_,_,x] => applyRule ``Matches.abs #[(← link x).proof]
    | ``Scale.R.sqrt, #[_,x] | ``hsqrt, #[x] =>
      applyRule ``Matches.sqrt #[(← link x).proof]
    | ``Scale.res, #[_,x] => applyRule ``Matches.of_res #[G,x]
    | ``Scale.R.val, #[g,x] =>
      if ← withReducible (isDefEq G g) then applyRule ``Matches.of_val #[G,x]
      else atom
    | ``Scale.ofReal, #[_,x] | ``std, #[_,x] => applyRule ``Matches.ofReal #[G,x]
    | ``OfNat.ofNat, #[_,m,_] =>
      match m.rawNatLit? with
      | some 0 => applyRule ``Matches.zero #[G]
      | some 1 => applyRule ``Matches.one #[G]
      | some _ => applyRule ``Matches.ofNat #[G,m]
      | _ => atom
    | ``Nat.cast, #[_,_,m] => applyRule ``Matches.natCast #[G,m]
    | ``Int.cast, #[_,_,m] => applyRule ``Matches.intCast #[G,m]
    | ``Rat.cast, #[_,_,m] => applyRule ``Matches.ratCast #[G,m]
    | _, _ => atom

inductive Kind where | ale | aeq | grow | much
deriving Inhabited

structure Shape where
  start : Expr
  kind : Kind
  field : Expr
  x : Expr
  y : Expr
  coarse : Option Expr := none
deriving Inhabited

def ready (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasExprMVar then throwError "unexpected mvar in foam input {e}"
  return e

def parse (e : Expr) (zetaDelta : Bool) : MetaM Shape := do
  let start ← ready e
  let mut p ← head start zetaDelta
  if p.isAppOf ``Scale.Mod || p.isAppOf ``Scale.Tiny then
    if let some e ← unfoldDefinition? p then p := e
  match p.getAppFn.constName?, p.getAppArgs with
  | some ``Eq, #[k,x,y] => return ⟨start,.aeq,k,x,y,none⟩
  | some ``LE.le, #[k,_,x,y] => return ⟨start,.ale,k,x,y,none⟩
  | some ``AlmostEq, #[k,_,_,s,x,y] => return ⟨start,.aeq,k,x,y,some s⟩
  | some ``AlmostLE, #[k,_,_,s,x,y] => return ⟨start,.ale,k,x,y,some s⟩
  | some ``Grow, #[k,_,_,s,x,y] => return ⟨start,.grow,k,x,y,some s⟩
  | some ``Much, #[k,_,_,s,x,y] => return ⟨start,.much,k,x,y,some s⟩
  | _, _ => throwError "unsupported foam comparison:{indentExpr p}"

def inferScale (r : Shape) : MetaM Expr := do
  let k ← withReducible <| whnf r.field
  let_expr Scale.R g := k | throwError "expected residue field in {r.start}"
  return g

structure Rewrite where
  start : Expr
  stop : Expr
  iffProof : Expr
deriving Inhabited

def convert (r : Shape) : M Rewrite := do
  let info ← read
  unless info.res || r.coarse.isSome do throwError "defoam expects coarse relation"
  let x ← link r.x
  let y ← link r.y
  let coarse := if !info.res && info.config.sharp then none else r.coarse
  let w ← if let some s := coarse then
      let n := match r.kind with
        | .aeq => ``Matches.iff_aeq
        | .ale => ``Matches.iff_ale
        | .grow => ``Matches.iff_grow
        | .much => ``Matches.iff_much
      applyRule n #[x.proof,y.proof,(← link s).proof]
    else match r.kind with
      | .aeq => applyRule ``Matches.iff_eq #[x.proof,y.proof]
      | .ale => applyRule ``Matches.iff_le #[x.proof,y.proof]
      | _ => throwError "sharp defoam expects AlmostEq or AlmostLE"
  let q ← if info.res then pure ⟨w.res,w.hyp,w.proof⟩
          else pure (Rewrite.mk w.hyp w.res (← mkAppM ``Iff.symm #[w.proof]))
  unless ← isDefEq q.start r.start do
    throwError "foam source mismatch:{indentExpr q.start}\nvs:{indentExpr r.start}"
  return q

partial def combine (ids : Array MVarId) : MetaM (Expr × (Expr → MetaM Unit)) := do
  if ids.size < 2 then
    let some i := ids[0]? | throwError "empty foam combine"
    return (← i.getType, i.assignIfDefEq)
  let n := ids.size/2
  let (p,k) ← combine ids[:n]
  let (q,l) ← combine ids[n:]
  return (mkAnd p q, fun h => do
    k (mkApp3 (mkConst ``And.left) p q h)
    l (mkApp3 (mkConst ``And.right) p q h))

open Qq in
def discharge (ids : Array MVarId) (useContext zetaDelta : Bool) (facts : Array Expr) : MetaM Unit := do
  unless ids.isEmpty do
    let (goal,next) ← combine ids
    let proof ← try
      Tropic.proveMeta RTrop.hook { zetaDelta } useContext goal (some q((fixed ℝ).El)) facts
    catch e =>
      let .error .. := e | throw e
      throwError "failed foam side condition(s):{indentExpr goal}\n{e.toMessageData}"
    next (← ready proof)

open Parser.Tactic (optConfig location)

declare_term_config_elab elabConfig Config

syntax foamArgs := optConfig (ppSpace &"only")? (ppSpace "[" term,* "]")?

scoped syntax (name := foamTac) &"foam" foamArgs (location)? : tactic
scoped syntax (name := defoamTac) &"defoam" ppSpace term:max foamArgs (location)? : tactic

scoped syntax:max (name := foamTerm) "foam%" foamArgs ppSpace " => " term : term
scoped syntax:max (name := defoamTerm) "defoam%" ppSpace term:max foamArgs ppSpace " => " term : term

def completeTerm (s : Syntax) (type? : Option Expr := none) : TermElabM Expr := do
  let x ← Term.withSynthesize <| Term.elabTermEnsuringType s type?
  ready x

def process (g? : Option Term) (args : TSyntax ``foamArgs) (es : Array Expr) :
    TermElabM (Array Rewrite × Array MVarId) := do
  let `(foamArgs| $cfg:optConfig $[only%$o]? $[[$ts,*]]?) := args | throwUnsupportedSyntax
  let config ← elabConfig cfg
  let facts ← (ts.map (·.getElems) |>.getD #[]).mapM fun t => completeTerm t
  let rs ← es.mapM (parse · config.zetaDelta)
  let some first := rs[0]? | throwError "no expressions to foam"
  let scale ← match g? with
    | some g => completeTerm g (some (mkConst ``Scale))
    | none => inferScale first
  let (ws, cache) ← ((rs.mapM convert).run { scale, config, res := g?.isNone }).run {}
  if config.side then return (ws, cache.pending)
  discharge cache.pending o.isNone config.zetaDelta facts
  return (ws, #[])

def Rewrite.cast (r : Rewrite) (h : Expr) : Expr :=
  mkApp4 (mkConst ``Iff.mp) r.start r.stop r.iffProof h

def act (g? : Option Term) (args : TSyntax ``foamArgs) (loc : Option (TSyntax ``location)) :
    TacticM Unit := withMainContext do
  let .targets hs target := expandOptLocation (mkNullNode (loc.toArray.map (·.raw)))
    | throwError "use explicit locations with foam"
  let hs := (← getFVarIds hs).toList.eraseDups.toArray
  let ds ← hs.mapM (fun h => h.getDecl)
  if ds.any (·.isImplementationDetail) then throwError "cannot foam implementation detail"
  let mut goal ← getMainGoal
  let mut es := ds.map (·.type)
  if target then es := es.push (← goal.getType)
  let (ws, sides) ← process g? args es
  if target then
    let some w := ws.back? | throwError "missing foam result"
    goal ← goal.replaceTargetEq w.stop (← mkAppM ``propext #[w.iffProof])
  unless hs.isEmpty do
    let new : Array Hypothesis := (ds.zip ws).map fun (d,w) =>
      { userName := d.userName, type := w.stop, value := w.cast d.toExpr }
    let (_, goal') ← goal.assertHypotheses new
    goal ← goal'.tryClearMany hs
  replaceMainGoal (goal :: sides.toList)

@[tactic foamTac, tactic defoamTac]
def evalFoam : Tactic
  | `(tactic| foam $as:foamArgs $[$loc:location]?) => act none as loc
  | `(tactic| defoam $g $as:foamArgs $[$loc:location]?) => act (some g) as loc
  | _ => throwUnsupportedSyntax

def prove (g? : Option Term) (args : TSyntax ``foamArgs) (p : Syntax) : TermElabM Expr := do
  let h ← completeTerm p
  let (ws, sides) ← process g? args #[← inferType h]
  unless sides.isEmpty do throwError "+side unsupported in foam term"
  let some w := ws[0]? | throwError "missing foam result"
  return w.cast h

@[term_elab foamTerm, term_elab defoamTerm]
def elabFoam : Term.TermElab
  | `(foam% $as:foamArgs => $p), _ => prove none as p
  | `(defoam% $g $as:foamArgs => $p), _ => prove (some g) as p
  | _, _ => throwUnsupportedSyntax

end OAI.NumberTheory.RankCircuits.Foam
