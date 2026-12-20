module

public meta import OAI.NumberTheory.RankCircuits.Trop.Attr
public meta import OAI.NumberTheory.RankCircuits.Trop.Dag
public meta import OAI.NumberTheory.RankCircuits.Trop.Canon
public meta import OAI.NumberTheory.RankCircuits.Trop.NatChain

/-!
Surface language parser. We use canonicalization on atomic field terms and
an operation DAG keyed by variable ids on composite terms, with checks that
operations match the field structure.
-/

public meta section

set_option autoImplicit true

namespace OAI.NumberTheory.RankCircuits.Tropic.Parse

open Lean Meta

structure Config where
  zetaDelta : Bool := false
  canon : Bool := true
  canonProp : Bool := false
  canonDepth : Nat := 4
  triggers : Bool := true
  maxRounds : Nat := 4

def step? (cfg : Config) (e : Expr) : MetaM (Option Expr) := do
  let f := e.getAppFn
  match f with
  | .mdata _ g => return some (mkAppN g e.getAppArgs)
  | .letE _ _ val body _ => return some (mkAppN (body.instantiate1 val) e.getAppArgs)
  | .lam .. => return if e.isApp then some e.headBeta else none
  | .fvar id =>
    if cfg.zetaDelta then
      if let some v := (← id.getDecl).value? then
        let v ← instantiateMVars v
        if !v.hasExprMVar then return some (mkAppN v e.getAppArgs)
    return none
  | .const n _ =>
    if [``Growth.Much, ``Growth.AlmostEq, ``Growth.AlmostLE, ``Ne].contains n ||
        (unfolds.getState (← getEnv)).contains n then
      withTransparency .all <| unfoldDefinition? e
    else
      if [``LE.le,``GE.ge,``LT.lt,``GT.gt].contains n && e.getAppNumArgs == 4 then
        if let some k := (e.getArg! 0).getAppFn.constName? then
          if orderUnfold.hasTag (← getEnv) k then
            let r ← withReducibleAndInstances (whnf e)
            if r != e then return some r
      return none
  | _ => return none

/-- Try to synthesize a field context. -/
def field? (type : Expr) : MetaM (Option FieldCtx) := do
  let some u ← getDecLevel? type | return none
  let .some field ← trySynthInstance (mkApp (mkConst ``Field [u]) type) | return none
  let .some order ← trySynthInstance (mkApp (mkConst ``LinearOrder [u]) type) | return none
  -- Require compatibility with these specific field/order instances.
  let strictTy := mkApp3 (mkConst ``Op.Strict [u]) type field order
  let some expanded ← unfoldDefinition? strictTy | return none
  let .some strict ← trySynthInstance expanded | return none
  return some (.mkKit u type field order strict)

inductive Form where
  | un (p : Expr)
  | and (p q : Expr)
  | or (p q : Expr)
  | imp (p q : Expr)
  | iff (p q : Expr)
  | tt | ff
  | eq (type x y : Expr)
  | order (type : Expr) (strict flip : Bool) (op : Name) (x y : Expr)
  | cmp (type g x y : Expr)
  | atom

private def form (e : Expr) : MetaM Form := do
  if let .forallE _ p q _ := e then
    if !q.hasLooseBVars && (← isProp p) then return .imp p q
    return .atom
  return match_expr e with
    | Not p => .un p
    | And p q => .and p q
    | Or p q => .or p q
    | Iff p q => .iff p q
    | True => .tt
    | False => .ff
    | Eq k x y => .eq k x y
    | LE.le k _ x y => .order k false false ``Op.le x y
    | LT.lt k _ x y => .order k true false ``Op.lt x y
    | GE.ge k _ x y => .order k false true ``Op.ge x y
    | GT.gt k _ x y => .order k true true ``Op.gt x y
    | Growth.Grow k _ _ g x y => .cmp k g x y
    | _ => .atom

/-- Guess the carrier from goals/hypotheses in order. -/
partial def inferField? (cfg : Config) (props : List Expr) : MetaM (Option FieldCtx) :=
  go props {} {}
where
  go (props : List Expr) (seen tried : Std.HashSet Expr) : MetaM (Option FieldCtx) := do
    Lean.Core.checkSystem "trop"
    let e::rest := props | return none
    if seen.contains e then return ← go rest seen tried
    let seen := seen.insert e
    if let some e' ← step? cfg e then return ← go (e'::rest) seen tried
    match ← form e with
    | .un p => go (p::rest) seen tried
    | .and p q | .or p q | .iff p q => go (p::q::rest) seen tried
    | .imp p q => go (q::p::rest) seen tried
    | .eq k .. | .order k .. | .cmp k .. =>
      if !tried.contains k then
        if let some f ← field? k then return some f
      go rest seen (tried.insert k)
    | _ => go rest seen tried

structure PropStep where
  rhs : Expr
  iffProof : Expr
  facts : List (Expr × Expr) := []

structure ScalarHookResult where
  /-- Optional new defeq input. -/
  step? : Option Expr := none
  /-- Expressions for additional trigger matches. -/
  pend : List Expr := []

/-- Hooks for derived tactics; e.g., residue-field comparisons. -/
structure Hook where
  prop : Config → Expr → MetaM (Option PropStep) := fun _ _ => pure none
  scalar : Config → Expr → MetaM ScalarHookResult := fun _ _ => pure {}
  /-- Adapt argument terms before solving. -/
  arg : Expr → MetaM Expr := pure

structure Context where
  f : FieldCtx
  config : Config
  hook : Hook := {}

structure State where
  dag : Dag.State
  chain : NatChain.Calls := {}
  parsed : Std.HashMap Expr Lit := {}
  known : Std.HashMap Expr Var := {}
  atoms : Std.HashMap Expr Var := {}
  checks : Std.HashMap (Expr × Expr) Bool := {}
  pending : Array (Expr × Name × Array Name) := #[]

abbrev M := ReaderT Context (StateRefT State Canon.M)

private def dag (t : Dag.M α) : M α :=
  modifyGet fun s =>
    let (x,d) := t.run s.dag
    (x,{ s with dag := d })

private def input (t : Input.M α) : M α := dag (Dag.input t)

private def checkEq (x y : Expr) (mode : TransparencyMode := .instances) : M Bool := do
  if x == y then return true
  -- cache used with one mode per task
  if let some b := (← get).checks[(x,y)]? then return b
  let b ← withTransparency mode (isDefEq x y)
  modify fun s => { s with checks := s.checks.insert (x,y) b }
  return b

private def fn (n : Name) : M Expr := return (← read).f.fn n

private def checkK (x : Expr) : M Bool := do checkEq x (← read).f.type

private def pend (e : Expr) : M Unit := do
  if (← read).config.triggers then
    if let some f := e.getAppFn.constName? then
      if let some ns := (triggers.getState (← getEnv)).find? f then
        modify fun s => { s with pending := s.pending.push (e,f,ns) }

private def canonical (e : Expr) (isProp := false) : M Expr := do
  let c := (← read).config
  if (if isProp then c.canonProp else c.canon) then
    liftM <| Canon.canon c.zetaDelta isProp c.canonDepth e
  else return e

private def atomic (e : Expr) : M Var := do
  let key ← canonical e
  if let some v := (← get).atoms[key]? then return v
  let v ← dag (Dag.fresh e)
  modify fun s => { s with atoms := s.atoms.insert key v }
  return v

private def readNat? (e : Expr) : M (Option Nat) := do
  let some n ← getNatValue? e | return none
  if ← checkEq e (mkRawNatLit n) .default then return some n
  return none

private def readInt? (e : Expr) : M (Option Int) := do
  let some n ← getIntValue? e | return none
  let ctor := match n with
    | .ofNat m => mkApp (mkConst ``Int.ofNat) (mkRawNatLit m)
    | .negSucc m => mkApp (mkConst ``Int.negSucc) (mkRawNatLit m)
  if ← checkEq e ctor .default then return some n
  return none

private def unaryOK (e : Expr) (op : Name) : M Bool := do checkEq e.appFn! (← fn op)
private def binaryOK (e : Expr) (op : Name) : M Bool := do checkEq e.appFn!.appFn! (← fn op)

private def natural (e nExpr : Expr) : M Var := do
  let some n ← readNat? nExpr | atomic e
  if n == 0 then
    if ← checkEq e (← fn ``Op.zero) then dag Dag.zero else atomic e
  else if n == 1 then
    if ← checkEq e (← fn ``Op.one) then dag Dag.one else atomic e
  else
    let ref := mkApp (← fn ``Op.natural) (mkRawNatLit (n-2))
    if ← checkEq e ref then dag (Dag.natCast e n) else atomic e

private def parsePow (recK : Expr → M Var) (e α β x n : Expr) : M Var := do
  unless ← checkK α do return ← atomic e
  if ← checkEq β (mkConst ``Nat) then
    if ← binaryOK e ``Op.pow then
      if let some i ← readNat? n then return ← dag (Dag.pow e (← recK x) i)
  else if ← checkEq β (mkConst ``Int) then
    if ← binaryOK e ``Op.zpow then
      if let some i ← readInt? n then return ← dag (Dag.zpow e (← recK x) i)
  atomic e

private def parseOp (recK : Expr → M Var) (e : Expr) : M Var := do
  let unary name (x : Expr) (op : Expr → Var → Dag.M Var) : M Var := do
    if ← unaryOK e name then dag (op e (← recK x)) else atomic e
  let binary name (x y : Expr) (op : Expr → Var → Var → Dag.M Var) : M Var := do
    if ← binaryOK e name then dag (op e (← recK x) (← recK y)) else atomic e
  let hetero name (α β x y : Expr) op : M Var := do
    if (← checkK α) && (← checkK β) then binary name x y op else atomic e
  match_expr e with
    | OfNat.ofNat _ n _ => natural e n
    | HAdd.hAdd α β _ _ x y => hetero ``Op.add α β x y Dag.add
    | HSub.hSub α β _ _ x y => hetero ``Op.sub α β x y Dag.sub
    | HMul.hMul α β _ _ x y => hetero ``Op.mul α β x y Dag.mul
    | HDiv.hDiv α β _ _ x y => hetero ``Op.div α β x y Dag.div
    | Neg.neg _ _ x => unary ``Op.neg x Dag.neg
    | Inv.inv _ _ x => unary ``Op.inv x Dag.inv
    | abs _ _ _ x => unary ``Op.absolute x Dag.absolute
    | Max.max _ _ x y => binary ``Op.sup x y Dag.sup
    | Min.min _ _ x y => binary ``Op.inf x y Dag.inf
    | HPow.hPow α β _ _ x n => parsePow recK e α β x n
    | Nat.cast _ _ n =>
      unless ← unaryOK e ``Op.natCast do return ← atomic e
      let some i ← readNat? n | atomic e
      dag (Dag.natCast e i)
    | HSMul.hSMul α β _ _ n x =>
      unless (← checkEq α (mkConst ``Nat)) && (← checkK β) &&
          (← binaryOK e ``Op.nsmul) do return ← atomic e
      let some i ← readNat? n | atomic e
      dag (Dag.nsmul e i (← recK x))
    | _ => atomic e

private partial def parseK (e : Expr) : M Var := do
  if let some v := (← get).known[e]? then return v
  withIncRecDepth do
    Lean.Core.checkSystem "trop"
    pend e
    let v ← if let some e' ← step? (← read).config e then parseK e'
      else do
        let r ← (← read).hook.scalar (← read).config e
        for t in r.pend do pend t
        if let some t := r.step? then parseK t
        else parseOp parseK e
    let c ← if (← read).config.triggers then NatChain.record (← get).chain e
      else pure (← get).chain
    modify fun s => { s with known := s.known.insert e v, chain := c }
    return v

private def iffLink (e : Expr) (l : Lit) (proof : Expr) : M Lit := input do
  let a ← Input.atom e
  Input.iffRule a l proof
  return a

private def eqLit (e : Expr) (x y : Var) : M Lit := do
  let z ← dag Dag.zero
  if y.idx == z.idx then return x.zero
  if x.idx == z.idx then
    return ← iffLink e y.zero (mkApp (← fn ``Op.eqZero) y.e)
  let d ← dag (Dag.diff x y)
  iffLink e d.zero (mkApp2 (← fn ``Op.eqSub) x.e y.e)

private def leLit (e : Expr) (x y : Var) : M Lit := do
  let z ← dag Dag.zero
  if y.idx == z.idx then return x.np
  if x.idx == z.idx then return y.nn
  let d ← dag (Dag.diff x y)
  iffLink e d.np (mkApp2 (← fn ``Op.leSub) x.e y.e)

private def ordLit (e : Expr) (strict : Bool) (x y : Var) : M Lit := do
  if !strict then return ← leLit e x y
  let l ← leLit (mkApp2 (← fn ``Op.le) y.e x.e) y x
  iffLink e l.flip (mkApp2 (← fn ``Op.ltNot) x.e y.e)

private def parseScale (g : Expr) : M Scale := do
  -- Avoid a cost variable for the default scale 2.
  if g.isAppOfArity ``OfNat.ofNat 3 && (g.getArg! 1).rawNatLit? == some 2 then
    if ← checkEq g (mkApp (← fn ``Op.natural) (mkRawNatLit 0)) then
      pend g
      return (← get).dag.p.unitScale
  input (Input.scaleFor (← parseK g))

private def propBin (e p q : Expr) (a b : Lit) (kind : Form) : Input.M Lit := do
  let c ← Input.atom e
  let rule n := mkApp2 (mkConst n) p q
  match kind with
  | .and .. =>
    Input.fact #[c] a (rule ``And.left)
    Input.fact #[c] b (rule ``And.right)
    Input.fact #[a,b] c (rule ``And.intro)
    Input.choice c.flip #[a.flip,b.flip]
  | .or .. =>
    Input.fact #[a] c (rule ``Or.inl)
    Input.fact #[b] c (rule ``Or.inr)
    Input.fact #[c,a.flip] b (rule ``Op.orElim)
    Input.choice c #[a,b]
  | .imp .. =>
    Input.fact #[a.flip] c (rule ``Op.impLeft)
    Input.fact #[b] c (rule ``Op.impRight)
    Input.fact #[c,a] b (rule ``Op.impApp)
    Input.choice c #[a.flip,b]
  | _ => -- iff
    Input.fact #[c,a] b (rule ``Iff.mp)
    Input.fact #[c,b] a (rule ``Iff.mpr)
    Input.fact #[a,b] c (rule ``Op.iffPos)
    Input.fact #[a.flip,b.flip] c (rule ``Op.iffNeg)
    Input.choice c #[a,a.flip]
    Input.choice c.flip #[a,a.flip]
  return c

private def parseForm (recP : Expr → M Lit) (e : Expr) : M Lit := do
  let atomic : M Lit := do
    let key ← canonical e true
    if let some l := (← get).parsed[key]? then return l
    input (Input.atom e)
  let kind ← form e
  match kind with
  | .tt =>
    let l ← atomic
    input <| Input.unit l (mkConst ``True.intro)
    return l
  | .ff =>
    let l ← atomic
    input <| Input.unit l.flip (lam #[mkConst ``False] (mkBVar 0))
    return l
  | .un p =>
    let a ← recP p
    iffLink e a.flip (mkApp (mkConst ``Iff.refl) e)
  | .and p q | .or p q | .imp p q | .iff p q =>
    input <| propBin e p q (← recP p) (← recP q) kind
  | .eq k x y =>
    if ← checkK k then eqLit e (← parseK x) (← parseK y)
    else atomic
  | .order k strict flip op x y =>
    if (← checkK k) && (← binaryOK e op) then
      let x ← parseK x
      let y ← parseK y
      if flip then ordLit e strict y x else ordLit e strict x y
    else atomic
  | .cmp k g x y =>
    if (← checkK k) && (← checkEq e.appFn!.appFn!.appFn! (← fn ``Op.cmp)) then
      input <| Input.inputCmp (← parseScale g) (← parseK x) (← parseK y)
    else atomic
  | .atom => atomic

private partial def parseP (e : Expr) : M Lit := do
  if let some l := (← get).parsed[e]? then return l
  withIncRecDepth do
    Lean.Core.checkSystem "trop"
    pend e
    let l ← if let some e' ← step? (← read).config e then parseP e'
      else if let some r ← (← read).hook.prop (← read).config e then do
        let l ← iffLink e (← parseP r.rhs) r.iffProof
        modify fun s => { s with parsed := s.parsed.insert e l }
        for (p,h) in r.facts do
          input <| Input.unit (← parseP p) h
        pure l
      else parseForm parseP e
    modify fun s => { s with parsed := s.parsed.insert e l }
    return l

private def process (goal goalNeg : Expr) (facts : Array (Expr × Expr))
    (hints : Array Expr) : M Dag.State := do
  input <| Input.unit (← parseP goal).flip goalNeg
  for (p,h) in facts do
    input <| Input.unit (← parseP p) h
  for x in hints do
    unless ← checkK (← inferType x) do
      throwError "trop: hint {x} should have type {(← read).f.type}"
    discard <| parseK x
  for _ in [:(← read).config.maxRounds] do
    let todo ← modifyGet fun s => (s.pending,{s with pending := #[]})
    if todo.isEmpty then break
    for (e,f,ns) in todo do
      for n in ns do
        if let some (h,pat) ← trigger? e f n then
          let p ← instantiateMVars (← inferType h)
          if !p.hasExprMVar then
            input <| Input.unit (← parseP p) h
            -- The instantiated pattern is defeq but may parse differently
            -- from the trigger (atom canonicalization isn't complete).
            -- Include equality (or iff) in case the difference matters.
            if e != pat then
              let (q,r) ← if ← isProp e then
                pure (mkApp2 (mkConst ``Iff) e pat, mkApp (mkConst ``Iff.refl) e)
              else
                pure (← mkEq e pat, ← mkEqRefl e)
              input <| Input.unit (← parseP q) r
  for (p,h) in (← NatChain.facts (← get).chain) do
    input <| Input.unit (← parseP p) h
  return (← get).dag

def run (ctx : Context) (powCutoff : Nat) (goal goalNeg : Expr) (facts : Array (Expr × Expr))
    (hints : Array Expr) : MetaM Dag.State :=
  ((process goal goalNeg facts hints ctx).run' { dag := Dag.init ctx.f powCutoff }).run' {}

end OAI.NumberTheory.RankCircuits.Tropic.Parse
