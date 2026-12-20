module
public meta import OAI.NumberTheory.RankCircuits.XTrop.Scan

/-! As Trop.Parse; optional Cash hooks after primitives. -/

public meta section
namespace OAI.NumberTheory.RankCircuits.Tropic.X.Scan

open Lean Meta

private def atomic (e : Expr) : M Var := do
  let key ← canonical e
  if let some v := (← get).atoms[key]? then return v
  let v ← dag (Dag.fresh e)
  modify fun s => { s with atoms := s.atoms.insert key v }
  return v

private def readNat? (e : Expr) : M (Option Nat) := do
  if e.isConstOf ``Nat.zero then return some 0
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
def binaryOK (e : Expr) (op : Name) : M Bool := do checkEq e.appFn!.appFn! (← fn op)

/-- Alias with rewrite proof. -/
private def aliasOf (e : Expr) (v : Var) (proof : Expr) : M Var := do
  let z ← dag (Dag.fresh e)
  let h := mkApp3 (← fn ``Op.aliasEq) z.e v.e proof
  modify fun s => {s with extra := s.extra.insert z.idx (.scale v 1 1 h)}
  return z

private def fallback (recK : Expr → M Var) (e : Expr) : M Var := do
  let c ← read
  -- Expose syntax under the outermost operation (e.g., cast).
  if c.flags.cash || !c.flags.toUnfold.isEmpty then
    if let .app f x := e then
      if let some y ← step? c.flags x then return ← recK (mkApp f y)
  if c.flags.cash then
    let tr ← Cash.triggers e
    for rule in tr.rw do
      if let some a ← rule.apply? c.base e then
        let some (_,_,rhs) := a.type.eq? | throwError "xtrop: bad cash rule"
        return ← aliasOf e (← recK rhs) a.pf
    if !tr.facts.isEmpty then
      modify fun s => { s with pending := s.pending.push (.rule e tr.facts) }
  atomic e

private def natural (recK : Expr → M Var) (e nExpr : Expr) : M Var := do
  let some n ← readNat? nExpr | fallback recK e
  if n == 0 then
    if ← checkEq e (← fn ``Op.zero) then dag Dag.zero else fallback recK e
  else if n == 1 then
    if ← checkEq e (← fn ``Op.one) then dag Dag.one else fallback recK e
  else
    let ref := mkApp (← fn ``Op.natural) (mkRawNatLit (n-2))
    if ← checkEq e ref then dag (Dag.natCast e n) else fallback recK e

private def parsePow (recK : Expr → M Var) (e α β x n : Expr) : M Var := do
  unless ← checkK α do return ← fallback recK e
  if ← checkEq β (mkConst ``Nat) then
    if ← binaryOK e ``Op.pow then
      if let some i ← readNat? n then return ← dag (Dag.pow e (← recK x) i)
  else if ← checkEq β (mkConst ``Int) then
    if ← binaryOK e ``Op.zpow then
      if let some i ← readInt? n then return ← dag (Dag.zpow e (← recK x) i)
  fallback recK e

private def parseOp (recK : Expr → M Var) (e : Expr) : M Var := do
  let unary name (x : Expr) (op : Expr → Var → Dag.M Var) : M Var := do
    if ← unaryOK e name then dag (op e (← recK x)) else fallback recK e
  let binary name (x y : Expr) (op : Expr → Var → Var → Dag.M Var) : M Var := do
    unless ← binaryOK e name do return ← fallback recK e
    let x ← recK x
    let y ← recK y
    let z ← dag (op e x y)
    if name == ``Op.sup then labels (·.op z (.max x y))
    if name == ``Op.inf then labels (·.op z (.min x y))
    return z
  let hetero name (α β x y : Expr) op : M Var := do
    if (← checkK α) && (← checkK β) then binary name x y op else fallback recK e
  match_expr e with
    | OfNat.ofNat _ n _ => natural recK e n
    | HAdd.hAdd α β _ _ x y => hetero ``Op.add α β x y Dag.add
    | HSub.hSub α β _ _ x y => hetero ``Op.sub α β x y Dag.sub
    | HMul.hMul α β _ _ x y => hetero ``Op.mul α β x y Dag.mul
    | HDiv.hDiv α β _ _ x y => hetero ``Op.div α β x y Dag.div
    | Neg.neg _ _ x => unary ``Op.neg x Dag.neg
    | Inv.inv _ _ x => unary ``Op.inv x Dag.inv
    | abs _ _ _ x =>
      unless ← unaryOK e ``Op.absolute do return ← fallback recK e
      let x ← recK x
      let z ← dag (Dag.absolute e x)
      labels (·.op z (.abs x))
      return z
    | Add.add _ _ x y => binary ``Op.add x y Dag.add
    | Sub.sub _ _ x y => binary ``Op.sub x y Dag.sub
    | Mul.mul _ _ x y => binary ``Op.mul x y Dag.mul
    | Div.div _ _ x y => binary ``Op.div x y Dag.div
    | Pow.pow α β _ x n => parsePow recK e α β x n
    | Max.max _ _ x y => binary ``Op.sup x y Dag.sup
    | Min.min _ _ x y => binary ``Op.inf x y Dag.inf
    | HPow.hPow α β _ _ x n => parsePow recK e α β x n
    | Nat.cast _ _ n =>
      unless ← unaryOK e ``Op.natCast do return ← fallback recK e
      let some i ← readNat? n | fallback recK e
      dag (Dag.natCast e i)
    | HSMul.hSMul α β _ _ n x =>
      unless (← checkEq α (mkConst ``Nat)) && (← checkK β) do return ← fallback recK e
      unless ← binaryOK e ``Op.nsmul do return ← fallback recK e
      let some i ← readNat? n | fallback recK e
      dag (Dag.nsmul e i (← recK x))
    | _ => fallback recK e

private def seed (e : Expr) : M (Label.Seed Expr) := do
  let c ← read
  if e.isAppOfArity ``Nat.cast 3 then
    if ← unaryOK e ``Op.natCast then return .ofInt c.setup c.f ``G.nat e.appArg!
    return {}
  if e.isAppOfArity ``Int.cast 3 then
    if ← unaryOK e ``G.integerCast then return .ofInt c.setup c.f ``G.int e.appArg!
    return {}
  c.hook.seed e

partial def parseK (e : Expr) : M Var := do
  if let some v := (← get).known[e]? then return v
  withIncRecDepth do
    Lean.Core.checkSystem "xtrop"
    pend e
    let c ← read
    let v ← if let some e' ← step? c.flags e then parseK e'
      else do
        let r ← c.hook.scalar (← depthConfig) e
        for t in r.pend do pend t
        if let some t := r.step? then parseK t
        else parseOp parseK e
    let chain ← if c.flags.triggers then NatChain.record (← get).chain e
      else pure (← get).chain
    modify fun s => { s with known := s.known.insert e v, chain }
    if c.flags.grids then
      let a ← seed e
      if !a.empty then
        let a ← a.elevate parseK
        labels (·.seed v a)
    return v

end OAI.NumberTheory.RankCircuits.Tropic.X.Scan
