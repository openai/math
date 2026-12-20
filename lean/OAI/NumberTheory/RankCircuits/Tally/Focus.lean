module

public import OAI.NumberTheory.RankCircuits.Tally.Core

/-!
# Pulling sums outward
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.Tally.Engine

open Lean Meta

/-- Look for the leftmost sum (right-product-first with `+right`). -/
partial def discover? (e : Expr) : M (Option Op) :=
  memo State.discover (fun st v => { st with discover := v }) e do
    let e ← head e
    match ← arith e with
    | .neg x | .bin .div x _ => discover? x
    | .bin k x y =>
      let (x,y) := if k == .mul && (← cfg).right then (y,x) else (x,y)
      if let some t ← discover? x then return some t
      discover? y
    | _ =>
      if let .app op _ := e then loadOp? op
      else return none

/-- When we have a product, try pulling through either factor. -/
def productChoice (t : Op) (pull : Expr → M (Option Cert)) (x y : Expr) :
    M (Option Cert) := do
  if (← cfg).right then
    if let some b ← pull y then return some (t.mulLeft x b)
    return (← pull x).map (t.mulRight y)
  else
    if let some a ← pull x then return some (t.mulRight y a)
    return (← pull y).map (t.mulLeft x)

/-- Recognize a multiple of the mass as a sum. Fallback to `force`.
Does not create side conditions.
-/
partial def multiple? (t : Op) (e : Expr) : M (Option Cert) :=
  memo State.force (fun st v => { st with force := v }) (t.op,e) do
    let e ← head e
    if ← isZero t.s e then return some t.zero
    if ← same e t.mass then return some t.massCert
    match ← arith e with
    | .neg x => return (← multiple? t x).map t.neg
    | .bin .div x y => return (← multiple? t x).map (t.div y)
    | .bin .mul x y => productChoice t (multiple? t) x y
    | .bin k x y =>
      let some a ← multiple? t x | return none
      return (← multiple? t y).map (t.plus (k == .sub) a)
    | _ => return none

/-- Try to pull a constant into a sum. -/
def force (t : Op) (e : Expr) : M Cert := do
  if t.isProb then return ← t.prob e
  if let some a ← multiple? t e then return a
  if (← cfg).prob then return ← t.prob e
  if (← cfg).normalize then return ← t.normalized e
  throwError "tally: could not pull{indentExpr e}\nas sum for{indentExpr t.op}\n\
    (mass not one; to pull constants via division by mass use `+normalize`)"

/-- We encounter another registered sum during focus; maybe go inside
and (only on finding a sum inside) require `Exchange`. -/
def through? (t u : Op) (pull : Expr → M (Option Cert)) (g : Expr) :
    M (Option Cert) := do
  let result ← scopedVar u.i fun j => do
    let some a ← pull (mkApp g j) | return none
    let f := fn u.i ((a.family t).abstract #[j])
    let h := fn u.i (a.pf.abstract #[j])
    return some (f,h)
  let some (f,h) := result | return none
  let form n :=
    mkAppN (mkConst n [t.s.u,t.v,u.v]) #[t.s.K,t.s.inst,t.i,u.i,t.op,t.inst,u.op]
  let inst ← settled (← synthInstance (form ``Exchange))
  let sideFn ← exposeProj (mkApp (form ``Exchange.Side) inst)
  let side ← need (mkApp sideFn f)
  let body := u.apply (mkApp2 f (.bvar 0) (.bvar 1)).headBeta
  let pf := mkAppN (form ``Sums.exchange) #[inst,f,g,h,side]
  return some ⟨body, mkApp u.op g, pf⟩

def seekOther (t : Op) (pull : Expr → M (Option Cert)) (e : Expr) :
    M (Option Cert) := do
  let .app op g := e | return none
  if ← hasType op (opType t.s.K t.i) then
    if ← same op t.op then return some (← t.selfCert (mkApp g (.bvar 0)).headBeta)
  if (← cfg).swap then
    if let some u ← loadOp? op then return ← through? t u pull g
  return none

/-- Look for an occurrence of `t` to pull. Committed choice. -/
partial def seek? (t : Op) (e : Expr) : M (Option Cert) :=
  memo State.seek (fun st v => { st with seek := v }) (t.op,e) do
    let e ← head e
    match ← arith e with
    | .neg x => return (← seek? t x).map t.neg
    | .bin .div x y => return (← seek? t x).map (t.div y)
    | .bin .mul x y => productChoice t (seek? t) x y
    | .bin k x y =>
      let a? ← seek? t x
      let b? ← seek? t y
      if a?.isNone && b?.isNone then return none
      let a ← match a? with
        | some a => pure a
        | none => force t x
      let b ← match b? with
        | some b => pure b
        | none => force t y
      return some (t.plus (k == .sub) a b)
    | _ => seekOther t (seek? t) e

/-- Pull `e` into `t` (expression of type `t.s.K`, `t.s` from `scalars`). -/
def pull (t : Op) (e : Expr) : M Cert := do
  if let some a ← seek? t e then return a
  force t e

structure Implication where
  premise : Expr
  conclusion : Expr
  /-- Proof function from premise to conclusion. -/
  rule : Expr

def flipOrder? (R : Expr) : Option Expr := do
  let n ←
    if R.isAppOfArity ``GE.ge 2 then some ``LE.le
    else if R.isAppOfArity ``GT.gt 2 then some ``LT.lt
    else none
  return mkAppN (mkConst n R.getAppFn.constLevels!) R.getAppArgs

def liftInst (t : Op) (R : Expr) (full : Option Bool := some false) : MetaM (Expr × Expr) := do
  if full != some false then
    let ty := t.form ``Ascend #[R,toExpr true]
    if let .some v ← trySynthInstance ty then return (toExpr true, ← settled v)
    if full == some true then throwError "no full tally lift instance:{indentExpr ty}"
  let ty := t.form ``Ascend #[R,toExpr false]
  match ← trySynthInstance ty with
  | .some v => return (toExpr false, ← settled v)
  | _ =>
    if ← same R t.s.eq then return (toExpr false, t.form ``ascendEq)
    throwError "no tally lift instance:{indentExpr ty}"

partial def exposeQuantifiers (e : Expr) : MetaM Expr := withIncRecDepth do
  let e ← head e
  if let .forallE _ d b bi := e then
    return e.updateForall! bi d (← exposeQuantifiers b)
  return e

/-- Given two certificates, implication from pointwise (or along) to
summed comparison. `R` a relation on the scalar type. -/
def ascend (t : Op) (R : Expr) (a b : Cert) (along : Bool)
    (full : Option Bool := some false) : M Implication := do
  let (R,a,b) :=
    if let some R' := flipOrder? R then (R',b,a) else (R,a,b)
  let (isFull, inst) ← liftInst t R full
  let side ← need (← exposeProj (t.form ``Ascend.Side #[R,isFull,inst]))
  let rule := t.form (if along then ``Sums.along else ``Sums.pointwise)
    #[R,isFull,inst,a.family t,a.val,b.family t,b.val,a.pf,b.pf,side]
  let body := mkApp2 R a.body b.body
  let premise ←
    if along then
      let quant ← settled (← exposeProj (t.form ``Ascend.Along #[R,isFull,inst]))
      liftM <| exposeQuantifiers (mkApp quant (fn t.i body))
    else pure <| mkForall `i .default t.i body
  return { premise, conclusion := mkApp2 R a.val b.val, rule }

/-- Core of `focus_sum` at `R x y`. Expects a relation on the scalar type,
and operands of that type. -/
def focus (R x y : Expr) (op? : Option Expr := none) : M Implication := do
  let t ←
    if let some op := op? then loadOp op
    else if let some t ← discover? x then pure t
    else if let some t ← discover? y then pure t
    else throwError "no tally operator found (may specify as `[op]`)"
  ascend t R (← pull t x) (← pull t y) ((← cfg).ae || (← cfg).full) (some (← cfg).full)

end OAI.NumberTheory.RankCircuits.Tally.Engine
