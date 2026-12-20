module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Chords

/-!
# Silk prover: reading terms
-/

public section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

meta section
open Lean Meta

/-- Head beta, zeta, or unfold a reducible definition. -/
def step? (e : Expr) : MetaM (Option Expr) := do
  match e.getAppFn with
  | .mdata _ f => return some (mkAppN f e.getAppArgs)
  | .lam .. =>
    return if e.isApp then some e.headBeta else none
  | .letE _ _ v b _ => return some (mkAppN (b.instantiate1 v) e.getAppArgs)
  | .fvar id =>
    (← id.getDecl).value?.mapM fun f => return mkAppN (← instantiateMVars f) e.getAppArgs
  | .const n _ =>
    if ← isReducible n then unfoldDefinition? e
    else return none
  | _ => return none

@[inline] def equalTypes (t u : Expr) : MetaM Bool :=
  if t == u then pure true else isDefEq t u

def isNat (t : Expr) : MetaM Bool := equalTypes t (mkConst ``Nat)
def isSpan (t : Expr) : Asm Bool := do equalTypes t (← read).span
def isField (t : Expr) : Asm Bool := do equalTypes t (← read).F

/-- Deduplicate opaque terms by defeq against other terms with same head. -/
def reuse (e : Expr) : Asm Expr := do
  let f := match e.getAppFn with
    | .const n _ => mkConst n
    | f => f
  let ts := (← get).cache.opaqueTerms.getD f []
  for t in ts do
    if ← equalTypes e t then return t
  modifyCache fun c => { c with opaqueTerms := c.opaqueTerms.insert f (e::ts) }
  return e

partial def readNat (e : Expr) : Asm Expr := do
  if e.rawNatLit?.isSome then return e
  if let some y := (← get).cache.nat[e]? then return y
  let y ← Core.withIncRecDepth do
    match_expr e with
    | Nat.zero => return mkRawNatLit 0
    | Nat.succ n => return add (← readNat n) (mkRawNatLit 1)
    | OfNat.ofNat _ n _ => readNat n
    | HAdd.hAdd a b _ _ x y =>
      if (← isNat a) && (← isNat b) then return add (← readNat x) (← readNat y)
      else reuse e
    | Nat.add x y => return add (← readNat x) (← readNat y)
    | _ => if let some t ← step? e then readNat t else reuse e
  modifyCache fun c => { c with nat := c.nat.insert e y }
  return y
where
  add x y := mkApp2 (mkConst ``Nat.add) x y

partial def readEl (e : Expr) : Asm El := do
  if let some x := (← get).cache.elem[e]? then return x
  let x ← Core.withIncRecDepth do
    match_expr e with
    | OfNat.ofNat _ n _ =>
      match n.rawNatLit? with
      | some 0 => eZero
      | some 1 => eOne
      | some _ => eNat n
      | none => other e
    | Zero.zero _ _ => eZero
    | One.one _ _ => eOne
    | Nat.cast _ _ n => eNat (← readNat n)
    | Int.cast _ _ n => eInt (← reuse n)
    | Neg.neg _ _ x => eNeg (← readEl x)
    | Inv.inv _ _ x => eInv (← readEl x)
    | HAdd.hAdd a b _ _ x y =>
      if (← isField a) && (← isField b) then eAdd (← readEl x) (← readEl y)
      else other e
    | Add.add _ _ x y => eAdd (← readEl x) (← readEl y)
    | HSub.hSub a b _ _ x y =>
      if (← isField a) && (← isField b) then eSub (← readEl x) (← readEl y)
      else other e
    | Sub.sub _ _ x y => eSub (← readEl x) (← readEl y)
    | HMul.hMul a b _ _ x y =>
      if (← isField a) && (← isField b) then eMul (← readEl x) (← readEl y)
      else other e
    | Mul.mul _ _ x y => eMul (← readEl x) (← readEl y)
    | HDiv.hDiv a b _ _ x y =>
      if (← isField a) && (← isField b) then eDiv (← readEl x) (← readEl y)
      else other e
    | Div.div _ _ x y => eDiv (← readEl x) (← readEl y)
    | HPow.hPow a b _ _ x n =>
      if (← isField a) && (← isNat b) then ePow (← readEl x) (← readNat n)
      else other e
    | _ => if let some t ← step? e then readEl t else other e
  modifyCache fun c => { c with elem := c.elem.insert e x }
  return x
where
  other (e : Expr) : Asm El := do el (← reuse e)

partial def readSpan (e : Expr) : Asm Node := do
  if let some x := (← get).cache.nodes[e]? then return x
  let x ← Core.withIncRecDepth do
    match_expr e with
    | OfNat.ofNat _ n _ =>
      match n.rawNatLit? with
      | some 0 => s0
      | some 1 => s1
      | _ => other e
    | Zero.zero _ _ => s0
    | One.one _ _ => s1
    | Bot.bot _ _ => s0
    | Top.top _ _ => sTop
    | Max.max _ _ a b => sAdd (← readSpan a) (← readSpan b)
    | Min.min _ _ a b => sInf (← readSpan a) (← readSpan b)
    | HAdd.hAdd a b _ _ x y =>
      if (← isSpan a) && (← isSpan b) then sAdd (← readSpan x) (← readSpan y)
      else other e
    | Add.add _ _ x y => sAdd (← readSpan x) (← readSpan y)
    | HMul.hMul a b _ _ x y =>
      if (← isSpan a) && (← isSpan b) then sMul (← readSpan x) (← readSpan y)
      else other e
    | Mul.mul _ _ x y => sMul (← readSpan x) (← readSpan y)
    | HDiv.hDiv a b _ _ x y =>
      if (← isSpan a) && (← isSpan b) then sDiv (← readSpan x) (← readSpan y)
      else other e
    | Div.div _ _ x y => sDiv (← readSpan x) (← readSpan y)
    | HPow.hPow a b _ _ x n =>
      if (← isSpan a) && (← isNat b) then sPow (← readSpan x) (← readNat n)
      else other e
    | Silk.atom _ _ x => return (← readEl x).atom
    | subfield _ _ k => sField (← reuse k)
    | _ => if let some t ← step? e then readSpan t else other e
  modifyCache fun c => { c with nodes := c.nodes.insert e x }
  return x
where
  other (e : Expr) : Asm Node := do node (← reuse e)

end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave
