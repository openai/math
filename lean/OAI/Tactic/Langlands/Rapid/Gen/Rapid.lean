module

public import OAI.Tactic.Langlands.Rapid.Gen.Engine
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! # The `eventual_growth` tactic

The tactic computes a "grade" for each real expression: essentially its logarithm,
up to bounded additive error. See `Rapid.Grade` for the space of grades and
`Rapid.Band` for the precise invariant (allows one-sided bounds).

Example:

```lean
open Filter Real
example : ∀ᶠ k : ℕ in atTop,
    exp (-((k : ℝ) ^ (0.8 : ℝ))) < (k : ℝ) ^ (-3.22 : ℝ) := by eventual_growth
```
-/

public meta section

namespace OAI.Tactic.Langlands.Rapid.Gen

open Lean Meta Qq Mathlib.Meta

structure Param where
  α : Expr
  ctx : Expr

variable (c : Param)

def Param.lam (c : Param) (x : Expr) : Expr := mkLambda `k .default c.α x

def Param.pf (c : Param) (n : Name) (xs : Array Expr) : Expr :=
  ap n (#[c.α, c.ctx] ++ xs)

inductive Op where
  | const (x : Expr)
  | param
  | log | loglog
  | add (x y : Expr) (minus : Bool)
  | mul (x y : Expr)
  | div (x y : Expr)
  | inv (x : Expr)
  | neg (x : Expr)
  | pow (x d : Expr) (nat : Bool)
  | sqrt (x : Expr)
  | exp (x : Expr)
  | floor (x : Expr) (ceil : Bool)
  | unknown

def isReal (x : Expr) : Bool := x.consumeMData.isConstOf ``Real

def isParam (x : Expr) : Bool :=
  x.consumeMData == mkBVar 0 || match_expr x with
    | Nat.cast _ _ y => y.consumeMData == mkBVar 0
    | _ => false

def op (x : Expr) : Op := Id.run do
  if !x.hasLooseBVars then return .const x
  if isParam x then return .param
  match_expr (meta := false) x with
  | HAdd.hAdd α β _ _ x y => if isReal α && isReal β then return .add x y false
  | HSub.hSub α β _ _ x y => if isReal α && isReal β then return .add x y true
  | HMul.hMul α β _ _ x y => if isReal α && isReal β then return .mul x y
  | HDiv.hDiv α β _ _ x y => if isReal α && isReal β then return .div x y
  | Neg.neg _ _ x => return .neg x
  | Inv.inv _ _ x => return .inv x
  | HPow.hPow α β _ _ x d =>
    if isReal α && !d.hasLooseBVars then
      if isReal β then return .pow x d false
      if β.consumeMData.isConstOf ``Nat then return .pow x d true
  | Real.sqrt x => return .sqrt x
  | Real.exp x => return .exp x
  | Real.log x =>
    if isParam x then return .log
    match_expr (meta := false) x with
    | Real.log y => if isParam y then return .loglog
    | _ => pure ()
  | Nat.cast _ _ x =>
    match_expr (meta := false) x with
    | Nat.floor α _ _ _ x => if isReal α then return .floor x false
    | Nat.ceil α _ _ _ x => if isReal α then return .floor x true
    | _ => pure ()
  | _ => pure ()
  return .unknown

def invR (x : Q(ℝ)) : Expr := q($x⁻¹)
def castN (x : Q(ℕ)) : Expr := q(($x : ℝ))

/-- Parse exponent expression (with loose bound variable); produce a grade
and proof of `Linear`. -/
partial def linear (z : Expr) : MetaM (Form × Expr) := do
  match op z.headBeta with
  | .const d => return ([], c.pf ``linConst #[d])
  | .param =>
    return ([(.pow one q(show (0:ℝ)<1 from zero_lt_one), one)], c.pf ``linX #[])
  | .log => return ([(.log, one)], c.pf ``linLog #[])
  | .loglog => return ([(.ll, one)], c.pf ``linLl #[])
  | .pow x d nat =>
    if isParam x then
      let t := if nat then castN d else d
      let (o, h) ← numCmp t zero
      let (l, p) ← if o == .gt then
          pure ([(.pow t h, one)], c.pf ``linRpow #[t])
        else do
          let le ← if o == .lt then mkAppM ``le_of_lt #[h] else mkAppM ``le_of_eq #[h]
          pure ([], c.pf ``linBounded #[t, le])
      if !nat then return (l, p)
      return (l, c.pf ``linPow #[form l, d, p])
  | .add x y m =>
    let (l, p) ← linear x
    let (r, t) ← linear y
    let (s, h) ← if m then sub l r else merge l r
    return (s, c.pf (if m then ``linSub else ``linAdd)
      #[c.lam x, c.lam y, form l, form r, form s, p, t, h])
  | .neg x =>
    let (l, p) ← linear x
    let (s, h) := scale minus l
    return (s, c.pf ``linNeg #[c.lam x, form l, form s, p, h])
  | .mul x y =>
    let (d, t, lem) :=
      if !x.hasLooseBVars then (x, y, ``linMul)
      else (y, x, ``linMulR)
    if !d.hasLooseBVars then
      let (l, p) ← linear t
      let (s, h) := scale d l
      return (s, c.pf lem #[c.lam t, form l, form s, d, p, h])
  | .div x d =>
    if !d.hasLooseBVars then
      let (l, p) ← linear x
      let (s, h) := scale (invR d) l
      return (s, c.pf ``linDiv #[c.lam x, form l, form s, d, p, h])
  | _ => pure ()
  throwError "unsupported under exp: {c.lam z}"

def requireStrong (c : Param) (u : Bool) (x : Expr) : MetaM Unit := do
  unless u do throwError "need stronger positivity: {c.lam x}"

/-- Parse a real expression (with loose bound variable);
produce a grade, strength and proof of `Band`. -/
partial def band (z : Expr) : MetaM (Form × Bool × Expr) := do
  match op z.headBeta with
  | .const d =>
    let (u, p) ← Positivity.bestResult d
    return ([], u, c.pf (if u then ``bandConst else ``bandWeak) #[d, p])
  | .param => return ([(.log, one)], true, c.pf ``bandX #[])
  | .log => return ([(.ll, one)], true, c.pf ``bandLog #[])
  | .exp x =>
    let (l, p) ← linear c x
    return (l, true, c.pf ``bandExp #[c.lam x, form l, p])
  | .add x y m =>
    let (l, u, p) ← band x
    let (r, v, t) ← band y
    if m then
      requireStrong c u x
      return (l, true, c.pf ``bandSub
        #[c.lam x, c.lam y, form l, form r, toExpr v, p, t, ← gap r l])
    let (right, h) ← winner l r v
    let pf := c.pf (if right then ``bandAddR else ``bandAdd)
      #[c.lam x, c.lam y, form l, form r, toExpr u, toExpr v, p, t, h]
    if right then return (r, v, pf)
    return (l, u, pf)
  | .mul x y =>
    let (l, u, p) ← band x
    let (r, v, t) ← band y
    let (s, h) ← merge l r
    return (s, u && v, c.pf ``bandMul
      #[c.lam x, c.lam y, form l, form r, form s, toExpr u, toExpr v, p, t, h])
  | .inv x =>
    let (l, u, p) ← band x
    requireStrong c u x
    let (s, h) := scale minus l
    return (s, true, c.pf ``bandInv #[c.lam x, form l, form s, p, h])
  | .div x y =>
    let (l, u, p) ← band x
    let (r, v, t) ← band y
    requireStrong c v y
    let (n, a) := scale minus r
    let (s, h) ← merge l n
    return (s, u, c.pf ``bandDiv
      #[c.lam x, c.lam y, form l, form r, form s, toExpr u, p, t, form n, a, h])
  | .pow x d nat =>
    let (l, u, p) ← band x
    let (s, h) := scale (if nat then castN d else d) l
    if nat then
      return (s, u, c.pf ``bandPow #[c.lam x, form l, form s, toExpr u, d, p, h])
    if u then return (s, u, c.pf ``bandRpow #[c.lam x, form l, form s, d, p, h])
    return (s, u, c.pf ``bandRpowNN
      #[c.lam x, form l, form s, toExpr u, d, p, h, ← Positivity.proveNonneg d])
  | .sqrt x =>
    let (l, u, p) ← band x
    let (s, h) := scale q((1:ℝ)/2) l
    return (s, u, c.pf ``bandSqrt #[c.lam x, form l, form s, toExpr u, p, h])
  | .floor x ceil =>
    let (l, u, p) ← band x
    requireStrong c u x
    return (l, true, c.pf (if ceil then ``bandCeil else ``bandFloor)
      #[c.lam x, form l, p, ← gap [] l])
  | _ => throwError "unsupported expression: {c.lam z}"

def inequality (c : Param) (x y : Expr) (strict : Bool) : MetaM Expr := do
  let (r, v, t) ← band c y
  if !x.hasLooseBVars then
    if ← withReducible <| isDefEq x zero then
      if !strict then return c.pf ``bandNonneg #[c.lam y, form r, toExpr v, t]
      requireStrong c v y
      return c.pf ``bandPos #[c.lam y, form r, t]
  requireStrong c v y
  let (l, u, p) ← band c x
  return c.pf (if strict then ``bandLT else ``bandLE)
    #[c.lam x, c.lam y, form l, form r, toExpr u, p, t, ← gap l r]

def getParam (α : Expr) : MetaM Param := do
  if isReal α then return ⟨α, mkConst ``ofReal⟩
  if α.consumeMData.isConstOf ``Nat then return ⟨α, mkConst ``ofNat⟩
  throwError "expected ℕ or ℝ"

def solve (target : Expr) : MetaM Expr := do
  match_expr (meta := false) target with
  | Filter.Eventually α f _ =>
    let c ← getParam α
    match_expr (meta := false) (mkApp f (mkBVar 0)).headBeta with
    | LE.le β _ x y => if isReal β then return ← inequality c x y false
    | LT.lt β _ x y => if isReal β then return ← inequality c x y true
    | _ => pure ()
  | Filter.Tendsto α β f _ t =>
    if isReal β then
      let c ← getParam α
      let x := mkApp f (mkBVar 0)
      let (l, u, p) ← band c x
      if t.cleanupAnnotations.isAppOf ``Filter.atTop then
        requireStrong c u x
        return c.pf ``bandTop #[f, form l, p, ← gap [] l]
      return c.pf ``bandZero #[f, form l, toExpr u, p, ← gap l []]
  | _ => pure ()
  throwError "expected eventual inequality or Tendsto"

def tactic (g : MVarId) : MetaM Unit := g.withContext do
  let target ← instantiateMVars (← g.getType)
  if target.hasExprMVar then throwError "goal has metavariables"
  let p ← withNewMCtxDepth do
    let p ← instantiateMVars (← solve target)
    if p.hasExprMVar then throwError "incomplete proof"
    check p
    unless (← isDefEq (← inferType p) target) do
      throwError "unexpected instance or filter"
    return p
  g.assign p

/-- Compare positive real expressions by strict growth.

* Goals: `∀ᶠ k : ℕ in atTop, p ≤ q` or `...` with `<`; or `Tendsto` from `atTop` to
  `atTop` or `𝓝 0`. Also works for `k : ℝ`.
* Syntax: `k` (cast to ℝ), `Real.log k`, `+`, `*`, inverse, `/`, `Real.sqrt`,
  natural or real power (e.g. decimal exponent), `Real.exp` of a simpler expression.
  Also subtraction if left side dominates; floor and ceil (ℕ cast back) if
  their argument tends to +∞. Constant subexpressions: strictly positive
  via `positivity` (or just nonnegative where only upper bound needed).
* Inside `exp`: only linear combinations over real constants of `k`,
  powers of `k`, `Real.log k`, `Real.log (Real.log k)`, and constants.
* Exponents/effective coefficients must be comparable by `norm_num` or
  ring normalization and positivity.
* Unfold your definitions before use. -/
elab &"eventual_growth" : tactic => Lean.Elab.Tactic.liftMetaTactic fun g => do
  tactic g
  return []

end OAI.Tactic.Langlands.Rapid.Gen
