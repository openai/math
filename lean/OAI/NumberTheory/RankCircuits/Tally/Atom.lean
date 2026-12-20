module

public import OAI.NumberTheory.RankCircuits.Tally.Normal

/-!
# Pushing sums inward
-/

public section
namespace OAI.NumberTheory.RankCircuits.Tally.Engine

universe u v

theorem argEq {K : Type u} {ι : Sort v} (S : (ι → K) → K) (f g : ι → K)
    (h : ∀ i, f i = g i) : S f = S g :=
  congrArg S (funext h)

meta section
open Lean Meta

def asConst (t : Op) (e : Expr) : M Cert := do
  if ← isZero t.s e then return t.zero
  if ← t.useProb then return ← t.prob e
  if ← isOne t.s e then return t.massCert
  return t.constant e

def asAtom (t : Op) (e : Expr) : M Cert := do
  t.selfCert ((← head e).abstract #[mkFVar (← index)])

def asScale (t : Op) (op : Scale) (a : Cert) : Cert :=
  match op with
  | .neg => t.neg a
  | .left c => t.mulLeft c a
  | .right c => t.mulRight c a
  | .div c => t.div c a

/-- Linear evaluation, under an index binder (`index`). The operator is
fixed for this binder and came from outside it; result likewise lives in
the context outside that binder (in particular, extracting only constants
and scalars that don't depend on index).

Returns none at an atom, since we don't need its validity unless really
using it in a linear combination.
-/
partial def linear (t : Op) (e : Expr) : M (Option Cert) :=
  memo State.linear (fun st v => { st with linear := v }) e do
    let child (x : Expr) : M Cert := do
      if let some a ← linear t x then return a
      asAtom t x
    let e ← head e
    match ← form e with
    | .const => return some (← asConst t e)
    | .scalar op x => return some (asScale t op (← child x))
    | .plus sub x y => return some (t.plus sub (← child x) (← child y))
    | _ => return none

/-- Congruence followed by linear evaluation, under fresh index `x`.
Result outside `x`. `a` rewrites `f x`. -/
def finishAtomizeSum (t : Op) (f x : Expr) (a : Rewrite) : M Rewrite := do
  let g := fn t.i (a.stop.abstract #[x])
  let w : Rewrite := {
    start := mkApp t.op f
    stop := mkApp t.op g
    pf? := a.pf?.map fun h =>
      mkAppN (mkConst ``argEq [t.s.u,t.v])
        #[t.s.K,t.i,t.op,f,g,fn t.i (h.abstract #[x])]
  }
  match ← linear t a.stop with
  | none => return w
  | some c => return t.s.trans w (t.eq c)

def atomizeSum (visit : Expr → M Rewrite) (t : Op) (f : Expr) : M Rewrite :=
  scopedVar t.i fun x => do
    let e ← head (mkApp f x)
    let a ← if (← cfg).nested then visit e else pure (.rfl e)
    let a ←
      if (← cfg).expand then pure <| t.s.trans a (← normalize a.stop)
      else pure a
    finishAtomizeSum t f x a

def viaPow (s : Scalars) (g y : Expr) (a : Rewrite) : Rewrite :=
  -- `g` has type like `K → ℕ → K`.
  let w := s.unary (fn s.K (mkApp2 g (.bvar 0) y)) a
  { w with start := mkApp2 g a.start y, stop := mkApp2 g a.stop y }

def exponent? (s : Scalars) (g : Expr) : MetaM Bool := do
  unless g.isAppOf ``HPow.hPow || g.isAppOf ``Pow.pow do return false
  let test n := hasType g (arr s.K (arr (mkConst n) s.K))
  if ← test ``Nat then return true
  test ``Int

partial def atomize (e : Expr) : M Rewrite :=
  memo State.atom (fun st v => { st with atom := v }) e do
    let s ← scalars
    let e ← head e
    let .app f y := e | return .rfl e
    if ← hasType f (arr s.K s.K) then
      if let .app g x := f then
        if ← hasType g (arr s.K (arr s.K s.K)) then
          return s.binary g (← atomize x) (← atomize y)
      return s.unary f (← atomize y)
    if let some t ← loadOp? f then return ← atomizeSum atomize t y
    if let .app g x := f then
      if ← exponent? s g then return viaPow s g y (← atomize x)
    return .rfl e

/-- Core of `atom_sum` on a relation. -/
def atomRelation (R x y : Expr) : M Rewrite := do
  let s ← scalars
  return s.map₂ (mkSort 0) (.succ .zero) R (← atomize x) (← atomize y)

end
end OAI.NumberTheory.RankCircuits.Tally.Engine
