module

public import OAI.Tactic.FiniteModel.Front.IR

/-!
# Rigidity inference for auxiliaries

Algorithm: take the conjunction of the rigidity conditions for all inputs of
the gate; under a loop, require the resulting condition to be independent of
its binder (else fall back to False).
-/

public meta section
namespace OAI.Tactic.FiniteModel.Front
open Lean Meta

structure Both where
  prop : Expr
  left  : Expr → Expr
  right : Expr → Expr

def both (a b : Expr) : Both :=
  if a == top then ⟨b, fun _ => ttProof, id⟩
  else if b == top then ⟨a, id, fun _ => ttProof⟩
  else if a == b then ⟨a,id,id⟩
  else ⟨mkAnd a b, fun h => pf ``And.left #[a,b,h], fun h => pf ``And.right #[a,b,h]⟩

structure RInfo where
  atom : Expr
  guard : Expr
  prove : Expr → Expr

def rigidD (c : Ctx) (syms : Array Sym) : D → Option RInfo
  | .lit l => do
    let s := syms[l.id]!
    if s.rigid == bot then none else
    let subst (e : Expr) := e.replaceFVars (vals s.params) l.args
    let a := subst s.atom
    let f := mkAppN (paramsFn s.params s.proof) l.args
    return ⟨signed a l.neg, subst s.rigid, fun h =>
      let k := mkApp f h
      if l.neg then pf ``Pf.rNot #[c.s,c.bind a,k] else k⟩
  | .or x y => do
    let a ← rigidD c syms x
    let b ← rigidD c syms y
    let g := both a.guard b.guard
    return ⟨mkOr a.atom b.atom,g.prop,fun h =>
      pf ``Pf.rOr #[c.s,c.bind a.atom,c.bind b.atom,a.prove (g.left h),b.prove (g.right h)]⟩
  | .guard p x => do
    let a ← rigidD c syms x
    return ⟨mkAnd p a.atom,a.guard,fun h => pf ``Pf.rGuard #[p,c.s,c.bind a.atom,a.prove h]⟩
  | .loop x bounds body => do
    let a ← rigidD c syms body
    if a.guard.containsFVar x.d.fvarId then none else
    return ⟨loopExpr x bounds a.atom,a.guard,fun h =>
      let f := x.bind (c.bind a.atom)
      let k := x.bind (a.prove h)
      if let some (lo,hi) := bounds then
        pf ``Pf.rExr #[c.s,mkRawNatLit x.w,lo,hi,f,k]
      else pf ``Pf.rEx #[c.s,x.d.type,f,k]⟩

def rigidGate (c : Ctx) (syms : Array Sym) (e : Expr) (neg : Bool)
    (d : D) (equiv : Expr) : MetaM (Expr × Expr) := do
  let some a := rigidD c syms d | return (bot,impossible c e)
  let proof ← hyps c.s a.guard none fun h _ =>
    pure <| pf (if neg then ``Pf.rViaNeg else ``Pf.rVia)
      #[c.s,c.bind a.atom,c.bind e,c.bind equiv,a.prove h]
  return (a.guard,proof)

end OAI.Tactic.FiniteModel.Front
