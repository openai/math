module
public import OAI.Tactic.RelationalAlgebra.Step.Inverse

public import OAI.Tactic.RelationalAlgebra.Step.Segment

/-!
# Guard discharge for equational proof DAGs

A step in a scalar proof can open a subproof under an extra hypothesis,
deriving a fact by contradiction (`Step.refute`). To generate a Lean
proof while preserving DAG sharing, we don't insert lambdas at these
steps. We hoist assumptions out, transforming the proof into a
lambda-free applicative expression. This avoids duplication induced by
variable binding and shifting.

`Fact` represents a derivation which may still depend on such extra
hypotheses; its *guard* records this dependency set as a conjunction.
An ordinary step combines several prior facts. We merge their guards,
weaken each fact to this combined guard, and apply the step pointwise,
building a new fact. Refutation removes a hypothesis from the guard.

Empty guards are represented by just the plain unguarded proofs.
-/

public section
namespace OAI.Tactic.RelationalAlgebra.Compiler.Render

-- Implication as an app (to avoid shifting the consequent)
abbrev Imp (a b : Prop) := a → b

namespace Comb

-- Applicative lifting.
theorem map (g a b : Prop) (f : a → b) (x : g → a) (h : g) : b :=
  f (x h)

theorem ap (g a b : Prop) (f : g → Imp a b) (x : g → a) (h : g) : b :=
  f h (x h)

theorem pure (g a : Prop) (x : a) (_ : g) : a := x

-- Guard inclusion (weaken a single argument).
theorem wk (g g' a : Prop) (proj : g → g') (x : g' → a) (h : g) : a :=
  x (proj h)

theorem keep (h g g' : Prop) (p : g → g') (x : h ∧ g) : h ∧ g' :=
  ⟨x.1, p x.2⟩

theorem skip (h g g' : Prop) (p : g → g') (x : h ∧ g) : g' := p x.2

theorem nil (g : Prop) (_ : g) : True := ⟨⟩

theorem same (g : Prop) (x : g) : g := x

-- Insert the discharged assumption.
theorem refute (x : BitVec 1) (g g' : Prop)
    (push : x = Op.lit 1 1 → g → g')
    (hyp : g' → Op.lit 1 0 = Op.lit 1 1)
    (h : g) : x = Op.lit 1 0 :=
  Step.refute x fun e => hyp (push e h)

theorem ignore (a g : Prop) (_ : a) (h : g) : g := h

theorem insert (a g : Prop) (x : a) (y : g) : a ∧ g := ⟨x, y⟩

theorem under (a h g g' : Prop) (p : a → g → g') (x : a) (y : h ∧ g) : h ∧ g' :=
  ⟨y.1, p x y.2⟩

end Comb

meta section
open Lean

def trueExpr : Expr := mkConst ``True

def mkAndType (a b : Expr) := mkApp2 (mkConst ``And) a b

def mkImpType (a b : Expr) := mkApp2 (mkConst ``Imp) a b

/-- Sorted by hypothesis ID. -/
inductive Guard
  | nil
  | cons (id : Nat) (prop conj : Expr) (tail : Guard)
deriving Inhabited

namespace Guard

def conj : Guard → Expr
  | .nil => trueExpr
  | .cons _ _ c _ => c

def prepend (id : Nat) (prop : Expr) (tail : Guard) : Guard :=
  .cons id prop (mkAndType prop tail.conj) tail

def eq : Guard → Guard → Bool
  | .nil, .nil => true
  | .cons i _ _ a, .cons j _ _ b => i == j && eq a b
  | _, _ => false

private partial def mergeCore (a b : Guard) : Guard :=
  match a, b with
  | .nil, _ => b
  | _, .nil => a
  | .cons i p _ a', .cons j q _ b' =>
    if i < j then prepend i p (mergeCore a' b)
    else if j < i then prepend j q (mergeCore a b')
    else prepend i p (mergeCore a' b')

def merge (a b : Guard) : Guard :=
  if a.eq b then a else mergeCore a b

/-- Under b ⊆ a, projection a → b (none = identity). -/
def project : Guard → Guard → Option Expr
  | .nil, _ => none
  | .cons _ _ conj _, .nil =>
    some (mkApp (mkConst ``Comb.nil) conj)
  | .cons i p _ a, b@(.cons j _ _ b') =>
    if i == j then
      (project a b').map (mkApp4 (mkConst ``Comb.keep) p a.conj b'.conj ·)
    else
      let tail := (project a b).getD (mkApp (mkConst ``Comb.same) a.conj)
      some (mkApp4 (mkConst ``Comb.skip) p a.conj b.conj tail)

/-- Remove a hypothesis, if present, with a proof restoring it. -/
def remove (id : Nat) (prop : Expr) : Guard → Option (Guard × Expr)
  | .nil => none
  | .cons i p _ a =>
    if i > id then none
    else if i == id then
      some (a, mkApp2 (mkConst ``Comb.insert) p a.conj)
    else do
      let (b, push) ← remove id prop a
      return (prepend i p b, mkApp5 (mkConst ``Comb.under) prop p b.conj a.conj push)

end Guard

structure Fact where
  prop : Expr
  deps : Guard
  proof : Expr
deriving Inhabited

namespace Fact

/-- Assumption depending just on itself. -/
def hyp (id : Nat) (prop : Expr) : Fact where
  prop
  deps := .prepend id prop .nil
  proof := mkApp2 (mkConst ``And.left) prop trueExpr

/-- Under deps ⊆ g, guarded proof on g (even if g empty). -/
def asGuarded (g : Guard) (x : Fact) : Expr :=
  if let .nil := x.deps then
    mkApp3 (mkConst ``Comb.pure) g.conj x.prop x.proof
  else if let some proj := g.project x.deps then
    mkApp5 (mkConst ``Comb.wk) g.conj x.deps.conj x.prop proj x.proof
  else x.proof

private def lifted (prop rule : Expr) (args : Array Fact) (g : Guard) : Expr := Id.run do
  let mut tys := #[prop]
  -- tys[k] = rule result type with k arguments still to go
  for j in [1:args.size] do
    tys := tys.push (mkImpType args[args.size - j]!.prop tys.back!)
  let mut e := rule
  for i in [:args.size] do
    let lift := if i == 0 then mkConst ``Comb.map else mkConst ``Comb.ap
    let x := args[i]!
    e := mkApp5 lift g.conj x.prop tys[args.size - i - 1]! e (x.asGuarded g)
  return e

def apply (prop rule : Expr) (args : Array Fact) : Fact :=
  let g := args.foldl (fun g x => g.merge x.deps) Guard.nil
  let proof :=
    if let .nil := g then args.foldl (fun e x => mkApp e x.proof) rule
    else lifted prop rule args g
  ⟨prop, g, proof⟩

def refute (prop : Expr) (id : Nat) (lhs : Expr) (x : Fact) : Fact :=
  let h := mkHolds lhs
  let (g, push) := (x.deps.remove id h).getD
    (x.deps, mkApp2 (mkConst ``Comb.ignore) h x.deps.conj)
  let pf := mkApp5 (mkConst ``Comb.refute) lhs g.conj x.deps.conj push (x.asGuarded x.deps)
  let pf := if let .nil := g then mkApp pf (mkConst ``True.intro) else pf
  ⟨prop, g, pf⟩

end Fact
end
end OAI.Tactic.RelationalAlgebra.Compiler.Render
