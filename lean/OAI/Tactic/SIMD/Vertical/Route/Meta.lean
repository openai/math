module

public import OAI.Tactic.SIMD.Vertical.Route.Stripe
public import OAI.Tactic.SIMD.Vertical.Route.Steps
public meta import OAI.Tactic.SIMD.Vertical.Route.Planner
public meta import OAI.Tactic.SIMD.Auxiliary

/-!
Generation of candidate `Vertical.Route` terms for concrete gathers.
-/

namespace OAI.Tactic.SIMD.Vertical.Route

meta section

open Lean

structure Built where
  m : Nat
  n : Nat
  expr : Expr
  deriving Inhabited

def app (name : Name) (args : List Nat) :=
  mkAppN (mkConst name) (args.toArray.map mkBigNat)

def listExpr {α} (name : Name) (f : α → Expr) (xs : List α) : Expr :=
  let ty := mkConst name
  let nil := mkApp (mkConst ``List.nil [.zero]) ty
  let cons := mkApp (mkConst ``List.cons [.zero]) ty
  xs.foldr (fun x ys => mkApp2 cons (f x) ys) nil

def Built.trans (a b : Built) : Built :=
  ⟨a.m, b.n, mkApp2 (app ``Route.trans [a.m,a.n,b.n]) a.expr b.expr⟩

def Op.build : Op → Built
  | .zero m n => ⟨m,n,app ``Route.zero [m,n]⟩
  | .clean n => ⟨n,n,app ``Route.clean [n]⟩
  | .restrict n s => ⟨n,n,app ``Route.restrict [n,s]⟩
  | .resize m n => ⟨m,n,app ``Route.resize [m,n]⟩
  | .down n d => ⟨n,n,app ``Route.down [n,d]⟩
  | .up n d => ⟨n,n,app ``Route.up [n,d]⟩
  | .compact n d s => ⟨n,n,app ``Route.compact [n,d,s]⟩
  | .expand n d s => ⟨n,n,app ``Route.expand [n,d,s]⟩
  | .runs n s => ⟨n,n,app ``Route.runs [n,s]⟩
  | .perm n ctrl =>
    ⟨n,n,mkApp (app ``Route.perm [n]) (listExpr ``Nat mkBigNat ctrl)⟩

/-- Emit a route expression. In particular for
`p := OAI.Tactic.SIMD.Vertical.Route.plan m idx` this is intended to give
a `Route m idx.size` computing gather by indices (OOB gives zero; output
has no high garbage). Kernel checks are needed to use such predictions. -/
public def Plan.expr (p : Plan) : Expr :=
  match p.ops.map Op.build with
  | [] => panic! "empty route"
  | h::t =>
    let e := (t.foldl Built.trans h).expr
    if p.stripes == 1 then e
    else mkApp (app ``Route.stripe [p.m,p.n,p.stripes-1]) e

end

end OAI.Tactic.SIMD.Vertical.Route
