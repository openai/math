module

public import OAI.NumberTheory.RankCircuits.Trop.Operations
public meta import OAI.NumberTheory.RankCircuits.Trop.Dag

/-!
Optional expression expansion. We generate sparse linear relations among
terms and auxiliary monomials in terms. These relations are meant to let
the linear solver see ring identities. This isn't saturation under
multiplication; users can add term hints when they want, for example, to
transport an equality along a product.
-/

set_option autoImplicit true

namespace OAI.NumberTheory.RankCircuits.Tropic.Expand

public section

variable (k : Kit) (x y z t r v : k.K)

theorem insOne : 1*x = x := one_mul _
theorem insNil : x*1 = x := mul_one _
theorem insSwap (h : x*t = v) : x*(y*t) = y*v := by rw [← h, mul_left_comm]
theorem insComm : x*y = y*x := mul_comm _ _

theorem root (h : x*y = z) (g : x*y = v) : z = v := h.symm.trans g

theorem add (h : x+y = z) (hx : x*t = r) (hy : y*t = v) :
    r+v = z*t := by rw [← hx, ← hy, ← h, add_mul]

theorem sub (h : z+y = x) (hx : x*t = r) (hy : y*t = v) :
    z*t+v = r := by rw [← hx, ← hy, ← h, add_mul]

theorem mul (h : x*y = z) (hy : y*t = r) (hx : x*r = v) :
    z*t = v := by rw [← h, mul_assoc, hy, hx]

theorem scale (n m : Nat) (h : n • z = m • x) (hx : x*t = v) :
    n • (z*t) = m • v := by
  simp only [nsmul_eq_mul] at *
  rw [← mul_assoc, h, mul_assoc, hx]

end

public meta section

open Lean

private structure Params where
  f : FieldCtx
  one : Var
  recipes : Std.HashMap Nat Dag.Recipe

private def before (ctx : Params) (i j : Nat) : Bool :=
  if ctx.recipes.contains i == ctx.recipes.contains j then i ≥ j
  else ctx.recipes.contains i

private inductive Mon where
  | nil
  | cons (head : Var) (prod : Expr) (tail : Mon)
deriving Inhabited

private def Mon.expr : Mon → Expr
  | .nil => default -- unused
  | .cons _ e _ => e

private def Mon.key : Mon → List Nat
  | .nil => []
  | .cons x _ t => x.idx :: t.key

private def insert (ctx : Params) (x : Var) (m : Mon) : Mon × Expr :=
  match m with
  | .nil =>
    let m' := if x.idx == ctx.one.idx then .nil else Mon.cons x x.e .nil
    (m',mkApp (ctx.f.fn ``insNil) x.e)
  | .cons y e t =>
    if x.idx == ctx.one.idx then
      (m,mkApp (ctx.f.fn ``insOne) e)
    else
      let mul := ctx.f.fn ``Op.mul
      if before ctx x.idx y.idx then
        let p := Lean.mkApp2 mul x.e e
        (.cons x p m,ctx.f.rfl p)
      else
        let (r,pr) := insert ctx x t
        let m' := Mon.cons y (mkApp2 mul y.e r.expr) r
        let h := match t with
          | .nil => mkApp2 (ctx.f.fn ``insComm) x.e y.e
          | _ => mkApp5 (ctx.f.fn ``insSwap) x.e y.e t.expr r.expr pr
        (m',h)

private structure Job where
  z : Var
  recipe : Dag.Recipe
  tail : Mon
  v : Var

private structure State where
  p : Problem
  vars : Std.HashMap (List Nat) Var := {}
  jobs : Array Job := #[]

private abbrev M := StateM State

private def input (a : Input.M α) : M α := modifyGet fun s =>
  let (x,p) := a.run s.p
  (x,{ s with p })

private def emit (r : LinearRow) : M Unit := input (Input.linear r)

private def ensure (ctx : Params) (m : Mon) : M Var := do
  let .cons z e tail := m | return ctx.one
  if let .nil := tail then return z
  let key := m.key
  if let some v := (← get).vars[key]? then return v
  let v ← input (Input.newVar e)
  modify fun s => { s with vars := s.vars.insert key v }
  if let some recipe := ctx.recipes[z.idx]? then
    if key.length ≤ 64 then
      modify fun s => { s with jobs := s.jobs.push { z, recipe, tail, v } }
  return v

private def factor (ctx : Params) (m : Mon) (x : Var) : M (Var × Expr) := do
  let (m',h) := insert ctx x m
  return (← ensure ctx m',h)

private def start (ctx : Params) (z : Var) : M Unit := do
  -- For length one the relation itself is already a linear
  -- equation except in the multiplication case.
  let some (.mul x y h) := ctx.recipes[z.idx]? | return
  let (v,g) ← factor ctx (insert ctx y .nil).1 x
  emit (.eq z v (mkApp6 (ctx.f.fn ``root) x.e y.e z.e v.e h g))

private def runJob (ctx : Params) (job : Job) : M Unit := do
  let ⟨z,recipe,t,v⟩ := job
  let th name (x y : Var) (r s : Expr) (h hx hy : Expr) :=
    mkAppN (ctx.f.fn name) #[x.e,y.e,z.e,t.expr,r,s,h,hx,hy]
  match recipe with
  | .add x y h =>
    let (r,hx) ← factor ctx t x
    let (s,hy) ← factor ctx t y
    emit (.add r s v (th ``add x y r.e s.e h hx hy))
  | .sub x y h =>
    let (r,hx) ← factor ctx t x
    let (s,hy) ← factor ctx t y
    emit (.add v s r (th ``sub x y r.e s.e h hx hy))
  | .mul x y h =>
    let (mid,hy) := insert ctx y t
    let (r,hx) ← factor ctx mid x
    emit (.eq v r (th ``mul x y mid.expr r.e h hy hx))
  | .scale x n m h =>
    let (s,hx) ← factor ctx t x
    let g := mkAppN (ctx.f.fn ``scale)
      #[x.e,z.e,t.expr,s.e,mkRawNatLit n,mkRawNatLit m,h,hx]
    emit (.scale v s n m g)

private def expandAll (ctx : Params) (limit : Nat) : M Unit := do
  for v in (← get).p.vars do start ctx v
  for i in [:limit] do
    let some job := (← get).jobs[i]? | break
    runJob ctx job

def expand (s : Dag.State) (limit : Nat) : Problem :=
  let ctx : Params := ⟨s.p.f,s.p.one,s.recipes⟩
  ((expandAll ctx limit).run {p := s.p}).2.p

end
end OAI.NumberTheory.RankCircuits.Tropic.Expand
