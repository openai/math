module

public import OAI.NumberTheory.RankCircuits.Trop.Operations
public meta import OAI.NumberTheory.RankCircuits.Trop.Problem

/-!
Incremental expression-to-constraints translation, and recording of expansion
recipes for optional ring preprocessing.
-/

public meta section

namespace OAI.NumberTheory.RankCircuits.Tropic.Dag

open Lean

/-- An expression z built from earlier expressions. -/
inductive Recipe where
  | add (x y : Var) (h : Expr) -- x+y=z
  | sub (x y : Var) (h : Expr) -- z+y=x
  | mul (x y : Var) (h : Expr)
  | scale (x : Var) (n m : Nat) (h : Expr) -- n*z=m*x

structure Scalar where
  n : Nat
  m : Nat
  h : Expr -- n*z=m*1, n>0

inductive Key where
  | unary (name : Name) (x : Nat)
  | binary (name : Name) (x y : Nat)
  | zpow (x : Nat) (n : Int)
deriving BEq, Hashable

structure State where
  p : Problem
  powCutoff : Nat
  recipes : Std.HashMap Nat Recipe := {}
  private scalar : Std.HashMap Nat Scalar := {}
  private cache : Std.HashMap Key Var := {}

abbrev M := StateM State

private def fn (name : Name) : M Expr := return (← get).p.f.fn name

def input {α : Type} (t : Input.M α) : M α := modifyGet fun s =>
  let (x,p) := t.run s.p
  (x,{ s with p })

def zero : M Var := return (← get).p.zero
def one : M Var := return (← get).p.one

def init (f : FieldCtx) (powCutoff : Nat) : State :=
  let p := Input.init f
  let zr := f.fn ``Op.zeroRow
  let scalar : Std.HashMap Nat Scalar := {}
  let scalar := scalar.insert p.zero.idx ⟨1,0,zr⟩
  let scalar := scalar.insert p.one.idx ⟨1,1,f.fn ``Op.oneRow⟩
  -- Zero variable also has linear constraint from sign, and needs a
  -- recipe in case it occurs in a product.
  let recipes : Std.HashMap Nat Recipe := {}
  { p, powCutoff, scalar, recipes := recipes.insert p.zero.idx (.scale p.one 1 0 zr) }

private def recipe (z : Var) (r : Recipe) : M Unit :=
  modify fun s => { s with recipes := s.recipes.insert z.idx r }

private def getScalar? (x : Var) : M (Option Scalar) := return (← get).scalar[x.idx]?

private def cached (key : Key) (mk : M Var) : M Var := do
  if let some z := (← get).cache[key]? then return z
  let z ← mk
  modify fun s => { s with cache := s.cache.insert key z }
  return z

private def scaling (z x : Var) (n m : Nat) (h : Expr) : M Unit := do
  input <| Input.linear (.scale z x n m h)
  recipe z (.scale x n m h)
  let some c ← getScalar? x | return
  let d : Scalar ← if x.idx == (← one).idx then pure ⟨n,m,h⟩
    else do
      let proof := mkAppN (← fn ``Op.chain) #[z.e,x.e,mkRawNatLit n,mkRawNatLit m,
        mkRawNatLit c.n,mkRawNatLit c.m,h,c.h]
      pure ⟨n*c.n,m*c.m,proof⟩
  if d.n.log2 ≤ 2048 && d.m.log2 ≤ 2048 then
    modify fun s => { s with scalar := s.scalar.insert z.idx d }
    let nd := mkRawNatLit (d.n-1)
    if d.m == 0 then
      let th := mkApp3 (← fn ``Op.scaleZero) z.e nd d.h
      input <| Input.unit z.zero th
    else
      let th := mkApp4 (← fn ``Op.scalePos) z.e nd (mkRawNatLit (d.m-1)) d.h
      input <| Input.unit z.np.flip th

private def aliasOf (z x : Var) (h : Expr) : M Unit := do
  scaling z x 1 1 (mkApp3 (← fn ``Op.aliasEq) z.e x.e h)

private def reflo (x : Var) : M Expr := return (← get).p.f.rfl x.e

private def minus (z x y : Var) (h : Expr) : M Unit := do
  input <| Input.linear (.add z y x h)
  recipe z (.sub x y h)

private def productBy (s : Scalar) (z x y : Var) (h : Expr) : M Unit := do
  let th := mkAppN (← fn ``Op.scaleMul)
    #[x.e,y.e,z.e,mkRawNatLit s.n,mkRawNatLit s.m,h,s.h]
  scaling z y s.n s.m th

private def product (z x y : Var) (h : Expr) : M Unit := do
  if let some s ← getScalar? x then productBy s z x y h
  else if let some s ← getScalar? y then
    productBy s z y x (mkApp4 (← fn ``Op.flipMul) x.e y.e z.e h)
  else
    input <| Input.mul x y z h
    recipe z (.mul x y h)

def fresh (e : Expr) : M Var := input (Input.newVar e)

-- Nat cast (also applies to OfNat ≥ 2).
def natCast (e : Expr) (n : Nat) : M Var := cached (.unary ``Op.natCast n) do
  let z ← fresh e
  scaling z (← one) 1 n (mkApp (← fn ``Op.castRow) (mkRawNatLit n))
  return z

def nsmul (e : Expr) (n : Nat) (x : Var) : M Var := cached (.binary ``Op.nsmul n x.idx) do
  let z ← fresh e
  scaling z x 1 n (mkApp2 (← fn ``Op.nsmulRow) x.e (mkRawNatLit n))
  return z

def add (e : Expr) (x y : Var) : M Var := cached (.binary ``Op.add x.idx y.idx) do
  let z ← fresh e
  let h ← reflo z
  input <| Input.linear (.add x y z h)
  recipe z (.add x y h)
  return z

def neg (e : Expr) (x : Var) : M Var := cached (.unary ``Op.neg x.idx) do
  let z ← fresh e
  minus z (← zero) x (mkApp (← fn ``Op.negRow) x.e)
  return z

def sub (e : Expr) (x y : Var) : M Var := cached (.binary ``Op.sub x.idx y.idx) do
  let z ← fresh e
  minus z x y (mkApp2 (← fn ``Op.subRow) x.e y.e)
  return z

def diff (x y : Var) : M Var := do sub (mkApp2 (← fn ``Op.sub) x.e y.e) x y

def mul (e : Expr) (x y : Var) : M Var := cached (.binary ``Op.mul x.idx y.idx) do
  let z ← fresh e
  product z x y (← reflo z)
  return z

def inv (e : Expr) (x : Var) : M Var := cached (.unary ``Op.inv x.idx) do
  let z ← fresh e
  if let some c ← getScalar? x then
    let n := mkRawNatLit (c.n-1)
    if c.m == 0 then
      let h := mkApp3 (← fn ``Op.scaleZero) x.e n c.h
      scaling z (← one) 1 0 (mkApp2 (← fn ``Op.invZero) x.e h)
    else
      let h := mkApp4 (← fn ``Op.scaleInv) x.e n (mkRawNatLit (c.m-1)) c.h
      scaling z (← one) c.m c.n h
  else
    let h ← reflo z
    input <| Input.inv x z h
  return z

private def invert (x : Var) : M Var := do inv (mkApp (← fn ``Op.inv) x.e) x

def div (e : Expr) (x y : Var) : M Var := cached (.binary ``Op.div x.idx y.idx) do
  let r ← invert y
  let z ← fresh e
  product z x r (mkApp2 (← fn ``Op.divRow) x.e y.e)
  return z

private def powExpr (x : Var) (n : Nat) : M Expr :=
  return mkApp2 (← fn ``Op.pow) x.e (mkRawNatLit n)

partial def pow (e : Expr) (x : Var) (n : Nat) : M Var :=
  cached (.binary ``Op.pow x.idx n) do
    if n == 0 then
      let z ← fresh e
      aliasOf z (← one) (mkApp (← fn ``Op.powZero) x.e)
      return z
    if n == 1 then
      let z ← fresh e
      aliasOf z x (mkApp (← fn ``Op.powOne) x.e)
      return z
    if n ≤ (← get).powCutoff then
      if n == 2 then
        let z ← fresh e
        product z x x (mkApp (← fn ``Op.powTwo) x.e)
        return z
      let l := n / 2
      let r := n-l
      let a ← pow (← powExpr x l) x l
      let b ← pow (← powExpr x r) x r
      let z ← fresh e
      product z a b (mkApp3 (← fn ``Op.powSplit) x.e (mkRawNatLit l) (mkRawNatLit r))
      return z
    let z ← fresh e
    let h ← reflo z
    input <| Input.pow x z n h
    return z

def zpow (e : Expr) (x : Var) (n : Int) : M Var := cached (.zpow x.idx n) do
  let w ← pow (← powExpr x n.natAbs) x n.natAbs
  let (v,h) ← match n with
    | .ofNat m => pure (w,mkApp2 (← fn ``Op.zpowNat) x.e (mkRawNatLit m))
    | .negSucc m => pure ((← invert w),mkApp2 (← fn ``Op.zpowNeg) x.e (mkRawNatLit m))
  let z ← fresh e
  aliasOf z v h
  return z

private def comp (x y l r : Var) (nnL nnR rule : Name) : M Unit := input do
  Input.unit l.nn (mkApp2 (← Input.fn nnL) x.e y.e)
  Input.unit r.nn (mkApp2 (← Input.fn nnR) x.e y.e)
  Input.fact #[l.nz] r.zero (mkApp2 (← Input.fn rule) x.e y.e)

def sup (e : Expr) (x y : Var) : M Var := cached (.binary ``Op.sup x.idx y.idx) do
  let z ← fresh e
  comp x y (← diff z x) (← diff z y) ``Op.maxX ``Op.maxY ``Op.maxComp
  return z

def inf (e : Expr) (x y : Var) : M Var := cached (.binary ``Op.inf x.idx y.idx) do
  let z ← fresh e
  comp x y (← diff x z) (← diff y z) ``Op.minX ``Op.minY ``Op.minComp
  return z

def absolute (e : Expr) (x : Var) : M Var :=
  do sup e x (← neg (mkApp (← fn ``Op.neg) x.e) x)

end OAI.NumberTheory.RankCircuits.Tropic.Dag
