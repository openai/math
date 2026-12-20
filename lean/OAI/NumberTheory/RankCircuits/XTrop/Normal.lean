module

public import OAI.NumberTheory.RankCircuits.Trop.Operations
public import OAI.NumberTheory.RankCircuits.Cash.Lemmas
public meta import OAI.NumberTheory.RankCircuits.Trop.Dag
public meta import OAI.NumberTheory.RankCircuits.Cash.Build
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Realize variables of a Trop problem as sparse polynomials.
The linear-image argument needs no monomial indexing proof:
use Cash's Vec polynomial representation and cached addition and
multiplication certifiers on the actual expressions.
-/

set_option autoImplicit true

namespace OAI.NumberTheory.RankCircuits.Tropic.X

@[expose] public section

namespace NF

open Cash.Proof

variable (k : Kit)

abbrev setup : Setup k.K := ⟨k.field, k.order, k.strict⟩

attribute [local instance] setup

theorem one : (1:k.K) = leaf ⟨1,0,0⟩ eps := by simp [leaf,val,eps]

theorem atom (x : k.K) : x = leaf ⟨1,0,0⟩ (pre x 1 eps) := by simp [leaf,val,pre,eps]

theorem add (x y z a b c : k.K)
    (eq : x+y=z) (hx : x=a) (hy : y=b) (h : AddOK a b c) : z=c := by
  rw [← eq,hx,hy]; exact h

theorem sub (x y z a b c : k.K)
    (eq : z+y=x) (hx : x=a) (hy : y=b) (h : AddOK c b a) : z=c := by
  apply add_right_cancel (b:=y)
  rw [eq,hx,hy]; exact Eq.symm h

theorem mul (x y z a b c : k.K)
    (eq : x*y=z) (hx : x=a) (hy : y=b) (h : MulOK a b c) : z=c := by
  rw [← eq,hx,hy]; exact h

theorem scale (x y a b : k.K) (n m i j : Nat)
    (check : ((n+1)*(i+1) == m*(j+1)) = true)
    (eq : (n+1) • y = m • x) (hx : x = a)
    (h : MulOK (leaf ⟨i+1,0,j⟩ eps) a b) : y=b := by
  have c := congrArg (fun z : Nat => (z:k.K)) (eq_of_beq check)
  simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one,hx] at eq
  push_cast at c
  simp [MulOK,leaf,val,eps] at h
  rw [← h]
  apply mul_left_cancel₀ (show (n:k.K) + 1 ≠ 0 from (add_pos_of_nonneg_of_pos
      (Nat.cast_nonneg _) one_pos).ne')
  rw [eq,← mul_assoc,← mul_div_assoc,c,mul_div_cancel_right₀]
  exact (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos).ne'

theorem scaleZero (x y : k.K) (n : Nat)
    (eq : (n+1) • y = (0:Nat) • x) : y = 0 := by
  simp only [nsmul_eq_mul,Nat.cast_zero,zero_mul] at eq
  exact (mul_eq_zero.mp eq).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

theorem powFirst (x : k.K) : x^(1:Nat)=x := pow_one _

theorem powDouble (x : k.K) (n : Nat) (u v : k.K)
    (e : x^n = u) (h : MulOK u u v) : x^(n+n)=v := by
  rw [pow_add,e]; exact h

theorem powStep (x : k.K) (n : Nat) (u v : k.K)
    (e : x^n = u) (h : MulOK u x v) : x^(n+1)=v := by
  rw [pow_succ,e]; exact h

theorem powEnd (x y : k.K) (n : Nat) (a b : k.K)
    (h : x^n = y) (hx : x = a) (p : a^n = b) : y = b := by rw [← h,hx,p]

end NF
end

public meta section

open Lean
open Cash (Vec Build vl)

structure Form where
  v : Var
  poly : Vec
  /-- v.e = interpretation of poly -/
  eq : Build Expr
  degree : Nat
  width : Nat
deriving Inhabited

structure Atlas where
  forms : Array Form
  atoms : Array Expr
deriving Inhabited

namespace Form

private def widthOf (p : Vec) : Nat :=
  p.fold (fun m _ r => max m (max r.num.natAbs.log2 r.den.log2)) 0

def fits (x : Form) : Bool :=
  x.width ≤ 8192 && x.degree ≤ 500000000 && x.poly.size ≤ 512

private def binary (f : FieldCtx) (name : Name) (v : Var) (x y : Form) (h : Expr)
    (p : Vec) (d : Nat) (pf : Build Expr) : Form :=
  let eq := do
    return mkAppN (f.fn name) #[x.v.e, y.v.e, v.e, ← vl x.poly, ← vl y.poly, ← vl p,
      h, ← x.eq, ← y.eq, ← pf]
  ⟨v,p,eq,d,widthOf p⟩

def add (f : FieldCtx) (v : Var) (x y : Form) (h : Expr) : Form :=
  binary f ``NF.add v x y h (x.poly + y.poly) (max x.degree y.degree) (Cash.addOk x.poly y.poly)

def sub (f : FieldCtx) (v : Var) (x y : Form) (h : Expr) : Form :=
  let p := x.poly + -y.poly
  binary f ``NF.sub v x y h p (max x.degree y.degree) (Cash.addOk p y.poly)

def canMul (x y : Form) : Bool :=
  x.poly.size * y.poly.size ≤ 128

def mul (f : FieldCtx) (v : Var) (x y : Form) (h : Expr) : Form :=
  binary f ``NF.mul v x y h (x.poly * y.poly) (x.degree + y.degree) (Cash.mulOk x.poly y.poly)

def scale (f : FieldCtx) (v : Var) (x : Form) (n m : Nat) (h : Expr) : Form :=
  let n' := mkRawNatLit (n-1)
  if m == 0 then ⟨v,0,pure (mkApp4 (f.fn ``NF.scaleZero) x.v.e v.e n' h),0,0⟩
  else
    let r : Rat := m / (n : Rat)
    let p := Vec.scale r x.poly
    let eq := do
      return mkAppN (f.fn ``NF.scale) #[x.v.e, v.e, ← vl x.poly, ← vl p,
        n', mkRawNatLit m, mkRawNatLit (r.num.toNat - 1), mkRawNatLit (r.den - 1),
        Cash.rflTrue, h, ← x.eq, ← Cash.mulOk (.const r) x.poly]
    ⟨v,p,eq,x.degree,widthOf p⟩

private partial def power (f : FieldCtx) (p : Vec) (n : Nat) :
    Vec × Build Expr :=
  if n ≤ 1 then (p, do return mkApp (f.fn ``NF.powFirst) (← vl p))
  else
    let odd := n%2 != 0
    let m := if odd then n-1 else n/2
    let (u,e) := power f p m
    let a := if odd then p else u
    let v := u*a
    (v, do
      let fn := f.fn (if odd then ``NF.powStep else ``NF.powDouble)
      return mkApp6 fn (← vl p) (mkRawNatLit m) (← vl u) (← vl v) (← e)
        (← Cash.mulOk u a))

def pow? (f : FieldCtx) (v : Var) (x : Form) (n : Nat) (h : Expr) : Option Form := do
  guard (x.poly.size ≤ 1 && n ≤ 500000000 && n*x.degree ≤ 500000000 &&
    n*x.width ≤ 4096)
  let (p,pf) := power f x.poly n
  let eq := do
    return mkAppN (f.fn ``NF.powEnd) #[x.v.e, v.e, mkRawNatLit n,
      ← vl x.poly, ← vl p, h, ← x.eq, ← pf]
  return ⟨v,p,eq,x.degree*n,widthOf p⟩

def memo (x : Form) : Form :=
  { x with eq := x.eq.memo (.num `xtrop.form x.v.idx) }

end Form

structure Sheet where
  p : Problem
  recipes : Std.HashMap Nat Dag.Recipe

namespace Atlas

def push (a : Atlas) (x : Form) : Atlas :=
  { a with forms := a.forms.push x.memo }

def pushAtom (a : Atlas) (f : FieldCtx) (v : Var) : Atlas :=
  let x : Form := ⟨v,Vec.var (Cash.Key.atom a.atoms.size),pure (mkApp (f.fn ``NF.atom) v.e),1,0⟩
  { forms := a.forms.push x, atoms := a.atoms.push v.e }

private def step (a : Atlas) (f : FieldCtx) (v : Var) (r : Dag.Recipe) : Option Form := do
  let get (x : Var) := a.forms[x.idx]!
  match r with
  | .add x y h => return Form.add f v (get x) (get y) h
  | .sub x y h => return Form.sub f v (get x) (get y) h
  | .mul x y h =>
    if (get x).canMul (get y) then return Form.mul f v (get x) (get y) h else none
  | .scale x n m h => return Form.scale f v (get x) n m h

def init (s : Sheet) : CoreM Atlas := do
  if s.p.vars.size > 5000 then throwError "xtrop: too many terms"
  let f := s.p.f
  let z : Form := ⟨s.p.zero,0,pure (f.rfl s.p.zero.e),0,0⟩
  let o : Form := ⟨s.p.one,1,pure (f.fn ``NF.one),0,0⟩
  let mut a : Atlas := ⟨#[z,o],#[]⟩
  let mut powers : Std.HashMap Nat (Var × Nat × Expr) := {}
  for r in s.p.mag do
    if let .eq (.pow x v n h) := r then powers := powers.insert v.idx (x,n,h)
  for v in s.p.vars[2:] do
    if let some r := s.recipes[v.idx]? then
      if let some x := a.step f v r then
        if x.fits then
          a := a.push x
          continue
    else if let some (x,n,h) := powers[v.idx]? then
      if let some x := Form.pow? f v a.forms[x.idx]! n h then
        if x.fits then
          a := a.push x
          continue
    a := a.pushAtom f v
  return a

end Atlas

/-- Access reconstruction cache from existing CDCL builder. -/
structure ProofCache where
  world : Cash.World
  ref : IO.Ref Cash.Cache

def ProofCache.eval (pc : ProofCache) (go : Build α) : Builder α := do
  pc.ref.modifyGet (go pc.world)

def Atlas.newCache (a : Atlas) (f : FieldCtx) : CoreM ProofCache := do
  return ⟨⟨⟨f.u,f.type,f.fn ``NF.setup⟩,a.atoms⟩,← IO.mkRef {}⟩

end
end OAI.NumberTheory.RankCircuits.Tropic.X
