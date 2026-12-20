module

public import OAI.NumberTheory.RankCircuits.Trop.MagCert
public meta import Lean.Meta.Basic

/-!
Proof term builder common to conflict certificates.
-/

public meta section

namespace OAI.NumberTheory.RankCircuits.Tropic

open Lean

structure FieldCtx where
  u : Level
  type : Expr
  kit : Expr
deriving Inhabited

def FieldCtx.mkKit (u : Level) (type field order strict : Expr) : FieldCtx :=
  { u, type, kit := mkApp4 (mkConst ``Kit.mk [u]) type field order strict }

def FieldCtx.fn (f : FieldCtx) (name : Name) : Expr :=
  mkApp (mkConst name [f.u]) f.kit

def FieldCtx.rfl (f : FieldCtx) (x : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [mkLevelSucc f.u]) f.type x

def atomBool (v : Bool) : Expr :=
  if v then mkConst ``Bool.true else mkConst ``Bool.false

/-- Lambda with closed domain types, no dependencies. -/
def lam (types : Array Expr) (body : Expr) : Expr :=
  types.foldr (fun ty e => mkLambda `h .default ty e) body

namespace Builder

structure Context extends FieldCtx where
  /-- Placeholders for the packing base and variable environment bundle. -/
  q : Expr
  basis : Expr

structure State where
  coords : Std.HashMap Expr Nat := {}
  vars : Array Expr := #[]
  mass : Nat := 1

end Builder

abbrev Builder := ReaderT Builder.Context (StateRefT Builder.State CoreM)

namespace Builder

private partial def env (f : FieldCtx) (xs : Array Expr) (lo hi : Nat) : Expr :=
  if lo+1 < hi then
    let mid := (lo+hi)/2
    mkApp3 (f.fn ``fork) (mkRawNatLit (mid-1)) (env f xs lo mid) (env f xs mid hi)
  else
    lam #[mkConst ``Nat] xs[lo]!

def run (f : FieldCtx) (go : Builder Expr) : CoreM Expr := do
  let q := mkFVar (← mkFreshFVarId)
  let b := mkFVar (← mkFreshFVarId)
  let (p,s) ← (go { toFieldCtx := f, q := q, basis := b }).run {}
  if s.vars.isEmpty then
    if p.containsFVar b.fvarId! || p.containsFVar q.fvarId! then
      throwError "trop: missing packing variables"
    return p
  -- Keep reduction and certificate size reasonable.
  if s.vars.size > 100000 || s.vars.size * ((s.mass+1).log2 + 1) > 500000 then
    throwError "trop: would need very large packing codes"
  let base := mkRawNatLit (s.mass+1)
  let basis := mkApp2 (f.fn ``Basis.mk) base (env f s.vars 0 s.vars.size)
  return p.replaceFVars #[q,b] #[base,basis]

def Context.withBasis (c : Context) (name : Name) : Expr :=
  mkApp (c.fn name) c.basis

def Context.qProof (c : Context) : Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) c.q

end Builder

structure Code where
  e : Expr
  mass : Nat
deriving Inhabited

namespace Code

def zero : Code := ⟨mkConst ``Pack.zero, 0⟩
def plus (x y : Code) : Code := ⟨mkApp2 (mkConst ``Pack.plus) x.e y.e, x.mass+y.mass⟩
def swap (x : Code) : Code := ⟨mkApp (mkConst ``Pack.swap) x.e, x.mass⟩
def times (x : Code) (n : Nat) : Code :=
  ⟨mkApp2 (mkConst ``Pack.times) x.e (mkRawNatLit n), n*x.mass⟩
def signed (x : Code) (minus : Bool) : Code := if minus then x.swap else x

-- Caller has verified coefficient balance.
def check (x : Code) : Builder Expr := do
  modify fun s => { s with mass := max s.mass x.mass }
  let c ← read
  let h := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (atomBool true)
  return mkApp4 (c.withBasis ``checked) x.e c.q c.qProof h

end Code

structure Cert where
  code : Code
  proof : Expr
deriving Inhabited

def Cert.args (x : Cert) (fn : Expr) : Expr := mkApp2 fn x.code.e x.proof

def Cert.plus (thm : Expr) (x y : Cert) : Cert :=
  ⟨x.code.plus y.code, y.args (x.args thm)⟩

def Cert.neg (thm : Expr) (x : Cert) : Cert :=
  ⟨x.code.swap, x.args thm⟩

def Cert.times (thm : Expr) (x : Cert) (n : Nat) : Cert :=
  if n == 1 then x
  else ⟨x.code.times n, mkApp (x.args thm) (mkRawNatLit n)⟩

partial def Cert.fold? (thm : Expr) (xs : Array Cert) : Option Cert :=
  if xs.isEmpty then none else some (go 0 xs.size)
where
  go (lo hi : Nat) : Cert :=
    if lo+1 < hi then
      let mid := (lo+hi)/2
      Cert.plus thm (go lo mid) (go mid hi)
    else xs[lo]!

structure Place extends Cert where
  x : Expr

def Place.useAt (p : Place) (fn : Expr) : Expr := p.toCert.args (mkApp fn p.x)

def locate (x : Expr) : Builder Place := do
  let i ← modifyGet fun s =>
    if let some i := s.coords[x]? then (i,s) else
    let i := s.vars.size
    (i, { s with coords := s.coords.insert x i, vars := s.vars.push x })
  let i := mkRawNatLit i
  let c ← read
  let w := mkApp2 (mkConst ``Nat.pow) c.q i
  return {
    x, code := ⟨mkApp (mkConst ``Pack.spot) w, 1⟩
    proof := mkApp5 (c.withBasis ``spot_intro) i x c.q (c.toFieldCtx.rfl x) c.qProof }

end OAI.NumberTheory.RankCircuits.Tropic
