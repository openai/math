module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Waterfall.Rules

/-!
# Preparing waterfall certificates — arithmetic
-/

public meta section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Waterfall

open Lean Meta

def useThm (n : Name) (args : Array Expr) : Expr :=
  mkAppN (mkConst n) args

def refl (ty : Name) (x : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ty) x

def intRefl (i : Int) : Expr := refl ``Int (mkIntLit i)
def yes : Expr := Lean.reflBoolTrue

/-- Sparse Horner form. Except for 0 itself all coefficients along
the spine are nonzero. Each node's coefficient uses strictly earlier
variables. The tail's powers of the current variable are smaller
(and a nonzero tail in earlier variables counts as power 0). If there's
only power 0, we don't make a node. -/
inductive Poly
  | const (q : Rat)
  | node (val x : Expr) (idx : Nat) (i : Int) (a r : Poly)
  deriving Inhabited

namespace Poly

def frac {α} (q : Rat) (f : Expr → Expr → α) : α :=
  f (mkIntLit q.num) (mkNatLit (q.den-1))

def v : Poly → Expr
  | .const q => frac q (mkApp2 (mkConst ``rat))
  | .node val .. => val

instance : BEq Poly := ⟨fun p q => p.v == q.v⟩
instance : Hashable Poly := ⟨fun p => hash p.v⟩

instance (n : Nat) : OfNat Poly n := ⟨.const n⟩

def isZero : Poly → Bool
  | .const q => q == 0
  | _ => false

def isOne : Poly → Bool
  | .const q => q == 1
  | _ => false

def arity : Poly → Nat
  | .node _ _ idx .. => idx + 1
  | _ => 0

def raw (x : Expr) (idx : Nat) (i : Int) (a r : Poly) : Poly :=
  .node (useThm ``Waterfall.node #[x, mkIntLit i, a.v, r.v]) x idx i a r

end Poly

/-- Polynomial together with proof (e.g., of equality from operation
on inputs to the output). -/
structure Out where
  p : Poly
  pf : Expr
  deriving Inhabited

/-- Cons, contracting if necessary. -/
def cons (x : Expr) (idx : Nat) (i : Int) (a r : Poly) : Out :=
  if a.isZero then ⟨r, useThm ``node_zero #[x, mkIntLit i, r.v]⟩
  else if i == 0 && r.isZero then ⟨a, useThm ``node_single #[x, a.v]⟩
  else let p := Poly.raw x idx i a r; ⟨p, refl ``Real p.v⟩

def uncons (x : Expr) (idx : Nat) (p : Poly) : Int × Poly × Poly × Expr := Id.run do
  if let .node _ _ k i a r := p then
    if k == idx then return (i, a, r, refl ``Real p.v)
  return (0, p, 0, useThm ``node_single #[x, p.v])

structure Box where
  x : Expr
  rewrite? : Option Out := none
  lo : Option Out := none
  loNN : Option Expr := none
  loPos : Option Expr := none
  hi : Option Out := none
  nn : Option Expr := none
  pos : Option Expr := none
  deriving Inhabited

/-- Sign certificate (`Tint`). -/
structure Cert where
  strict : Bool
  pf : Expr
  deriving Inhabited

structure Trouble where
  msg : String
  trail : List (Poly × String) := []
  deriving Inhabited

abbrev Answer := Except Trouble Cert

/-- Caches depend on the boxes at variable indices in their input;
boxes once entered aren't modified. -/
structure State where
  boxes : Array Box := #[]
  adds : Std.HashMap (Poly × Poly) Out := {}
  muls : Std.HashMap (Poly × Poly) Out := {}
  pows : Std.HashMap (Poly × Nat) Out := {}
  signs : Std.HashMap (Poly × Bool) Answer := {}
  plains : Std.HashMap (Poly × Bool) (Option Cert) := {}
  norms : Std.HashMap Expr Out := {}

abbrev M := StateRefT State MetaM

def box (idx : Nat) : M Box := return (← get).boxes[idx]!

private def checkRat (q : Rat) : M Unit := do
  if max q.num.natAbs.log2 q.den.log2 ≥ 64000 then
    throwError "waterfall coefficient too large"

def checkExponent (i : Int) : M Unit := do
  if i.natAbs.log2 ≥ 256 then throwError "waterfall exponent too large"

private def ratOp (lemmaName : Name) (x y z : Rat) : M Out := do
  checkRat z
  return ⟨.const z, Poly.frac x fun n d => Poly.frac y fun m e => Poly.frac z fun l f =>
    useThm lemmaName #[n, d, m, e, l, f, intRefl (z.num * (x.den * y.den : Int))]⟩

partial def add (p q : Poly) : M Out := do
  if p.isZero then return ⟨q, useThm ``Z_add #[q.v]⟩
  if q.isZero then return ⟨p, useThm ``add_Z #[p.v]⟩
  if let some out := (← get).adds[(p, q)]? then return out
  let out ← withIncRecDepth (step p q)
  modify fun s => { s with adds := s.adds.insert (p, q) out }
  return out
where
  step (p q) := do
    if let (.const x, .const y) := (p, q) then
      return ← ratOp ``rat_add x y (x+y)
    let idx := max p.arity q.arity - 1
    let x := (← box idx).x
    let (i, a, r, hp) := uncons x idx p
    let (j, b, s, hq) := uncons x idx q
    if i < j then
      let ⟨u, h⟩ ← add q p
      return ⟨u, useThm ``add_swap #[p.v, q.v, u.v, h]⟩
    if i == j then
      let ⟨c, hc⟩ ← add a b
      let ⟨t, ht⟩ ← add r s
      let ⟨u, hu⟩ := cons x idx i c t
      return ⟨u, useThm ``add_eq #[x, mkIntLit i, a.v, r.v, p.v, b.v, s.v, q.v, c.v, t.v, u.v,
        hp, hq, hc, ht, hu]⟩
    let ⟨t, ht⟩ ← add r q
    let ⟨u, hu⟩ := cons x idx i a t
    return ⟨u, useThm ``add_hi #[x, mkIntLit i, a.v, r.v, p.v, q.v, t.v, u.v, hp, ht, hu]⟩

private def fuse (b : Box) (i j : Int) : Expr :=
  let k := i+j
  if i < 0 || j < 0 then
    useThm ``fuse_pos #[b.x, mkIntLit i, mkIntLit j, mkIntLit k, b.pos.get!, intRefl k]
  else
    useThm ``fuse_nat #[b.x, mkIntLit i, mkIntLit j, mkIntLit k, yes, yes, intRefl k]

partial def mul (p q : Poly) : M Out := do
  if p.isZero then return ⟨0, useThm ``Z_mul #[q.v]⟩
  if q.isZero then return ⟨0, useThm ``mul_Z #[p.v]⟩
  if p.isOne then return ⟨q, useThm ``U_mul #[q.v]⟩
  if q.isOne then return ⟨p, useThm ``mul_U #[p.v]⟩
  if let some out := (← get).muls[(p, q)]? then return out
  let out ← withIncRecDepth (step p q)
  modify fun s => { s with muls := s.muls.insert (p, q) out }
  return out
where
  step (p q) := do
    if let (.const x, .const y) := (p, q) then
      return ← ratOp ``rat_mul x y (x*y)
    if p.arity < q.arity then
      let ⟨u, h⟩ ← mul q p
      return ⟨u, useThm ``mul_swap #[p.v, q.v, u.v, h]⟩
    let .node _ x idx i a r := p | unreachable!
    let ⟨s, hs⟩ ← mul r q
    if q.arity ≤ idx then
      -- Nonzero × nonzero is nonzero as formal Laurent polynomial,
      -- so multiplying coefficients by q preserves the spine.
      let ⟨b, hb⟩ ← mul a q
      return ⟨Poly.raw x idx i b s,
        useThm ``mul_hi #[x, mkIntLit i, a.v, r.v, q.v, b.v, s.v, hb, hs]⟩
    let ⟨t, ht⟩ ← scale x idx i a q
    let ⟨u, hu⟩ ← add t s
    return ⟨u, useThm ``mul_same #[x, mkIntLit i, a.v, r.v, q.v, t.v, s.v, u.v, ht, hs, hu]⟩
  scale (x idx i a q) : M Out := withIncRecDepth do
    if q.isZero then return ⟨0, useThm ``scale_zero #[x, mkIntLit i, a.v]⟩
    let (j, b, r, hq) := uncons x idx q
    let k := i+j
    checkExponent k
    let hk := fuse (← box idx) i j
    let ⟨c, hc⟩ ← mul a b
    let ⟨s, hs⟩ ← scale x idx i a r
    let ⟨t, ht⟩ := cons x idx k c s
    return ⟨t, useThm ``scale_cons #[x, mkIntLit i, a.v, mkIntLit j, mkIntLit k,
      b.v, r.v, q.v, c.v, s.v, t.v, hq, hk, hc, hs, ht]⟩

partial def inv (p : Poly) : M Out := withIncRecDepth do
  match p with
  | .const c =>
    if c == 0 then return ⟨0, mkConst ``inv_Z⟩
    let q := Poly.const c⁻¹
    return ⟨q, useThm ``inv_from #[p.v, q.v, (← mul p q).pf]⟩
  | .node _ x idx i a r =>
    unless r.isZero do throwError "expected monomial in denominator"
    if (← box idx).pos.isNone then throwError "need positivity in denominator for {x}"
    let ⟨b, hb⟩ ← inv a
    return ⟨Poly.raw x idx (-i) b 0, useThm ``inv_node
      #[x, mkIntLit i, mkIntLit (-i), a.v, b.v, intRefl (-i), hb]⟩

partial def pow (p : Poly) (n : Nat) : M Out := do
  if n == 0 then return ⟨1, useThm ``pow_trivial #[p.v]⟩
  if n == 1 then return ⟨p, useThm ``pow_self #[p.v]⟩
  if p.isOne then return ⟨1, useThm ``pow_U #[mkNatLit n]⟩
  if let some out := (← get).pows[(p, n)]? then return out
  let out ← withIncRecDepth (step p n)
  modify fun s => { s with pows := s.pows.insert (p, n) out }
  return out
where
  step (p n) := do
    if let .node _ x idx i a r := p then
      if r.isZero then
        let j := i*n
        checkExponent j
        let ⟨b, hb⟩ ← pow a n
        return ⟨Poly.raw x idx j b 0, useThm ``pow_node
          #[x, mkIntLit i, a.v, mkNatLit n, mkIntLit j, b.v, intRefl j, hb]⟩
      if n > 12 then
        throwError "waterfall large power of non-monomial (exponent {n}, variable {x})"
    let i := if n%2 == 0 then n / 2 else 1
    let j := n-i
    let ⟨q, hq⟩ ← pow p i
    let ⟨r, hr⟩ ← pow p j
    let ⟨s, hs⟩ ← mul q r
    return ⟨s, useThm ``pow_step #[p.v, mkNatLit i, mkNatLit j, mkNatLit n,
      q.v, r.v, s.v, refl ``Nat (mkNatLit n), hq, hr, hs]⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Waterfall
