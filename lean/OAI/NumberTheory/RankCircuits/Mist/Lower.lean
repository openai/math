module
public import OAI.NumberTheory.RankCircuits.Mist.Rule
public import OAI.NumberTheory.RankCircuits.Trop.Operations
public meta import OAI.NumberTheory.RankCircuits.Trop.Problem

/-!
# Lowering inequalities for mist

For each parsed real expression we have an LP variable with signs, and
we can additionally ask for an LP variable for its log-abs. The two
views are coupled on explicit comparisons via the bridge clauses, which
split the order into sign literals with conditional order on logs. The
ordinary-scale linear equations can be pruned in multiplicative problems.
Here and in the search we reuse the sign/LRA infrastructure of trop.
-/

public meta section

namespace OAI.NumberTheory.RankCircuits.Mist.Lower

open OAI.NumberTheory.RankCircuits.Tropic Lean

structure Key where
  op : Name
  i : Nat
  j : Nat
  deriving BEq, Hashable

structure Config where
  linear : Option Bool := none
  precision : Nat := 128

structure State where
  p : Problem
  cfg : Config
  linear : Bool := false
  optional : Array LinearRow := #[]
  cache : Std.HashMap Key Var := {}
  big : Std.HashMap Nat Nat := {}
  core : Array Var := #[]
  differences : Array (Nat × Nat × Nat × Nat) := #[]

abbrev M := StateM State

def input {α : Type} (t : Input.M α) : M α := modifyGet fun s =>
  let (x,p) := t.run s.p
  (x,{ s with p })

private def cached (op : Name) (i j : Nat) (make : M Var) : M Var := do
  let k := {op,i,j}
  if let some v := (← get).cache[k]? then return v
  let v ← make
  modify fun s => { s with cache := s.cache.insert k v }
  return v

def init (cfg : Config) (f : FieldCtx) : State := {p := Input.init f, cfg}

def zero : M Var := return (← get).p.zero
def one : M Var := return (← get).p.one

def atom (p : Expr) : M Lit := input (Input.atom p)
def fact (ps : Array Lit) (l : Lit) (h : Expr) : M Unit := input (Input.fact ps l h)
def unit (l : Lit) (h : Expr) : M Unit := fact #[] l h
def link (l k : Lit) (iffPr : Expr) : M Unit := input (Input.iffRule l k iffPr)
def fn (n : Name) : M Expr := return (← get).p.f.fn n
def linear (r : LinearRow) : M Unit := input (Input.linear r)

def variableCore (x : Var) : M Unit :=
  modify fun s => { s with core := s.core.push x }

private def opt (r : LinearRow) : M Unit :=
  modify fun s => { s with optional := s.optional.push r }

private def needLinear : M Unit := modify fun s => { s with linear := true }

private def rf (x : Var) : M Expr := return (← get).p.f.rfl x.e

def fresh (e : Expr) : M Var := input (Input.newVar e)

def log (x : Var) : M Var := cached ``Real.log x.idx 0 do
  let y ← fresh (mkApp (mkConst ``Real.log) x.e)
  fact #[x.zero] y.zero (mkApp (mkConst ``Rule.log_z) x.e)
  if x.idx == (← one).idx then unit y.zero (mkConst ``Real.log_one)
  return y

def logTerm (x : Var) : M Var := do
  needLinear
  log x

private def rawAdd (x y : Var) : M Var := do
  let d ← fresh (mkApp2 (← fn ``Op.add) x.e y.e)
  linear (.add x y d (← rf d))
  return d

def add (x y : Var) : M Var := do
  needLinear
  cached ``Op.add x.idx y.idx (rawAdd x y)

private def rawSub (x y : Var) (optional := false) : M Var := do
  let d ← fresh (mkApp2 (← fn ``Op.sub) x.e y.e)
  let row : LinearRow := .add d y x (mkApp2 (← fn ``Op.subRow) x.e y.e)
  if optional then opt row else linear row
  return d

private def strict (x : Var) (m : Bool) := (x.weak (!m)).flip

def diff (x y : Var) : M Var := cached ``Op.sub x.idx y.idx do
  let d ← rawSub x y true
  let l ← rawSub (← log x) (← log y)
  modify fun s => { s with differences := s.differences.push (d.idx,x.idx,y.idx,l.idx) }
  fact #[d.zero] l.zero (mkApp2 (mkConst ``Rule.bridge_eq) x.e y.e)
  for m in [false,true] do
    let h n := mkApp3 (mkConst n) x.e y.e (atomBool m)
    fact #[d.weak m,y.weak m] (x.weak m) (h ``Rule.bridge_nn)
    fact #[d.weak m,strict y m] (strict x m) (h ``Rule.bridge_np)
    fact #[strict d m,y.weak m] (strict x m) (h ``Rule.bridge_pn)
    fact #[d.weak m,strict y m] l.nn (h ``Rule.bridge_l)
    fact #[strict d m,strict y m] l.np.flip (h ``Rule.bridge_s)
    fact #[d.weak (!m),strict x m] l.np (h ``Rule.bridge_lr)
    fact #[strict d (!m),strict x m] l.nn.flip (h ``Rule.bridge_sr)
  if x.idx == y.idx then
    unit d.zero (mkApp3 (mkConst ``Rule.diff_eq) x.e y.e (← rf x))
  return d

def sub (x y : Var) : M Var := do
  needLinear
  diff x y

def realEq (x y : Var) (h : Expr) : M Unit := do
  if x.idx != y.idx then
    opt (.eq x y h)
    linear (.eq (← log x) (← log y) (mkApp3 (mkConst ``Rule.eq_log) x.e y.e h))
    for m in [false,true] do
      link (x.weak m) (y.weak m)
        (mkApp4 (mkConst ``Rule.eq_sign) x.e y.e (atomBool m) h)

def aliasEq (x y : Var) (h : Expr) : M Unit := do
  if x.idx != y.idx then
    unit (←diff x y).zero (mkApp3 (mkConst ``Rule.diff_eq) x.e y.e h)

def connected (p : Expr) (l : Lit) (h : Expr) : M Lit := do
  let a ← atom p
  link a l h
  return a

def eqLit (p : Expr) (x y : Var) : M Lit := do
  if y.idx == (← zero).idx then return x.zero
  if x.idx == (← zero).idx then return ← connected p y.zero (mkApp (← fn ``Op.eqZero) y.e)
  connected p (← diff x y).zero (mkApp2 (← fn ``Op.eqSub) x.e y.e)

def leLit (p : Expr) (x y : Var) : M Lit := do
  if y.idx == (← zero).idx then return x.np
  if x.idx == (← zero).idx then return y.nn
  connected p (← diff x y).np (mkApp2 (← fn ``Op.leSub) x.e y.e)

def ltLit (p : Expr) (x y : Var) : M Lit := do
  let l ← leLit (mkApp2 (← fn ``Op.le) y.e x.e) y x
  connected p l.flip (mkApp2 (← fn ``Op.ltNot) x.e y.e)

def neg (x : Var) : M Var := cached ``Op.neg x.idx 0 do
  let z ← fresh (mkApp (← fn ``Op.neg) x.e)
  for m in [false,true] do
    link (z.weak m) (x.weak (!m)) (mkApp2 (mkConst ``Rule.neg_sign) x.e (atomBool m))
  linear (.eq (← log z) (← log x) (mkApp (mkConst ``Rule.log_neg) x.e))
  opt (.add z x (← zero) (mkApp (← fn ``Op.negRow) x.e))
  return z

def exp (x : Var) : M Var := cached ``Real.exp x.idx 0 do
  needLinear
  let y ← fresh (mkApp (mkConst ``Real.exp) x.e)
  unit y.np.flip (mkApp (mkConst ``Rule.exp_pos) x.e)
  linear (.eq (← log y) x (mkApp (mkConst ``Real.log_exp) x.e))
  return y

private def product (x y z : Var) (h : Expr) : M Unit := do
  input (Input.mul x y z h)
  let d ← rawSub (← rawAdd (← log x) (← log y)) (← log z)
  fact #[z.nz] d.zero (mkApp4 (mkConst ``Rule.log_mul) x.e y.e z.e h)

private def big? (x : Var) : M (Option Nat) := return (← get).big[x.idx]?

def mul (x y : Var) : M Var := cached ``Op.mul x.idx y.idx do
  let z ← fresh (mkApp2 (← fn ``Op.mul) x.e y.e)
  let h ← rf z
  product x y z h
  if let some n ← big? x then
    opt (.scale z y 1 n (mkApp4 (mkConst ``Rule.scaleLeft) y.e z.e (mkRawNatLit n) h))
  else if let some n ← big? y then
    opt (.scale z x 1 n (mkApp4 (mkConst ``Rule.scaleRight) x.e z.e (mkRawNatLit n) h))

  else if x.idx == (← one).idx then
    opt (.eq z y (mkApp3 (mkConst ``Rule.oneLeft) y.e z.e h))
  else if y.idx == (← one).idx then
    opt (.eq z x (mkApp3 (mkConst ``Rule.oneRight) x.e z.e h))
  return z

def inv (x : Var) : M Var := cached ``Op.inv x.idx 0 do
  let z ← fresh (mkApp (← fn ``Op.inv) x.e)
  input (Input.inv x z (← rf z))
  linear (.add (← log z) (← log x) (← zero) (mkApp (mkConst ``Rule.log_inv) x.e))
  return z

def div (x y : Var) : M Var := cached ``Op.div x.idx y.idx do
  let z ← fresh (mkApp2 (← fn ``Op.div) x.e y.e)
  product x (← inv y) z (mkApp2 (← fn ``Op.divRow) x.e y.e)
  if let some n ← big? y then
    opt (.scale z x n 1 (mkApp2 (mkConst ``Rule.scaleDiv) x.e (mkRawNatLit (n-2))))
  else if y.idx == (← one).idx then
    opt (.eq z x (mkApp (mkConst ``Rule.divOne) x.e))
  return z

def pow (x : Var) (n : Nat) : M Var := cached ``Op.pow x.idx n do
  let z ← fresh (mkApp2 (← fn ``Op.pow) x.e (mkRawNatLit n))
  if n == 0 then unit (← diff z (← one)).zero (mkApp (mkConst ``Rule.pow_zero) x.e)
  else if n == 1 then aliasEq z x (mkApp (← fn ``Op.powOne) x.e)

  else
    input (Input.pow x z n (← rf z))
    linear (.scale (← log z) (← log x) 1 n (mkApp2 (mkConst ``Rule.log_pow) x.e (mkRawNatLit n)))
  return z

def zpow (e : Expr) (x : Var) (k : Int) : M Var :=
  cached ``Op.zpow x.idx (if k < 0 then 2*k.natAbs else 2*k.natAbs+1) do
    let z ← fresh e
    let w ← pow x k.natAbs
    if k < 0 then aliasEq z (← inv w) (mkApp2 (← fn ``Op.zpowNeg) x.e (mkRawNatLit (k.natAbs-1)))
    else aliasEq z w (mkApp2 (← fn ``Op.zpowNat) x.e (mkRawNatLit k.natAbs))
    return z

def sqrt (x : Var) : M Var := cached ``Real.sqrt x.idx 0 do
  let z ← fresh (mkApp (mkConst ``Real.sqrt) x.e)
  unit z.nn (mkApp (mkConst ``Rule.sqrtn) x.e)
  link z.zero x.np (mkApp (mkConst ``Rule.sqrtz) x.e)
  fact #[x.nn] (← diff (← pow z 2) x).zero (mkApp (mkConst ``Rule.sqrt_sq) x.e)
  return z

def sup (x y : Var) : M Var := cached ``Op.sup x.idx y.idx do
  let z ← fresh (mkApp2 (← fn ``Op.sup) x.e y.e)
  let a ← diff z x
  let b ← diff z y
  unit a.nn (mkApp2 (← fn ``Op.maxX) x.e y.e)
  unit b.nn (mkApp2 (← fn ``Op.maxY) x.e y.e)
  fact #[a.nz] b.zero (mkApp2 (← fn ``Op.maxComp) x.e y.e)
  return z

def inf (x y : Var) : M Var := cached ``Op.inf x.idx y.idx do
  let z ← fresh (mkApp2 (← fn ``Op.inf) x.e y.e)
  let a ← diff x z
  let b ← diff y z
  unit a.nn (mkApp2 (← fn ``Op.minX) x.e y.e)
  unit b.nn (mkApp2 (← fn ``Op.minY) x.e y.e)
  fact #[a.nz] b.zero (mkApp2 (← fn ``Op.minComp) x.e y.e)
  return z

private def scaled (n : Nat) (x : Var) : M Var := cached ``Rule.scale n x.idx do
  let y ← fresh (mkApp2 (mkConst ``Rule.scale) (mkRawNatLit n) x.e)
  linear (.scale y x 1 n (mkApp2 (mkConst ``Rule.scale_row) x.e (mkRawNatLit n)))
  return y

private def logBound (n p m : Nat) (x y : Var) : M Unit := do
  let a ← scaled p x
  let l ← rawSub a (← scaled m y)
  let u ← rawSub a (← scaled (m+1) y)
  let t := mkConst ``Bool.true
  let rfl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) t
  unit l.np.flip (mkApp4 (mkConst ``Rule.log_lower) (mkRawNatLit (n-2))
    (mkRawNatLit p) (mkRawNatLit m) rfl)
  unit u.nn.flip (mkApp4 (mkConst ``Rule.log_upper) (mkRawNatLit (n-2))
    (mkRawNatLit p) (mkRawNatLit (m+1)) rfl)

private def logTwo (x : Var) : M Unit := do
  let a ← scaled 100000 x
  unit (← rawSub a (← scaled 69314 (← one))).np.flip (mkConst ``Rule.log_two_lower)
  unit (← rawSub a (← scaled 69315 (← one))).nn.flip (mkConst ``Rule.log_two_upper)

private def factor? (n : Nat) : Option (Nat × Nat × Nat) := Id.run do
  for i in [2:258] do
    if i*i > n then break
    if n%i == 0 then
      let mut r := n/i
      let mut k := 1
      while r%i == 0 do
        k := k+1
        r := r/i
      return some (i,k,r)
  return none

partial def nat (n : Nat) : M Var := cached ``Rule.nat n 0 do
  let x ← fresh (mkApp (mkConst ``Rule.nat) (mkRawNatLit n))
  if n == 0 then
    unit x.zero (mkConst ``Rule.nat_zero)
    return x
  if n == 1 then
    unit (← diff x (← one)).zero (mkConst ``Rule.nat_one)
    return x
  modify fun s => { s with big := s.big.insert x.idx n }
  opt (.scale x (← one) 1 n (mkApp (← fn ``Op.castRow) (mkRawNatLit n)))
  unit x.np.flip (mkApp (mkConst ``Rule.pos_nat) (mkRawNatLit (n-2)))
  let y ← log x
  unit y.np.flip (mkApp (mkConst ``Rule.log_pos_nat) (mkRawNatLit (n-2)))
  if n == 2 then logTwo y
  else if n.log2 < 2048 then
    if let some (i,k,r) := factor? n then
      if r == 1 then
        linear (.scale y (← log (← nat i)) 1 k
          (mkApp2 (mkConst ``Rule.log_power) (mkRawNatLit (i-2)) (mkRawNatLit k)))

      else
        let j := n/r
        linear (.add (← log (← nat j)) (← log (← nat r)) y
          (mkApp2 (mkConst ``Rule.log_factor) (mkRawNatLit (j-2)) (mkRawNatLit (r-2))))
    else
      let p := min (← get).cfg.precision (8192/(n.log2+1))
      if p > 0 then logBound n p (n^p).log2 y (← log (← nat 2))
  return x

def withLinear (s : State) := s.cfg.linear.getD s.linear

def finish (s : State) : Problem := Input.finalize {
  s.p with lin := if s.cfg.linear.getD s.linear then s.p.lin ++ s.optional else s.p.lin
}

end OAI.NumberTheory.RankCircuits.Mist.Lower
