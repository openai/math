module

public import OAI.Tactic.Langlands.Rapid.Band
public meta import Mathlib.Tactic.Ring.RingNF
public meta import Mathlib.Tactic.Positivity.Core

/-!
# Grade arithmetic proof generation
-/

public section

namespace OAI.Tactic.Langlands.Rapid.Gen

open Lean Meta Qq Mathlib Mathlib.Meta

lemma fastLT (x y : ℝ) (n : ℤ) (d : ℕ) (e : NormNum.IsRat (x-y) n d)
    (hn : decide (n < 0) = true) : x < y := by
  have hn' := of_decide_eq_true hn
  rw [← sub_neg, e.to_raw_eq]
  obtain ⟨i, _⟩ := e
  exact div_neg_of_neg_of_pos (by exact_mod_cast hn')
    (lt_of_le_of_ne (by positivity) (Ne.symm (Invertible.ne_zero _)))

lemma fastGT (x y : ℝ) (n : ℤ) (d : ℕ) (e : NormNum.IsRat (x-y) n d)
    (hn : decide (0 < n) = true) : y < x := by
  have hn' := of_decide_eq_true hn
  rw [← sub_pos, e.to_raw_eq]
  obtain ⟨i, _⟩ := e
  exact div_pos (by exact_mod_cast hn')
    (lt_of_le_of_ne (by positivity) (Ne.symm (Invertible.ne_zero _)))

lemma fastEQ (x y : ℝ) (d : ℕ) (e : NormNum.IsRat (x-y) 0 d) : x = y := by
  rw [← sub_eq_zero, e.to_raw_eq]
  simp

lemma slowGT (x y z : ℝ) (e : x - y = z) (h : 0 < z) : y < x :=
  sub_pos.mp (e.symm ▸ h)

lemma slowEQ (x y : ℝ) (e : x - y = 0) : x = y := sub_eq_zero.mp e

meta section

def zero : Q(ℝ) := q(0)
def one : Q(ℝ) := q(1)
def minus : Q(ℝ) := q(-1)

def ap (n : Name) (xs : Array Expr) : Expr := mkAppN (mkConst n) xs

def numCmp (x y : Q(ℝ)) : MetaM (Ordering × Expr) := do
  if x == y then return (.eq, ← mkEqRefl x)
  fast <|> slow x y false <|> slow y x true <|>
    throwError "could not compare exponents {x} and {y}"
where
  fast : MetaM (Ordering × Expr) := do
    let ⟨r, n, d, h⟩ ← NormNum.deriveRat q($x - $y) q(inferInstance)
    let args : Array Expr := #[x, y, n, d, h, q(Eq.refl true)]
    if r < 0 then return (.lt, ap ``fastLT args)
    if 0 < r then return (.gt, ap ``fastGT args)
    return (.eq, ap ``fastEQ #[x, y, d, h])
  slow (x y : Q(ℝ)) (rev : Bool) : MetaM (Ordering × Expr) := do
    let s ← Tactic.AtomM.run .reducible (Tactic.RingNF.evalExpr q($x - $y))
    let s ← Tactic.RingNF.cleanup {} s
    if !rev && (← withReducible <| isDefEq s.expr zero) then
      return (.eq, ap ``slowEQ #[x, y, ← s.getProof])
    let (true, p) ← Positivity.bestResult s.expr | failure
    return (if rev then .lt else .gt, ap ``slowGT #[x, y, s.expr, ← s.getProof, p])

inductive Basis
  | pow (d : Expr) (pos : Expr)
  | log
  | ll

def Basis.fn : Basis → Expr
  | .pow d _ => ap ``power #[d]
  | .log => mkConst ``Real.log
  | .ll => mkConst ``Rapid.ll

def Basis.big : Basis → Expr
  | .pow d p => ap ``bigPower #[d, p]
  | .log => mkConst ``bigLog
  | .ll => mkConst ``bigLl

/-- Return ordering; proof of small (one direction) or equality of basis functions. -/
def basisCmp (a b : Basis) : MetaM (Ordering × Expr) := do
  if a.fn == b.fn then return (.eq, ap ``sameSelf #[a.fn])
  match a, b with
  | .pow d _, .pow e _ =>
    match ← numCmp d e with
    | (.lt, p) => return (.lt, ap ``smallPower #[d, e, p])
    | (.eq, p) => return (.eq, ap ``samePower #[d, e, p])
    | (.gt, p) => return (.gt, ap ``smallPower #[e, d, p])
  | .pow d p, .log => return (.gt, ap ``smallLog #[d, p])
  | .log, .pow d p => return (.lt, ap ``smallLog #[d, p])
  | .pow d p, .ll => return (.gt, ap ``smallLlPower #[d, p])
  | .ll, .pow d p => return (.lt, ap ``smallLlPower #[d, p])
  | .log, .ll => return (.gt, mkConst ``smallLl)
  | .ll, .log => return (.lt, mkConst ``smallLl)
  | _, _ => failure

abbrev Form := List (Basis × Expr)

def form : Form → Expr
  | [] => mkConst ``Rapid.nil
  | (a, x) :: l => ap ``cons #[a.fn, x, form l]

def addR (x y : Q(ℝ)) : Expr := q($x + $y)
def mulR (x y : Q(ℝ)) : Expr := q($x * $y)

partial def merge (l m : Form) : MetaM (Form × Expr) := do
  let (a, x) :: l' := l | return (m, ap ``addLeft #[form m])
  let (b, y) :: m' := m | return (l, ap ``addRight #[form l])
  match ← basisCmp a b with
  | (.lt, _) =>
    let (n, p) ← merge l m'
    return ((b, y) :: n, ap ``addConsRight #[b.fn, y, form l, form m', form n, p])
  | (.eq, e) =>
    let (n, p) ← merge l' m'
    return ((a, addR x y) :: n,
      ap ``addConsBoth #[a.fn, b.fn, x, y, form l', form m', form n, e, p])
  | (.gt, _) =>
    let (n, p) ← merge l' m
    return ((a, x) :: n, ap ``addConsLeft #[a.fn, x, form l', form m, form n, p])

def scale (d : Expr) : Form → Form × Expr
  | [] => ([], ap ``scaleNil #[d])
  | (a, x) :: l =>
    let (n, p) := scale d l
    ((a, mulR d x) :: n, ap ``scaleCons #[d, a.fn, x, form l, form n, p])

def sub (l m : Form) : MetaM (Form × Expr) := do
  let (k, p) := scale minus m
  let (n, h) ← merge l k
  return (n, ap ``subBuild #[form l, form m, form k, form n, p, h])

def small (b : Basis) : Form → MetaM Expr
  | [] => return ap ``smallNil #[b.fn]
  | (a, x) :: l => do
    let (.lt, p) ← basisCmp a b | failure
    return ap ``smallCons #[a.fn, x, form l, b.fn, p, ← small b l]

def ord : Ordering → Expr
  | .lt => q(Ordering.lt)
  | .eq => q(Ordering.eq)
  | .gt => q(Ordering.gt)

def sign : Form → MetaM (Ordering × Expr)
  | [] => return (.eq, mkConst ``signNil)
  | (a, x) :: l => do
    match ← numCmp x zero with
    | (.eq, p) =>
      let (o, h) ← sign l
      return (o, ap ``signZero #[a.fn, x, form l, ord o, p, h])
    | (o, p) =>
      let lem := if o == .lt then ``signNeg else ``signPos
      return (o, ap lem #[a.fn, x, form l, p, a.big, ← small a l])

/-- Return ordering; proof of gap or equality. -/
def formCmp (l m : Form) : MetaM (Ordering × Expr) := do
  if form l == form m then return (.eq, ap ``sameSelf #[form l])
  let (n, p) ← sub l m
  let (o, h) ← sign n
  let lem := match o with
    | .lt => ``lessG
    | .eq => ``equalG
    | .gt => ``greaterG
  return (o, ap lem #[form l, form m, form n, p, h])

def gap (l m : Form) : MetaM Expr := do
  let (.lt, p) ← formCmp l m |
    throwError "no growth gap: {form l} vs {form m}"
  return p

/-- Choose dominant side and certify `Below`. `true` means right. -/
def winner (l m : Form) (prefer : Bool) : MetaM (Bool × Expr) := do
  match ← formCmp l m with
  | (.lt, p) => return (true, ap ``belowGap #[form l, form m, p])
  | (.gt, p) => return (false, ap ``belowGap #[form m, form l, p])
  | (.eq, p) =>
    return (prefer, ap (if prefer then ``belowEq else ``belowEqRev) #[form l, form m, p])

end

end OAI.Tactic.Langlands.Rapid.Gen
