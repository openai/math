module

public import Mathlib.Algebra.Order.Field.Basic
public meta import Mathlib.Tactic.Linarith.Oracle.SimplexAlgorithm
import Mathlib.Data.Int.Cast.Lemmas

/-!
# Fast path for small linear-arithmetic goals

`tiny_linarith` aims to be cheap on small goals over a linear ordered field.
It is less general than `linarith`.

We use `linarith`'s simplex oracle. For verification we keep an account (a
binary tree of signed integers, representing coefficients of the various
atoms). We traverse all expressions in the certificate with the appropriate
weights (integers, clearing denominators throughout); at each atom we add the
weight to its account entry. This gives a composable proof of the change in
the account's value, which we can use to show the value strictly increased;
but at the end the entries are back to zero.

More explicitly:

* Each parsed expression has a `Form` (coefficient vector with denominator)
  and a `Plan`: given an account and a weight divisible by the denominator,
  deposit the appropriately weighted coefficients and certify that this
  changes the value by weight × expression (a `Move` proof).
* Plans compose obvious ways: e.g. for subtraction of a second expression,
  execute its plan with the negated weight. Scaling by a constant `n/d`
  rescales `w` to `(w/d)*n`. So the denominators we use are in general **not**
  in lowest terms: they also clear all intermediate operations.
* Invoke the oracle on the cleared forms. Its certificate (multipliers
  for these forms) gives weights for the original expressions that are
  divisible by our denominators.
* We can now execute all plans with the appropriate weights, one after
  another. The elementary step is `Account.bump`, a certified update of a
  single account entry (cost logarithmic in the number of atoms used).
  No normalization/enumeration of all coefficients needed in the emitted
  proof; the sums are correct if the final account tree matches the initial.
  Every step is just an application of one or a few lemmas, with literal
  integer computations (+, −, ×) by defeq.
-/

namespace OAI

namespace Tactic.TinyLinarith
universe u

@[expose] public section

structure Kit where
  A : Type u
  [fld : Field A]
  [ord : LinearOrder A]
  [ok : IsStrictOrderedRing A]

attribute [local instance] Kit.fld Kit.ord Kit.ok

variable (k : Kit)

def Move (w : ℤ) (x a b : k.A) : Prop := b = a + w * x

theorem add (w : ℤ) (x y a b c : k.A)
    (hx : Move k w x a b) (hy : Move k w y b c) : Move k w (x + y) a c := by
  unfold Move at *
  rw [hy, hx, add_assoc, mul_add]

theorem neg (w : ℤ) (x a b : k.A)
    (h : Move k (-w) x a b) : Move k w (-x) a b := by
  unfold Move at *
  rw [h, Int.cast_neg, neg_mul, mul_neg]

theorem sub (w : ℤ) (x y a b c : k.A)
    (hx : Move k w x a b) (hy : Move k (-w) y b c) : Move k w (x - y) a c := by
  rw [sub_eq_add_neg]
  exact add k _ _ _ _ _ _ hx (neg k _ _ _ _ hy)

/-- Certificate `d * x = n` for expression `x` recognized as a rational coefficient. -/
def Co (n d : ℤ) (x : k.A) : Prop := (d : k.A) * x = n

theorem mulL (s n d : ℤ) (x y a b : k.A)
    (hx : Co k n d x) (h : Move k (s * n) y a b) : Move k (s * d) (x * y) a b := by
  unfold Move at *
  rw [h, Int.cast_mul, Int.cast_mul, mul_assoc, mul_assoc (s : k.A), ← mul_assoc (d : k.A), hx]

theorem mulR (s n d : ℤ) (x y a b : k.A)
    (hy : Co k n d y) (h : Move k (s * n) x a b) : Move k (s * d) (x * y) a b := by
  rw [mul_comm x y]
  exact mulL k _ _ _ _ _ _ _ hy h

theorem divR (s n d : ℤ) (x y a b : k.A)
    (hy : Co k n d y⁻¹) (h : Move k (s * n) x a b) : Move k (s * d) (x / y) a b := by
  rw [div_eq_mul_inv]
  exact mulR k _ _ _ _ _ _ _ hy h

theorem number (s n d : ℤ) (x a b : k.A)
    (hx : Co k n d x) (h : Move k (s * n) 1 a b) : Move k (s * d) x a b := by
  simpa only [mul_one] using mulL k _ _ _ _ _ _ _ hx h

theorem co0 : Co k 0 1 0 := by unfold Co; simp
theorem co1 : Co k 1 1 1 := by unfold Co; simp
theorem coNat (m : ℕ) : Co k (.ofNat (m + 2)) 1 (ofNat(m + 2)) := by
  change Co k _ _ (↑(m + 2))
  unfold Co
  simp

theorem coNeg (n d : ℤ) (x : k.A) (h : Co k n d x) : Co k (-n) d (-x) := by
  unfold Co; rw [mul_neg, Int.cast_neg, h]

theorem coInv (n d : ℤ) (x : k.A) (h : Co k n d x) (hn : (n == 0) = false) :
    Co k d n x⁻¹ := by
  have hnn : n ≠ 0 := by simpa using hn
  have hx : x ≠ 0 := right_ne_zero_of_mul (h.trans_ne (Int.cast_ne_zero.mpr hnn))
  unfold Co
  rw [← h, mul_assoc, mul_inv_cancel₀ hx, mul_one]

theorem coDiv (n d n' d' : ℤ) (x y : k.A)
    (hx : Co k n d x) (hy : Co k n' d' y⁻¹) : Co k (n * n') (d * d') (x / y) := by
  unfold Co
  rw [Int.cast_mul, Int.cast_mul, div_eq_mul_inv, mul_mul_mul_comm, hx, hy]

def cell (n : ℤ) (x : k.A) := (n : k.A) * x

def node (a b : k.A) := a + b

theorem deposit (w : ℤ) (x : k.A) (n : ℤ) :
    Move k w x (cell k n x) (cell k (n + w) x) := by
  unfold Move cell
  rw [Int.cast_add, add_mul]

theorem left (w : ℤ) (x a b c : k.A)
    (h : Move k w x a b) : Move k w x (node k a c) (node k b c) := by
  unfold Move node
  rw [h, add_right_comm]

theorem right (w : ℤ) (x a b c : k.A)
    (h : Move k w x a b) : Move k w x (node k c a) (node k c b) := by
  unfold Move node
  rw [h, add_assoc]

def wt (n : ℕ) := Int.ofNat (n + 1)
private lemma pos_wt (n : ℕ) : 0 < (wt n : k.A) :=
  Int.cast_pos.mpr (Int.natCast_pos.mpr (Nat.succ_pos _))

theorem start (n : ℕ) (x y a b c : k.A)
    (h : x < y) (hy : Move k (wt n) y a b) (hx : Move k (-wt n) x b c) : a < c := by
  rw [show c = a + _ from sub k _ _ _ _ _ _ hy hx]
  exact lt_add_of_pos_right _ (mul_pos (pos_wt ..) (sub_pos.mpr h))

theorem extend (n : ℕ) (x y a b c : k.A)
    (h : x ≤ y) (hy : Move k (wt n) y a b) (hx : Move k (-wt n) x b c)
    (ini : k.A) (prev : ini < a) : ini < c := by
  rw [show c = a + _ from sub k _ _ _ _ _ _ hy hx]
  exact prev.trans_le <| le_add_of_nonneg_right
    (mul_nonneg (pos_wt ..).le (sub_nonneg.mpr h))

theorem doneAbsurd (x : k.A) : ¬ (x < x) := lt_irrefl _

theorem unit : (0 : k.A) < 1 := zero_lt_one

theorem weak (x y : k.A) : x < y → x ≤ y := le_of_lt
theorem byNotLE (x y : k.A) : ¬ x ≤ y → y < x := lt_of_not_ge
theorem byNotLT (x y : k.A) : ¬ x < y → y ≤ x := le_of_not_gt
theorem fwd (x y : k.A) : x = y → x ≤ y := le_of_eq
theorem bwd (x y : k.A) : x = y → y ≤ x := ge_of_eq

theorem antisymm (x y : k.A) : x ≤ y → y ≤ x → x = y := le_antisymm

/- Reference operations for checking instance coherence. -/
abbrev opLE := fun x y : k.A => x ≤ y
abbrev opLT := fun x y : k.A => x < y
abbrev opAdd := fun x y : k.A => x + y
abbrev opSub := fun x y : k.A => x - y
abbrev opMul := fun x y : k.A => x * y
abbrev opDiv := fun x y : k.A => x / y
abbrev opNeg := fun x : k.A => -x
abbrev opInv := fun x : k.A => x⁻¹
abbrev op0 : k.A := 0
abbrev op1 : k.A := 1
abbrev opNat (m : ℕ) : k.A := ofNat(m + 2)

end

meta section

open Lean Meta Elab Tactic

open Mathlib.Tactic.Linarith

structure Env where
  ty : Expr
  kit : Expr
  levels : List Level

def Env.create (ty : Expr) : MetaM Env := do
  let k ← mkAppOptM ``Kit.mk #[some ty, none, none, none]
  return ⟨ty, k, k.getAppFn.constLevels!⟩

def Env.app (e : Env) (n : Name) (xs : Array Expr := #[]) : Expr :=
  mkAppN (mkApp (mkConst n e.levels) e.kit) xs

def zlit : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

/-- Potential tree. Each subtree knows (and shares) its `Expr` value. -/
inductive Account where
  | leaf (balance : Int) (key : Nat) (x value : Expr)
  | fork (cut : Nat) (left right : Account) (value : Expr)

def Account.val : Account → Expr
  | .leaf _ _ _ v | .fork _ _ _ v => v

def mkLeaf (e : Env) (balance : Int) (i : Nat) (x : Expr) : Account :=
  .leaf balance i x (e.app ``cell #[zlit balance, x])

def mkFork (e : Env) (cut : Nat) (l r : Account) : Account :=
  .fork cut l r (e.app ``node #[l.val, r.val])

abbrev Footprint := Std.TreeMap Nat Expr

partial def initTree (e : Env) (entries : Array (Nat × Expr)) (lo hi : Nat) :
    MetaM Account := do
  unless lo < hi do throwError "empty account"
  let mid := (lo + hi) / 2
  let some (i, x) := entries[mid]? | throwError "empty account"
  if mid == lo then return mkLeaf e 0 i x
  return mkFork e i (← initTree e entries lo mid) (← initTree e entries mid hi)

abbrev PayM := StateT Account MetaM

def Account.bump (e : Env) (i : Nat) (w : Int) (acc : Account) :
    MetaM (Expr × Expr × Account) := do
  match acc with
  | .leaf n key x _ =>
    unless key == i do throwError "missing entry"
    return (x, e.app ``deposit #[zlit w, x, zlit n], mkLeaf e (n + w) i x)
  | .fork cut l r _ =>
    if i < cut then
      let (x, pf, l') ← l.bump e i w
      return (x, e.app ``left #[zlit w, x, l.val, l'.val, r.val, pf], mkFork e cut l' r)
    else
      let (x, pf, r') ← r.bump e i w
      return (x, e.app ``right #[zlit w, x, r.val, r'.val, l.val, pf], mkFork e cut l r')

/-- Linear expression, scaled by `den`. -/
structure Form where
  den : Nat
  coeff : Linexp

def Form.negate (f : Form) : Form := ⟨f.den, f.coeff.scale (-1)⟩

def Form.plus (f g : Form) : Form :=
  let d := f.den.lcm g.den
  ⟨d, (f.coeff.scale (d / f.den : Nat)).add (g.coeff.scale (d / g.den : Nat))⟩

/-- Parsed expression and how to pay it. -/
structure Plan where
  form : Form
  uses : Footprint
  /-- Generate a `Move` proof at any weight divisible by `den`. -/
  pay : Int → PayM Expr

def atomPlan (e : Env) (i : Nat) (x : Expr) : Plan where
  form := ⟨1, [(i, 1)]⟩
  uses := Std.TreeMap.insert ∅ i x
  pay w acc := do
    let (x', pf, acc) ← acc.bump e i w
    unless x == x' || (← isDefEq x x') do throwError "inconsistent atom identification"
    return (pf, acc)

def negPlan (e : Env) (x : Expr) (p : Plan) : Plan where
  form := p.form.negate
  uses := p.uses
  pay w := do
    let a ← get
    let pf ← p.pay (-w)
    return e.app ``neg #[zlit w, x, a.val, (← get).val, pf]

def addPlan (e : Env) (minus : Bool) (x y : Expr) (p q : Plan) : Plan where
  form := p.form.plus (if minus then q.form.negate else q.form)
  uses := p.uses.union q.uses
  pay w := do
    let a ← get
    let pf ← p.pay w
    let b ← get
    let qf ← q.pay (if minus then -w else w)
    return e.app (if minus then ``sub else ``add)
      #[zlit w, x, y, a.val, b.val, (← get).val, pf, qf]

structure Coeff where
  n : Int
  d : Int
  proof : Expr

def Coeff.invert? (c : Coeff) (e : Env) (x : Expr) : Option Coeff := do
  guard (c.n != 0)
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false)
  return ⟨c.d, c.n, e.app ``coInv #[zlit c.n, zlit c.d, x, c.proof, refl]⟩

def scalePlan (e : Env) (thm : Name) (args : Array Expr) (c : Coeff) (p : Plan) : Plan where
  form := ⟨c.d.natAbs * p.form.den, p.form.coeff.scale (c.d.sign * c.n)⟩
  uses := p.uses
  pay w := do
    let s := w / c.d
    let a ← get
    let pf ← p.pay (s * c.n)
    return e.app thm
      (#[zlit s, zlit c.n, zlit c.d] ++ args ++ #[a.val, (← get).val, c.proof, pf])

/-- Check operation coherence with our ordered-field instance. -/
def Env.coherent (e : Env) (expr : Expr) (op : Name) (args : Array Expr := #[]) :
    MetaM Bool := do
  let some ref ← unfoldDefinition? (e.app op args)
    | throwError "failed unfolding reference op"
  isDefEq expr ref.eta

inductive Op where
  | plus (minus : Bool) (x y : Expr)
  | neg (x : Expr)
  | mul (x y : Expr)
  | div (x y : Expr)
  | inv (x : Expr)
  | numeral (c : Coeff)
  | atom

def opOfNat (e : Env) (t n : Expr) : MetaM Op := do
  let some n := n.rawNatLit? | return .atom
  let (op, thm, args) :=
    match n with
    | 0 => (``op0, ``co0, #[])
    | 1 => (``op1, ``co1, #[])
    | m+2 => (``opNat, ``coNat, #[mkRawNatLit m])
  if ← e.coherent t op args then
    return .numeral ⟨n, 1, e.app thm args⟩
  return .atom

def opOf (e : Env) (t : Expr) : MetaM Op :=
  let t := t.cleanupAnnotations.headBeta
  let fn (f : Expr) := match f.cleanupAnnotations with
    | .app g _ => g
    | _ => f
  let unary name op := do
    if ← e.coherent (fn t) name then return op else return .atom
  let binary name op := do
    if ← e.coherent (fn (fn t)) name then return op else return .atom
  let hBinary α β name op := do
    unless ← isDefEq α e.ty <&&> isDefEq β e.ty do return .atom
    binary name op
  match_expr t with
  | HAdd.hAdd α β _ _ x y => hBinary α β ``opAdd (.plus false x y)
  | HSub.hSub α β _ _ x y => hBinary α β ``opSub (.plus true x y)
  | HMul.hMul α β _ _ x y => hBinary α β ``opMul (.mul x y)
  | HDiv.hDiv α β _ _ x y => hBinary α β ``opDiv (.div x y)
  | Neg.neg _ _ x => unary ``opNeg (.neg x)
  | Inv.inv _ _ x => unary ``opInv (.inv x)
  | OfNat.ofNat _ n _ => opOfNat e t n
  | Add.add _ _ x y => binary ``opAdd (.plus false x y)
  | Sub.sub _ _ x y => binary ``opSub (.plus true x y)
  | Mul.mul _ _ x y => binary ``opMul (.mul x y)
  | Div.div _ _ x y => binary ``opDiv (.div x y)
  | _ => pure .atom

structure Scan where
  atoms : Array Expr := #[]
  visits : Nat := 0

abbrev ScanM := StateT Scan MetaM

def tick : ScanM Unit := do
  let n := (← get).visits
  if n % 16 == 0 then
    checkSystem "tiny_linarith"
    if n >= 4096 then throwError "input too large for tiny_linarith"
  modify fun s => { s with visits := n + 1 }

def deeper {α} (m : ScanM α) : ScanM α :=
  fun s => withIncRecDepth (m s)

partial def coeff? (e : Env) (t : Expr) : ScanM (Option Coeff) :=
  deeper do
    tick
    match ← opOf e t with
    | .numeral c => return some c
    | .neg x =>
      let some c ← coeff? e x | return none
      let pf := e.app ``coNeg #[zlit c.n, zlit c.d, x, c.proof]
      return some ⟨-c.n, c.d, pf⟩
    | .inv x =>
      return (← coeff? e x).bind (·.invert? e x)
    | .div x y =>
      let some c ← coeff? e x | return none
      let some d := (← coeff? e y).bind (·.invert? e y) | return none
      let pf := e.app ``coDiv
        #[zlit c.n, zlit c.d, zlit d.n, zlit d.d, x, y, c.proof, d.proof]
      return some ⟨c.n * d.n, c.d * d.d, pf⟩
    | _ => return none

def asAtom (e : Env) (t : Expr) : ScanM Plan := do
  let a := (← get).atoms
  for h : i in [:a.size] do
    if ← isDefEq a[i] t then
      return atomPlan e (i + 1) t
  modify fun s => { s with atoms := s.atoms.push t }
  return atomPlan e (a.size + 1) t

def asNumber (e : Env) (t : Expr) (c : Coeff) : Plan :=
  scalePlan e ``number #[t] c (atomPlan e 0 (e.app ``op1))

partial def scan (e : Env) (t : Expr) : ScanM Plan :=
  deeper do
    tick
    match ← opOf e t with
    | .plus minus x y =>
      return addPlan e minus x y (← scan e x) (← scan e y)
    | .neg x =>
      return negPlan e x (← scan e x)
    | .mul x y =>
      if let some c ← coeff? e x then
        return scalePlan e ``mulL #[x, y] c (← scan e y)
      if let some c ← coeff? e y then
        return scalePlan e ``mulR #[x, y] c (← scan e x)
      asAtom e t
    | .div x y =>
      if let some c := (← coeff? e y).bind (·.invert? e y) then
        return scalePlan e ``divR #[x, y] c (← scan e x)
      asAtom e t
    | .inv x =>
      if let some c := (← coeff? e x).bind (·.invert? e x) then
        return asNumber e t c
      asAtom e t
    | .numeral c => return asNumber e t c
    | .atom => asAtom e t

inductive Kind where
  | le | lt | eq

structure Rel where
  kind : Kind
  negated : Bool
  ty : Expr
  x : Expr
  y : Expr
  inst? : Option Expr

def readPositive? (t : Expr) (negative : Bool) : Option Rel :=
  match_expr t with
  | LE.le α i x y => some ⟨.le, negative, α, x, y, i⟩
  | LT.lt α i x y => some ⟨.lt, negative, α, x, y, i⟩
  | GE.ge α i y x => some ⟨.le, negative, α, x, y, i⟩
  | GT.gt α i y x => some ⟨.lt, negative, α, x, y, i⟩
  | Eq α x y => some ⟨.eq, negative, α, x, y, none⟩
  | _ => none

def readRel? (t : Expr) : Option Rel :=
  let t := t.cleanupAnnotations.headBeta
  match_expr t with
  | Ne α x y => some ⟨.eq, true, α, x, y, none⟩
  | Not p => readPositive? p.cleanupAnnotations.headBeta true
  | _ => readPositive? t false

def compatible (e : Env) (r : Rel) : MetaM Bool := do
  unless ← isDefEq r.ty e.ty do return false
  let some i := r.inst? | return true
  let op name := mkApp2 (mkConst name e.levels) r.ty i
  match r.kind with
  | .le => e.coherent (op ``LE.le) ``opLE
  | .lt => e.coherent (op ``LT.lt) ``opLT
  | .eq => return false

structure Side where
  val : Expr
  plan : Plan

def side (e : Env) (x : Expr) : ScanM Side := do
  return ⟨x, ← scan e x⟩

structure Row where
  x : Side
  y : Side
  strict : Bool
  proof : Expr
  form : Form

def leRow (x y : Side) (proof : Expr) (strict := false) : Row :=
  ⟨x, y, strict, proof, x.plan.form.plus y.plan.form.negate⟩

def ltRow (x y : Side) (proof : Expr) : Row :=
  leRow x y proof true

def eqRows (e : Env) (a : Array Row) (x y : Side) (proof : Expr) : Array Row :=
  let args := #[x.val, y.val, proof]
  (a.push (leRow x y (e.app ``fwd args))).push (leRow y x (e.app ``bwd args))

def Row.comp (r : Row) : Comp :=
  ⟨if r.strict then .lt else .le, r.form.coeff⟩

partial def collect (e : Env) (a : Array Row) (ty pf : Expr) : ScanM (Array Row) :=
  deeper do
    tick
    match_expr ty.cleanupAnnotations.headBeta with
    | And p q =>
      collect e (← collect e a p (.proj ``And 0 pf)) q (.proj ``And 1 pf)
    | _ =>
      let some r := readRel? ty | return a
      if let (.eq, true) := (r.kind, r.negated) then return a
      unless ← compatible e r do return a
      let x ← side e r.x
      let y ← side e r.y
      let args := #[r.x, r.y, pf]
      return match r.kind with
      | .eq => eqRows e a x y pf
      | .le =>
        a.push (if r.negated then ltRow y x (e.app ``byNotLE args) else leRow x y pf)
      | .lt =>
        a.push (if r.negated then leRow y x (e.app ``byNotLT args) else ltRow x y pf)

/-- Add `0 < 1`, representing constants. -/
def unitRow (e : Env) : Row :=
  let z := e.app ``op0
  let u := e.app ``op1
  ltRow ⟨z, asNumber e z ⟨0, 1, e.app ``co0⟩⟩ ⟨u, atomPlan e 0 u⟩ (e.app ``unit)

def constraints (e : Env) (hyps : Array Expr) : ScanM (Array Row) := do
  let mut a := #[unitRow e]
  for h in hyps do
    a ← collect e a (← instantiateMVars (← inferType h)) h
  return a

def Row.emit (r : Row) (e : Env) (mult : Nat) (initial : Expr)
    (prev? : Option Expr) : PayM Expr := do
  let w := mult * r.form.den
  if w == 0 then throwError "zero weight"
  let a ← get
  let hy ← r.y.plan.pay w
  let b ← get
  let hx ← r.x.plan.pay (-(w : Int))
  let args := #[mkRawNatLit (w - 1), r.x.val, r.y.val, a.val, b.val, (← get).val]
  if let some prev := prev? then
    let pf := if r.strict then e.app ``weak #[r.x.val, r.y.val, r.proof] else r.proof
    return e.app ``extend (args ++ #[pf, hy, hx, initial, prev])
  else
    unless r.strict do throwError "first constraint must be strict"
    return e.app ``start (args ++ #[r.proof, hy, hx])

def emit (e : Env) (selected : List (Row × Nat)) : MetaM Expr := do
  if selected.length > 256 then throwError "certificate too large"
  -- Restrict the account to needed entries, choosing representatives
  -- from the occurrences we're using.
  let used := selected.foldl (init := (∅ : Footprint)) fun acc (r, _) =>
    (acc.union r.x.plan.uses).union r.y.plan.uses
  let entries := used.toArray
  let tree ← initTree e entries 0 entries.size
  let (some (r, w), rest) := selected.extractP (·.1.strict)
    | throwError "certificate needs a strict row"
  let initial := tree.val
  let task : PayM Expr := do
    let pf ← r.emit e w initial none
    rest.foldlM (init := pf) fun prev (r, w) => r.emit e w initial (some prev)
  let (pf, tree') ← task tree
  unless initial == tree'.val do throwError "unbalanced certificate"
  return e.app ``doneAbsurd #[initial, pf]

def contradictionProof (e : Env) (atoms : Array Expr) (rows : Array Row) : MetaM Expr := do
  let oracle := CertificateOracle.simplexAlgorithmSparse
  let cert ← try
    oracle.produceCertificate (rows.toList.map Row.comp) atoms.size
  catch err =>
    throwError "{err.toMessageData}\nAtoms: {atoms}"
  emit e (rows.toList.zipIdx.filterMap fun (r, i) => cert[i]?.map (r, ·))

def proveRel (e : Env) (atoms : Array Expr) (rows : Array Row)
    (r : Rel) (x y : Side) : MetaM Expr := do
  let notPF (ty : Expr) (aug : Expr → Array Row) :=
    withLocalDeclD `h ty fun h => do
      let pf ← contradictionProof e atoms (aug h)
      mkLambdaFVars #[h] pf
  let notLE (a b : Side) :=
    notPF (e.app ``opLE #[a.val, b.val]) fun h => rows.push (leRow a b h)
  let notLT (a b : Side) :=
    notPF (e.app ``opLT #[a.val, b.val]) fun h => rows.push (ltRow a b h)
  let proveLE (a b : Side) := do
    return e.app ``byNotLT #[b.val, a.val, ← notLT b a]
  match r.kind, r.negated with
  | .le, false => proveLE x y
  | .lt, false => return e.app ``byNotLE #[y.val, x.val, ← notLE y x]
  | .eq, false => return e.app ``antisymm #[x.val, y.val, ← proveLE x y, ← proveLE y x]
  | .le, true => notLE x y
  | .lt, true => notLT x y
  | .eq, true => notPF (← mkEq x.val y.val) (eqRows e rows x y)

def solve (target : Expr) (ty? : Option Expr) (hyps : Array Expr) : MetaM Expr :=
    withNewMCtxDepth <| withReducibleAndInstances do
  let rel? := readRel? target
  let some ty := ty? <|> rel?.map (·.ty)
    | throwError "expected linear arithmetic goal or (α := ...)"
  let e ← Env.create ty
  let (rows, s) ← (constraints e hyps).run {}
  if let some r := rel? then
    if ← compatible e r then
      let (x, s) ← (side e r.x).run s
      let (y, s) ← (side e r.y).run s
      return ← proveRel e s.atoms rows r x y
  -- No compatible goal relation; try to prove False.
  let pf ← contradictionProof e s.atoms rows
  if target.isFalse then return pf
  mkFalseElim target pf

public section
/--
Fast tactic for small linear arithmetic goals over a linear ordered field.

* `tiny_linarith` or `tiny_linarith [extra, facts]` or (especially in bigger
  contexts) `tiny_linarith only [facts]`.
* Goal: =, ≤, ≥, <, >, ≠, or ¬ of any of the first five. Uses hypotheses of
  these forms except disequalities; splits explicit And.
* `tiny_linarith (α := ...)` specifies the field; in this case can derive an
  arbitrary goal from contradictory constraints.
* Linear fragment: integer numerals; `+`, `-`; division by or multiplication
  by a constant. Constants: integer numerals and expressions formed from
  these by unary minus, division and inversion. No division by zero. Assumes
  ordinary notation/instances.
* Syntactic: doesn't unfold to find linear structure. Atom comparison by
  defeq (instances transparency). No preprocessing to handle hidden
  comparisons (e.g. membership in Icc; use `h.1`, `h.2`).
* For modest-sized problems and numerals. As with linarith, large contexts,
  big expressions, or expensive defeq can cause high costs.
-/
syntax "tiny_linarith" (" (" &"α" " := " term ")")? (&" only")? (" [" term,* "]")? : tactic

end

elab_rules : tactic
  | `(tactic| tiny_linarith $[(α := $ty)]? $[only%$only]? $[[$args,*]]?) => do
    let g ← getMainGoal
    closeMainGoalUsing `tiny_linarith fun target tag => do
      let term (t : Term) : TacticM Expr := Term.withoutErrToSorry do
        let (e, holes) ← elabTermWithHoles t none `tiny_linarith (parentTag? := some tag)
        unless holes.isEmpty do throwErrorAt t "unresolved holes"
        return e
      let ty? ← ty.mapM term
      let extra ← ((args.map (·.getElems)).getD #[]).mapM term
      let locals ← if only.isSome then pure #[] else getLocalHyps
      if ← g.isAssigned <||> g.isDelayedAssigned then throwError "goal already assigned"
      solve (← instantiateMVars target) ty? (extra ++ locals)

end

variable {α : Type u} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

example (x y : α) (h : x ≤ y) : x / 2 < y * (1 / 2) + 1 := by
  tiny_linarith only [h]

example (x : α) : x / (-2) + -(x * ((1 / 3)⁻¹ / -2)) = x := by
  tiny_linarith

example (x : α) (h : ¬ x ≥ 0 ∧ x = 1) : False := by
  tiny_linarith (α := α)

end Tactic.TinyLinarith

end OAI
