module

public import OAI.NumberTheory.Transcendence.Arith.Scl.Rules
public meta import OAI.NumberTheory.Transcendence.Arith.Scl.AppKey

/-!
# Generating the log-linear diagram for `scl`

Given real comparisons, introduce LP variables for real expressions occurring
in them and for auxiliary expressions including logarithms. Add guarded
linear constraints (rules) by applying theorems about supported operations.

* `Gen.M`: builder monad. Intern real expressions as variables. Some light
  head normalization by *definitional* equality. Otherwise syntactic,
  except that definitional equality is also tried on apparent matches up to
  implicit/proof arguments.
* `lemmaAt`: apply rule theorem(s) based on the syntax. We assume standard
  instances, numerals etc. Proof checking up to Lean as usual.
* `visit`: emit rules based on the syntax, which can introduce more terms.
  E.g., a product will generally introduce logs — important for cancellation
  across inequalities with common factors. `close`: breadth-first expansion.
* Numerical coefficients: recognize some syntax trees as syntactically
  evaluating to rational numbers and shortcut this expansion (for speed
  and simplicity). In particular, multiplying by the coefficient gives
  a linear equation, recorded without conditions or auxiliary quantities.
  Preserve the log aspect too, with approximation of logs of constants.
* `deepen`: heuristically add more logs, increasing coverage where log
  cuts could help.
* `Monomial`: short AC product keys with proofs.
* `Expand`:
  * lift "rewrites" such as x = y + z (a rule on linear terms, possibly
    guarded) to products: from a product involving x add the corresponding
    products involving y and z, and a rule by distributivity. Don't go
    for full expansion; do some of it when it seems affordable.
  * create explicit "gap" terms (`gapsFor`), especially for asymptotics
    with exponents known strictly ordered. E.g., with a < b, this can
    help show that b log x beats a log x by a lot.
-/

public meta section

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Gen
open Lean Meta

structure Cfg where
  binary : Bool
  abs : Bool := false
  canon : Bool := true
  deriving Inhabited

def cfgBin (c : Cfg) : Expr := toExpr c.binary

def logFn (c : Cfg) : Expr := mkApp (mkConst ``Rules.L) (cfgBin c)

structure State where
  appKey : AppKey.State := {}
  buckets : Std.HashMap UInt64 (List Nat) := ∅
  ids : Std.HashMap Expr Nat := ∅
  xs : Array Expr := #[]
  logs : Array (Option Nat) := #[]
  rules : Array Rule := #[]
  marked : Nat := 0
  visited : Nat := 0
  products : Std.HashMap Nat (Nat × Nat) := ∅

abbrev M := ReaderT Cfg (StateRefT State MetaM)

def run {α} (m : M α) (cfg : Cfg) : MetaM α :=
  StateRefT'.run' (m cfg) {}

def add (r : Rule) : M Unit := do
  if (← get).rules.size >= 8192 then throwError "scl: too many rules"
  modify fun s => {s with rules := s.rules.push r}

/-- On a hash tie, confirm a structural match (so we don't run costly
defeq on accidental collisions, notably between large numerals).
Give up on complicated matches. -/
partial def compatible (s : AppKey.State) (x y : Expr) : Bool :=
  same x y 96 != 0
where
  same (a b : Expr) (k : Nat) : Nat :=
    if k == 0 || a == b then k else
    let k := k - 1
    match a, b with
    | .const f _, .const g _ => if f == g then k else 0
    | .app .., .app .. => Id.run do
      let f := a.getAppFn
      let xs := a.getAppArgs
      let ys := b.getAppArgs
      if xs.size != ys.size then return 0
      let mask := s.masks.getD f #[]
      let mut k := same f b.getAppFn k
      for i in [:xs.size] do
        if mask[i]?.getD true then k := same xs[i]! ys[i]! k
      return k
    | .forallE _ x a _, .forallE _ y b _
    | .lam _ x a _, .lam _ y b _ =>
      same a b (same x y k)
    | .proj _ i a, .proj _ j b => if i == j then same a b k else 0
    | _, _ => 0

/-- Request an LP variable. Expects normalized input. Rules are emitted
later during a BFS traversal. -/
def internCore (x : Expr) : M Nat := do
  if let some i := (← get).ids[x]? then return i
  if (← readThe Cfg).canon then
    let st ← modifyGet fun s => (s.appKey, {s with appKey := {}})
    let (k, st) ← AppKey.key x st
    modify fun s => {s with appKey := st}
    let is := (← get).buckets.getD k []
    for i in is do
      unless compatible (← get).appKey x (← get).xs[i]! do continue
      if ← withTransparency .instances (isDefEq x (← get).xs[i]!) then
        modify fun s => {s with ids := s.ids.insert x i}
        return i
    modify fun s => {s with buckets := s.buckets.insert k (s.xs.size :: is)}
  if (← get).xs.size >= 1024 then throwError "scl: too many terms"
  modifyGet fun s =>
    let i := s.xs.size
    (i, {s with ids := s.ids.insert x i, xs := s.xs.push x, logs := s.logs.push none})

def numeral? (x : Expr) : Option Nat := match x.consumeMData with
  | .lit (.natVal n) => some n
  | y => y.nat?

def isTwo (x : Expr) : Bool :=
  numeral? x == some 2 ||
    ((x.isAppOfArity ``Nat.cast 3 || x.isAppOfArity ``Int.cast 3) && numeral? x.appArg! == some 2)

def twoTerm : M Expr := do
  let lhs := (← getConstInfo ``Rules.logb_two_rule).type.bindingBody!.appFn!.appArg!
  return lhs.getArg! 0

/-- Pick representatives at the head. These equalities are definitional
(for standard operations). -/
def atHead (x : Expr) : M Expr := do
  if isTwo x then return ← twoTerm
  let cfg ← readThe Cfg
  match_expr (meta := false) x with
  | Norm.norm α _ a =>
    if !α.isConstOf ``Real then return x
    let rhs := (← getConstInfo ``Rules.norm_rule).type.bindingBody!.appArg!
    return rhs.instantiate1 a
  | HDiv.hDiv α β _ _ a b =>
    if !(α.isConstOf ``Real && β.isConstOf ``Real) then return x
    let rhs := (← getConstInfo ``Rules.div_rule).type.bindingBody!.bindingBody!.appArg!
    return rhs.instantiateRev #[a, b]
  | Real.log a => return if !cfg.binary then mkApp (logFn cfg) a else x
  | Real.logb a b => return if cfg.binary && isTwo a then mkApp (logFn cfg) b else x
  | _ => return x

partial def intern (x : Expr) : M Nat := do
  if let some i := (← get).ids[x]? then return i
  let mut y ← atHead x
  if (y.isAppOfArity ``Rules.L 2 || y.isAppOfArity ``_root_.abs 4) && numeral? y.appArg! != some 0 then
    let j ← intern y.appArg!
    y := mkApp y.appFn! (← get).xs[j]!
  let i ← internCore y
  if x != y then
    let mark := x.isAppOf ``Real.log || x.isAppOf ``Real.logb
    modify fun s => { s with
      ids := s.ids.insert x i
      marked := if mark then s.marked ||| (1 <<< i) else s.marked}
  return i

def sideVar (x : Expr) : M Side := do
  if numeral? x == some 0 then return .zero
  if x.isAppOfArity ``Rules.Scale.K 3 then
    if let some n := numeral? (x.getArg! 1) then
      if let some d := numeral? (x.getArg! 2) then
        return .var (← intern (mkApp2 x.appFn!.appFn! (mkRawNatLit n) (mkRawNatLit d)))
  return .var (← intern x)

/-- Parse a linear template. Deliberately does not descend into arbitrary
user arguments when matching a variable here. -/
partial def parseSide (args : Array Expr) (pat : Expr) : M Side := do
  match_expr (meta := false) pat with
  | RealTerm.neg a => return .neg (← parseSide args a)
  | RealTerm.add a b => return .add (← parseSide args a) (← parseSide args b)
  | RealTerm.scale n a =>
    let some n := numeral? (n.instantiateRev args)
      | throwError "scl: nonliteral in rule template '{pat}'"
    return .scale n (← parseSide args a)
  | _ => sideVar (pat.instantiateRev args)

def parseLit (args : Array Expr) (pat : Expr) : M Lit := do
  let (r, a, b) ← match_expr (meta := false) pat with
    | LE.le _ _ a b => pure (.le, a, b)
    | LT.lt _ _ a b => pure (.lt, a, b)
    | Eq _ a b => pure (.eq, a, b)
    | _ => throwError "scl: expected inequality in rule template"
  return ⟨r, ← parseSide args a, ← parseSide args b⟩

partial def emit (rank : Nat) (args : Array Expr) (pat : Expr) (pf : Expr) : M Unit := do
  if pat.isAppOfArity ``And 2 then
    emit rank args pat.appFn!.appArg! (.proj ``And 0 pf)
    emit rank args pat.appArg! (.proj ``And 1 pf)
  else
    chain args pat []
where
  chain args pat rev := do
    match pat with
    | .forallE _ guard pat _ =>
      chain (args.push (.sort .zero)) pat ((← parseLit args guard) :: rev)
    | _ =>
      add {guards := rev.reverse, result := ← parseLit args pat, pf := .pure pf, rank}

def lemmaAt (lem : Name) (args : Array Expr) (us : List Level := []) (rank : Nat := 0) : M Unit := do
  let info ← getConstInfo lem
  let type := if us.isEmpty then info.type else info.instantiateTypeLevelParams us
  let pat := args.foldl (fun t _ => t.bindingBody!) type
  emit rank args pat (mkAppN (mkConst lem us) args)

structure Scalar where
  neg : Bool
  n : Nat
  d : Nat
  pf : Expr
  deriving Inhabited

def small? (x : Expr) : Option Nat := (numeral? x).filter fun n => n.log2 < 1024

def natValue? (x : Expr) : Option Nat := do
  if let some n := small? x then return n
  match_expr (meta := false) x with
  | HPow.hPow α β _ _ a k =>
    guard (α.isConstOf ``Nat && β.isConstOf ``Nat)
    let a ← small? a
    let k ← small? k
    guard (k ≤ 256 && k * (a.log2 + 1) ≤ 1024)
    return a ^ k
  | _ => failure

def simple? (x : Expr) : Option Scalar := do
  match_expr (meta := false) x with
  | Nat.cast _ _ a =>
    return ⟨false, ← natValue? a, 1, mkApp (mkConst ``Rules.Scale.nat) a⟩
  | Int.cast _ _ a =>
    if a.isAppOfArity ``Neg.neg 3 then
      let n ← small? a.appArg!
      return ⟨true, n, 1, mkApp (mkConst ``Rules.Scale.intNeg) (mkRawNatLit n)⟩
    let n ← small? a
    return ⟨false, n, 1, mkApp (mkConst ``Rules.Scale.int) (mkRawNatLit n)⟩
  | OfScientific.ofScientific _ _ a b e =>
    let n ← small? a
    let k ← small? e
    guard (k ≤ 256)
    if b.isConstOf ``Bool.true then
      return ⟨false, n, 10 ^ k, mkApp2 (mkConst ``Rules.Scale.decimal) a e⟩
    guard (b.isConstOf ``Bool.false)
    return ⟨false, n * 10 ^ k, 1, mkApp2 (mkConst ``Rules.Scale.decimalPos) a e⟩
  | Rules.L b a =>
    match ← (if isTwo a then some 2 else numeral? a) with
    | 1 => return ⟨false, 0, 1, mkApp (mkConst ``Rules.Scale.logOne) b⟩
    | 2 =>
      guard (b.isConstOf ``Bool.true)
      return ⟨false, 1, 1, mkConst ``Rules.Scale.logTwo⟩
    | _ => failure
  | _ =>
    match ← small? x with
    | 0 => return ⟨false, 0, 1, mkConst ``Rules.Scale.zero⟩
    | 1 => return ⟨false, 1, 1, mkConst ``Rules.Scale.one⟩
    | n => return ⟨false, n, 1, mkApp (mkConst ``Rules.Scale.nat) (mkRawNatLit n)⟩

def Scalar.args (c : Scalar) : Array Expr := #[toExpr c.neg, mkRawNatLit c.n, mkRawNatLit c.d]
def homogeneous (ty : Name) (α β : Expr) := α.isConstOf ty && β.isConstOf ty

partial def scalar? (x : Expr) (depth := 5) : Option Scalar := do
  if depth == 0 then return ← simple? x
  let k := depth - 1
  match_expr (meta := false) x with
  | Neg.neg _ _ a =>
    let s ← scalar? a k
    return { s with neg := !s.neg, pf := mkAppN (mkConst ``Rules.Scale.negate) (#[a] ++ s.args ++ #[s.pf]) }
  | Inv.inv _ _ a =>
    let s ← scalar? a k
    guard (s.n > 0)
    return ⟨s.neg, s.d, s.n, mkAppN (mkConst ``Rules.Scale.inv) (#[a] ++ s.args ++ #[s.pf])⟩
  | HPow.hPow α β _ _ a e =>
    guard (α.isConstOf ``Real && β.isConstOf ``Nat)
    let t ← numeral? e
    guard (t ≤ 256)
    let s ← scalar? a k
    guard (!s.neg && t * (max s.n.log2 s.d.log2 + 1) ≤ 2048)
    return ⟨false, s.n ^ t, s.d ^ t, mkApp5 (mkConst ``Rules.Scale.pow)
      a e (mkRawNatLit s.n) (mkRawNatLit s.d) s.pf⟩
  | HMul.hMul α β _ _ a b => both k α β a b false
  | HDiv.hDiv α β _ _ a b => both k α β a b true
  | _ => simple? x
where
  both k α β a b (div : Bool) := do
    guard (homogeneous ``Real α β)
    let s ← scalar? a k
    let t ← scalar? b k
    let n := s.n * (if div then t.d else t.n)
    let d := s.d * (if div then t.n else t.d)
    guard (d != 0 && max n.log2 d.log2 < 2048)
    let lem := mkConst (if div then ``Rules.Scale.div else ``Rules.Scale.mul)
    return ⟨s.neg != t.neg, n, d, mkAppN lem (#[a, b] ++ s.args ++ t.args ++ #[s.pf, t.pf])⟩

/-- `none` operand means 1. -/
def scaled? (z : Expr) : Option (Scalar × Option Expr) := do
  if let some s := scalar? z then return (s, none)
  match_expr (meta := false) z with
  | HMul.hMul α β _ _ a b =>
    guard (homogeneous ``Real α β)
    if let some s := scalar? a then
      return ({s with pf := app ``Rules.Scale.left a b s}, some b)
    let s ← scalar? b
    return ({s with pf := app ``Rules.Scale.right a b s}, some a)
  | _ => failure
where
  app lem a b (s : Scalar) := mkAppN (mkConst lem) (#[a, b] ++ s.args ++ #[s.pf])

def coeff (n : Nat) (x : Side) : Side := if n == 1 then x else .scale n x

def orUnit (x : Option Expr) : M Expr := do return x.getD (← get).xs[0]!

def scaleLinear (i : Nat) (z : Expr) (s : Scalar) (x : Option Expr) : M Unit := do
  if i == 0 then return
  let x ← orUnit x
  if s.n == 0 then lemmaAt ``Rules.Scale.zeroLinear #[z, x, toExpr s.neg, mkRawNatLit s.d, s.pf]
  else
    let y := coeff s.n (← sideVar x)
    add {
      result := .eq (coeff s.d (.var i)) (if s.neg then .neg y else y)
      pf := .pure (mkApp6 (mkConst ``Rules.Scale.linear) z x
        (toExpr s.neg) (mkRawNatLit s.n) (mkRawNatLit (s.d - 1)) s.pf)
    }

def scaleLog (b z : Expr) (s : Scalar) (x : Option Expr) : M Bool := do
  if s.n == 0 then
    lemmaAt ``Rules.Scale.liftZero #[b, z, ← orUnit x, toExpr s.neg, mkRawNatLit s.d, s.pf]
    return true
  if s.n == s.d then
    lemmaAt ``Rules.Scale.liftSame #[b, z, ← orUnit x, toExpr s.neg, mkRawNatLit (s.d - 1), s.pf]
    return true
  let some x := x | do
    lemmaAt ``Rules.Scale.liftUnit (#[b, z] ++ s.args ++ #[s.pf])
    return true
  lemmaAt ``Rules.Scale.lift (#[b, z, x] ++ s.args ++ #[s.pf, Farkas.finishTrue])
  return false

/-- Keep exact log relations for powers/products of a few small primes,
particularly powers of 2 and 10. -/
def visitK (b : Expr) (n d : Nat) : M Unit := do
  if n == 0 || d == 0 || n.log2 > 4096 then return
  let t := Farkas.finishTrue
  let x := mkRawNatLit n
  if d != 1 then
    if n == 1 then lemmaAt ``Rules.Scale.Kinv #[b, mkRawNatLit d]
    else lemmaAt ``Rules.Scale.Kdiv #[b, x, mkRawNatLit d, t]
  else if n == 1 then lemmaAt ``Rules.Scale.K1 #[b]
  else if n == 2 then lemmaAt ``Rules.Scale.K2 #[b]
  else
    for p in [2, 3, 5, 7] do
      if p < n && n % p == 0 then
        let mut k := 0
        let mut v := n
        for _ in [:256] do
          if v % p != 0 then break
          k := k + 1; v := v / p
        let a := #[b, x, mkRawNatLit k, mkRawNatLit p]
        if v == 1 then lemmaAt ``Rules.Scale.Kpower (a.push t)
        else lemmaAt ``Rules.Scale.Kproduct (a ++ #[mkRawNatLit v, t, t])
        return
    let d' := min 256 (65536 / (n.log2 + 1))
    let l := (n ^ d').log2
    lemmaAt ``Rules.Scale.enclose #[b, x, mkRawNatLit d', mkRawNatLit l, mkRawNatLit (l + 1), t, t]

def visitNat (x : Expr) : M Unit := do
  if (numeral? x).isSome then return
  lemmaAt ``Rules.nat_rules #[x]
  match_expr (meta := false) x with
  | Int.toNat a => lemmaAt ``Rules.int_toNat #[a]
  | Int.natAbs a => lemmaAt ``Rules.int_natAbs #[a]
  | Nat.succ a => lemmaAt ``Rules.nat_succ #[a]
  | HAdd.hAdd α β _ _ a b => if homogeneous ``Nat α β then lemmaAt ``Rules.nat_add #[a, b]
  | HMul.hMul α β _ _ a b => if homogeneous ``Nat α β then lemmaAt ``Rules.nat_mul #[a, b]
  | HSub.hSub α β _ _ a b => if homogeneous ``Nat α β then lemmaAt ``Rules.nat_sub #[a, b]
  | HDiv.hDiv α β _ _ a b => if homogeneous ``Nat α β then lemmaAt ``Rules.nat_div #[a, b]
  | HPow.hPow α β _ _ a b => if homogeneous ``Nat α β then lemmaAt ``Rules.nat_pow #[a, b]
  | Min.min _ _ a b => lemmaAt ``Rules.nat_min #[a, b]
  | Max.max _ _ a b => lemmaAt ``Rules.nat_max #[a, b]
  | Nat.floor α _ _ _ a => if α.isConstOf ``Real then lemmaAt ``Rules.nat_floor #[a]
  | Nat.ceil α _ _ _ a => if α.isConstOf ``Real then lemmaAt ``Rules.nat_ceil #[a]
  | _ => return

def visitInt (x : Expr) : M Unit := do
  lemmaAt ``Rules.int_rules #[x]
  match_expr (meta := false) x with
  | Nat.cast _ _ a => lemmaAt ``Rules.int_nat #[a]
  | HAdd.hAdd α β _ _ a b => if homogeneous ``Int α β then lemmaAt ``Rules.int_add #[a, b]
  | HMul.hMul α β _ _ a b => if homogeneous ``Int α β then lemmaAt ``Rules.int_mul #[a, b]
  | HSub.hSub α β _ _ a b => if homogeneous ``Int α β then lemmaAt ``Rules.int_sub #[a, b]
  | Neg.neg _ _ a => lemmaAt ``Rules.int_neg #[a]
  | HPow.hPow α β _ _ a b =>
    if α.isConstOf ``Int && β.isConstOf ``Nat then lemmaAt ``Rules.int_pow #[a, b]
  | Min.min _ _ a b => lemmaAt ``Rules.int_min #[a, b]
  | Max.max _ _ a b => lemmaAt ``Rules.int_max #[a, b]
  | _root_.abs _ _ _ a => lemmaAt ``Rules.int_abs #[a]
  | Int.floor α _ _ _ a => if α.isConstOf ``Real then lemmaAt ``Rules.int_floor #[a]
  | Int.ceil α _ _ _ a => if α.isConstOf ``Real then lemmaAt ``Rules.int_ceil #[a]
  | _ => return

def intPow (b x k : Expr) (z : Bool) : M Unit := do
  let pick (pos neg : Name) := if z then neg else pos
  let preset := lemmaAt (pick ``Rules.pow_rules ``Rules.zpow_rules) #[b, x, k]
  let literal := if z then k.int? else (numeral? k).map Int.ofNat
  if let some n := literal.filter (fun n => n.natAbs.log2 ≤ 1024) then
    if !z && n > 0 then lemmaAt ``Rules.npowLit #[b, x, k, Farkas.finishTrue]
    else preset
    let h := if z then toExpr (n / 2) else mkRawNatLit (n.toNat / 2)
    if n%2 == 0 then
      lemmaAt (pick ``Rules.powEvenRules ``Rules.zpowEvenRules)
        #[x, k, mkApp (mkConst (pick ``Rules.powEven ``Rules.zpowEven)) h]
    else
      lemmaAt (pick ``Rules.powOddRules ``Rules.zpowOddRules)
        #[x, k, mkApp (mkConst (pick ``Rules.powOdd ``Rules.zpowOdd)) h]
  else
    preset
    lemmaAt (pick ``Rules.powEither ``Rules.zpowEither) #[x, k]

/-- Extra rules on nonzeroness via absolute values. -/
def visitAbs (b x : Expr) : M Unit := do
  if let some (s, y) := scaled? x then
    if s.n != 0 then
      if let some a := y then
        lemmaAt ``Rules.Scale.scaleAbs (#[b, x, a] ++ s.args ++ #[s.pf, Farkas.finishTrue])
    return
  match_expr (meta := false) x with
  | Neg.neg _ _ a => lemmaAt ``Rules.negAbs #[a]
  | Inv.inv _ _ a => lemmaAt ``Rules.invAbs #[a]
  | HMul.hMul α β _ _ a y =>
    if homogeneous ``Real α β then lemmaAt ``Rules.mulAbs #[b, a, y]
  | HPow.hPow α β _ _ a y =>
    if !α.isConstOf ``Real then return
    let β ← withReducible (whnf β)
    if β.isConstOf ``Nat then lemmaAt ``Rules.powAbs #[a, y]
    if β.isConstOf ``Int then lemmaAt ``Rules.zpowAbs #[a, y]
  | _ => return

def visit (i : Nat) : M Unit := do
  let c ← readThe Cfg
  let b := cfgBin c
  let x := (← get).xs[i]!
  if c.abs then visitAbs b x
  if let some (s, y) := scaled? x then
    scaleLinear i x s y
    if !x.isAppOf ``Rules.L then return
  match_expr (meta := false) x with
  | HAdd.hAdd α β _ _ a y => if homogeneous ``Real α β then lemmaAt ``Rules.add_rule #[a, y]
  | HSub.hSub α β _ _ a y => if homogeneous ``Real α β then lemmaAt ``Rules.sub_rule #[a, y]
  | Neg.neg _ _ a =>
    lemmaAt ``Rules.neg_rule #[a]
    lemmaAt ``Rules.L_neg #[b, a]
  | HMul.hMul α β _ _ a y =>
    if homogeneous ``Real α β then
      lemmaAt ``Rules.mul_rules #[b, a, y]
      lemmaAt ``Rules.weak_mul_rules #[b, a, y] (rank := 200)
      if let .var l ← sideVar a then
        if let .var r ← sideVar y then
          modify fun s => {s with products := s.products.insert i (l, r)}
  | Inv.inv _ _ a =>
    lemmaAt ``Rules.inv_rules #[b, a]
  | HPow.hPow α β _ _ a y =>
    if !α.isConstOf ``Real then return
    let β ← withReducible (whnf β)
    if c.binary && isTwo a then
      let pf := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Real) a
      if β.isConstOf ``Real then
        lemmaAt ``Rules.rpowTwo #[a, y, pf]
        return
      if β.isConstOf ``Nat then
        lemmaAt ``Rules.npowTwo #[a, y, pf]
        return
    if β.isConstOf ``Real then lemmaAt ``Rules.rpow_rules #[b, a, y]
    else if β.isConstOf ``Nat then intPow b a y false
    else if β.isConstOf ``Int then intPow b a y true
  | Max.max _ _ a y => lemmaAt ``Rules.max_rules #[a, y]
  | Min.min _ _ a y => lemmaAt ``Rules.min_rules #[a, y]
  | _root_.abs _ _ _ a =>
    lemmaAt ``Rules.abs_rules #[b, a]
    if !c.abs then visitAbs b a
  | Norm.norm α _ a =>
    if α.isConstOf ``Complex then lemmaAt ``Rules.complex_norm #[a]
  | Real.pi => lemmaAt ``Rules.pi_rules #[]
  | Real.log a =>
    if !c.binary then return -- already transformed atHead
    lemmaAt ``Rules.real_log_true #[a]
    if numeral? a == some 2 then lemmaAt ``Rules.real_log_two #[]
  | Real.logb a y =>
    lemmaAt ``Rules.logb_rule #[b, a, y]
  | Real.exp a => lemmaAt (if c.binary then ``Rules.exp_true else ``Rules.exp_false) #[a]
  | Real.sqrt a => lemmaAt ``Rules.sqrt_rule #[a]
  | Rules.L b' a =>
    let anchor := b' == b && ((numeral? a).any fun n => n == 1 || n == 2)
    let mut done := anchor
    if !done then
      if let some (s, y) := scaled? a then
        done ← scaleLog b' a s y
    if !done then
      lemmaAt ``Rules.log_rules #[b', a] (rank := 10)
      lemmaAt ``Rules.weak_growth #[b', a] (rank := 100)
    if b' == b then
      if let .var j ← sideVar a then
        modify fun s => {s with logs := s.logs.set! j (some i)}
  | Rules.Scale.K b' a y =>
    if let some n := numeral? a then
      if let some d := numeral? y then visitK b' n d
  | Nat.cast _ _ a => visitNat a
  | Int.cast _ _ a => visitInt a
  | _ => return

partial def close : M Unit := do
  let i := (← get).visited
  if i < (← get).xs.size then
    modify fun s => {s with visited := i + 1}
    visit i
    close

def deepen (first : Bool) (skip : Expr → Bool) : M Unit := do
  let bits := (← get).marked
  -- Avoid introducing logarithms for a purely linear diagram.
  if first && bits == 0 && (← get).logs.countP Option.isSome ≤ 2 then return
  let L := logFn (← readThe Cfg)
  for i in [:(← get).xs.size] do
    if (← get).logs[i]!.isNone then
      let x := (← get).xs[i]!
      if !skip x && (!first || !x.isAppOf ``Rules.L || bits.testBit i) then discard <| intern (mkApp L x)
  close

def seed : M Nat := do
  let c ← readThe Cfg
  let b := cfgBin c
  lemmaAt ``Rules.one_rule #[]
  lemmaAt ``Rules.log_one_rule #[b]
  if !c.binary then lemmaAt ``Rules.log_two_false #[]
  let two ← twoTerm
  intern (mkApp (logFn c) two)

structure Problem where
  xs : Array Expr
  rules : Array Rule
  edges : Edges

def problem (logTwo : Nat) : M Problem := do
  close
  let s ← get
  return ⟨s.xs, s.rules, {binary := (← readThe Cfg).binary, one := 0, logTwo, log := s.logs}⟩

def Problem.size (p : Problem) : String := s!"{p.xs.size} vars / {p.rules.size} rules"

end OAI.NumberTheory.Transcendence.Arith.Scl.Gen
end

/-!
# Distributivity

The diagram already supports scale-separated inequalities through
logs even without using distributivity explicitly. Here we target
tighter ones and exact cancellation, by lifting linear relations
to products. A particularly important case: the law of exponents
`L(x^(a+b)) = (a+b)*Lx = a*Lx + b*Lx`.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Monomial

public section

namespace Proof

theorem rfl' (x : ℝ) : x = x := rfl
theorem left (x : ℝ) : 1 * x = x := one_mul x
theorem right (x : ℝ) : x * 1 = x := mul_one x
theorem single (x : ℝ) : x = x * 1 := (mul_one x).symm

theorem takeL (x a b c : ℝ) (h : a * b = c) : (x * a) * b = x * c := by rw [mul_assoc, h]
theorem takeR (x a b c : ℝ) (h : a * b = c) : a * (x * b) = x * c := by rw [mul_left_comm, h]
theorem merge (x y a b c : ℝ) (e : x = a) (f : y = b) (h : a * b = c) : x * y = c := by rw [e, f, h]
theorem join (x y z : ℝ) (e : x = z) (f : y = z) : x = y := e.trans f.symm

theorem zero (d : ℝ) : d * 0 = 0 := mul_zero d
theorem neg (d x y : ℝ) (e : d * x = y) : d * (-x) = -y := by rw [mul_neg, e]

theorem add (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) : d * (x + y) = a + b := by rw [mul_add, e, f]
theorem scale (d : ℝ) (n : Nat) (x y : ℝ) (e : d * x = y) : d * (n * x) = n * y := by rw [mul_left_comm, e]

theorem scaleR (d : ℝ) (n : Nat) (x y : ℝ) (e : d * x = y) : d * (x * n) = n * y :=
  by rw [mul_comm x]; exact scale d n x y e
theorem nat (d : ℝ) (n : Nat) (y : ℝ) (e : d * 1 = y) : d * n = n * y :=
  by simpa using scale d n 1 y e

theorem dist (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) (h : x = y) : a = b := by rw [← e, h, f]

theorem gap (x y : ℝ) : y = x + (y - x) := (add_sub_cancel _ _).symm
theorem gapL (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) :
    a = b + -(d * (y - x)) := by rw [mul_sub, e, f]; ring

theorem gapR (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) :
    b = a + d * (y - x) := by rw [mul_sub, e, f]; ring

theorem grew (x y : ℝ) (h : x < y) : 0 < y - x := sub_pos.mpr h

end Proof

end
public meta section
open Lean

/-- Canonical AC key; sorted list of variable IDs (repetitions allowed). -/
abbrev Key := List Nat

def combine (a b : Key) : Key := a.merge b (· ≤ ·)

structure Env where
  mul : Expr
  sub : Expr
  one : Expr
  deriving Inhabited

/-- A proof that a term agrees with the denotation of a key. -/
structure Rep where
  key : Key
  val : Expr
  cert : Thunk (Expr × Expr) -- normal chain, proof
  deriving Inhabited

def Rep.unit (e : Env) : Rep :=
  ⟨[], e.one, Thunk.mk fun _ => (e.one, mkApp (mkConst ``Proof.rfl') e.one)⟩

def Rep.atom (e : Env) (i : Nat) (x : Expr) : Rep :=
  ⟨[i], x, Thunk.mk fun _ => (mkApp2 e.mul x e.one, mkApp (mkConst ``Proof.single) x)⟩

partial def merge (e : Env) (l r : Key) (a b : Expr) : Expr × Expr :=
  match l, r with
  | [], _ => (b, mkApp (mkConst ``Proof.left) b)
  | _, [] => (a, mkApp (mkConst ``Proof.right) a)
  | i :: is, j :: js =>
    if i <= j then
      let x := a.appFn!.appArg!
      let (c, p) := merge e is r a.appArg! b
      (mkApp2 e.mul x c, mkApp5 (mkConst ``Proof.takeL) x a.appArg! b c p)
    else
      let x := b.appFn!.appArg!
      let (c, p) := merge e l js a b.appArg!
      (mkApp2 e.mul x c, mkApp5 (mkConst ``Proof.takeR) x a b.appArg! c p)

def Rep.mul (e : Env) (a b : Rep) : Rep where
  key := combine a.key b.key
  val := mkApp2 e.mul a.val b.val

  cert := Thunk.mk fun _ =>
    let (u, p) := a.cert.get
    let (v, q) := b.cert.get
    let (w, h) := merge e a.key b.key u v
    (w, mkApp8 (mkConst ``Proof.merge) a.val b.val u v w p q h)

def join (a b : Rep) : Expr :=
  if a.val == b.val then mkApp (mkConst ``Proof.rfl') a.val
  else
    let (t, p) := a.cert.get
    mkApp5 (mkConst ``Proof.join) a.val b.val t p b.cert.get.2

structure Entry where
  rep : Rep
  idx : Nat
  deriving Inhabited

structure Table where
  e : Env
  base : Array Rep
  entries : Std.HashMap Key Entry
  deriving Inhabited

def Table.find? (t : Table) (k : Key) : Option Entry := t.entries[k]?

def Table.add (t : Table) (r : Rep) (i : Nat) : Table :=
  {t with entries := t.entries.insert r.key ⟨r, i⟩}

def Env.mkM : Gen.M Env := do
  -- Read real operations from theorem conclusions.
  let l := (← getConstInfo ``Proof.left).type.bindingBody!.appFn!.appArg!
  let g := (← getConstInfo ``Proof.gap).type.bindingBody!.bindingBody!.appArg!.appArg!
  return ⟨l.appFn!.appFn!, g.appFn!.appFn!, (← get).xs[0]!⟩

/-- Flatten products, capped to keep keys short. -/
partial def baseReps (e : Env) (s : Gen.State) (arity : Nat) : Array Rep := Id.run do
  let mut rs : Array (Option Rep) := Array.replicate s.xs.size none
  for i in [:rs.size] do rs := (dfs rs i 0).2
  return rs.map Option.get!
where
  dfs (rs : Array (Option Rep)) (i depth : Nat) : Rep × Array (Option Rep) :=
    if let some r := rs[i]! then (r, rs)
    else
      let x := s.xs[i]!
      let r := if i == 0 then Rep.unit e else Rep.atom e i x
      let rs := rs.set! i (some r)
      if depth >= 32 then (r, rs) else
      if let some (j, k) := s.products[i]? then
        let (a, rs) := dfs rs j (depth + 1)
        let (b, rs) := dfs rs k (depth + 1)
        if a.key.length + b.key.length > arity ||
            a.key.contains i || b.key.contains i then (r, rs)
        else
          let r := {Rep.mul e a b with val := x}
          (r, rs.set! i (some r))
      else (r, rs)

def table (arity : Nat) : Gen.M Table := do
  let e ← Env.mkM
  let mut t : Table := ⟨e, baseReps e (← get) arity, ∅⟩
  for r in t.base, i in [:t.base.size] do
    if let some o := t.find? r.key then
      Gen.add {
        result := .eq (.var i) (.var o.idx)
        pf := .pure (Thunk.mk fun _ => join r o.rep)
      }
    else t := t.add r i
  return t

/-- Witness `d*x=y`, independent of facts. -/
structure Hom where
  x : Expr
  y : Expr
  pf : Expr

def Hom.zero (d : Expr) : Hom :=
  let z := mkConst ``RealTerm.zero
  ⟨z, z, mkApp (mkConst ``Proof.zero) d⟩

def Hom.add (d : Expr) (a b : Hom) : Hom :=
  let f := mkApp2 (mkConst ``RealTerm.add)
  ⟨f a.x b.x, f a.y b.y, mkApp7 (mkConst ``Proof.add) d a.x b.x a.y b.y a.pf b.pf⟩

def Hom.neg (d : Expr) (a : Hom) : Hom :=
  let f := mkApp (mkConst ``RealTerm.neg)
  ⟨f a.x, f a.y, mkApp4 (mkConst ``Proof.neg) d a.x a.y a.pf⟩

def Hom.scale (d : Expr) (n : Nat) (a : Hom) : Hom :=
  let k := mkRawNatLit n
  let f := mkApp2 (mkConst ``RealTerm.scale) k
  ⟨f a.x, f a.y, mkApp5 (mkConst ``Proof.scale) d k a.x a.y a.pf⟩

def Hom.scaleR (d : Expr) (n : Nat) (a : Hom) : Hom :=
  let k := mkRawNatLit n
  ⟨mkApp2 (mkConst ``RealTerm.scaleRight) a.x k, mkApp2 (mkConst ``RealTerm.scale) k a.y,
    mkApp5 (mkConst ``Proof.scaleR) d k a.x a.y a.pf⟩

def Hom.nat (d : Expr) (n : Nat) (a : Hom) : Hom :=
  let k := mkRawNatLit n
  ⟨mkApp (mkConst ``RealTerm.nat) k, mkApp2 (mkConst ``RealTerm.scale) k a.y,
    mkApp4 (mkConst ``Proof.nat) d k a.y a.pf⟩

abbrev Step := Side × Thunk Hom

@[specialize]
def morph {M} [Monad M] (d : Expr) (atom : Nat → M Step) : Side → M Step
  | .zero => return (.zero, Thunk.mk fun _ => .zero d)
  | .var i => atom i
  | .neg x => do
    let (y, h) ← morph d atom x
    return (.neg y, Thunk.mk fun _ => .neg d h.get)
  | .scale n x => do
    let (y, h) ← morph d atom x
    return (.scale n y, Thunk.mk fun _ => .scale d n h.get)
  | .scaleRight x n => do
    let (y, h) ← morph d atom x
    return (.scale n y, Thunk.mk fun _ => .scaleR d n h.get)
  | .nat i n => do
    let (y, h) ← atom i
    return (.scale n y, Thunk.mk fun _ => .nat d n h.get)
  | .add x y => do
    let (a, h) ← morph d atom x
    let (b, k) ← morph d atom y
    return (.add a b, Thunk.mk fun _ => .add d h.get k.get)

def liftRule (xs : Array Expr) (d : Expr) (r : Rule) (a b : Step) : Rule where
  guards := r.guards
  result := .eq a.1 b.1
  pf := r.pf.map fun f =>
    let h := a.2.get
    let k := b.2.get
    let args := (List.range r.guards.length).reverse.map mkBVar
    let body := mkApp8 (mkConst ``Proof.dist) d h.x k.x h.y k.y h.pf k.pf (mkAppN f args.toArray)
    r.guards.foldr (fun g t => .lam `h (g.real xs) t .default) body

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial

public meta section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Expand
open Lean Monomial

structure Cfg where
  budget : Nat := 40
  arity : Nat := 6
  degree : Nat := 2

/-- Rewrite a factor `x` using a linear decomposition from the diagram.
If guarded (e.g. log of a product requiring nonzero), lifts will
have the same guards. -/
structure Rewrite where
  rel : Lit
  cost : Nat
  rules : List Rule

def rewrites (xs : Array Expr) (rs : Array Rule) (first : Nat) : Array (Option Rewrite) := Id.run do
  let mut out : Array (Option Rewrite) := Array.replicate xs.size none
  for i in [first:rs.size] do
    let r := rs[i]!
    if r.rank != 0 || r.result.r != .eq then continue
    let [(x, c)] := r.result.lhs.fma [] 1 | continue
    if x == 0 || c == 0 then continue
    let terms := r.result.rhs.fma [] 1
    if terms.any (fun p => p.1 == x) then continue
    let guarded := !r.guards.isEmpty
    if guarded && (terms.isEmpty || !xs[x]!.isAppOf ``Rules.L) then continue
    let cost := guarded.toNat + if terms.length > 1 then 2 else 0
    if let some old := out[x]! then
      if old.cost <= cost then
        if guarded && old.cost == cost && old.rel == r.result then
          out := out.set! x (some {old with rules := r :: old.rules})
        continue
    out := out.set! x (some ⟨r.result, cost, [r]⟩)
  return out

def choose? (rules : Array (Option Rewrite)) (m : Key) : Option (Rewrite × Nat) :=
  m.foldl (fun o i => match rules[i]! with
    | none => o
    | some r => if o.any (fun p => p.1.cost <= r.cost) then o else some (r, i)) none

structure State where
  t : Table
  keys : Array Key := #[]
  deriving Inhabited

abbrev M := StateRefT State Gen.M

/-- Return representative; introduce a new variable if necessary. -/
def enter (r : Rep) : M Entry := do
  if let some o := (← get).t.find? r.key then return o
  let i ← Gen.intern r.val
  modify fun s => {s with t := s.t.add r i, keys := s.keys.push r.key}
  return ⟨r, i⟩

/-- Representative of a key. Prefer reusing existing terms. Does not add. -/
def repr (t : Table) : Key → Rep
  | [] => Rep.unit t.e
  | i :: is =>
    if let some o := t.find? (i :: is) then o.rep
    else
      let a := Rep.atom t.e i t.base[i]!.val
      if is.isEmpty then a else Rep.mul t.e a (repr t is)

def multiply (d x : Rep) : M (Entry × Step) := do
  let prod := Rep.mul (← get).t.e d x
  let o ← enter prod
  return (o, .var o.idx, Thunk.mk fun _ => ⟨x.val, o.rep.val, join prod o.rep⟩)

def atom (d : Rep) (i : Nat) : M Step := do
  return (← multiply d (← get).t.base[i]!).2

def expand (cfg : Cfg) (xs : Array Expr) (rules : Array (Option Rewrite)) : M Unit := do
  -- Queue all nonsingleton keys of ground products.
  modify fun s => Id.run do
    let mut keys := #[]
    for r in s.t.base, i in [:s.t.base.size] do
      if r.key.length >= 2 && ((s.t.find? r.key).any fun o => o.idx == i) then keys := keys.push r.key
    return {s with keys}
  let limit := (← get).keys.size + cfg.budget
  for j in [:limit] do
    if (← get).keys.size >= limit then break
    let some m := (← get).keys[j]? | break
    if m.length < 2 || m.length > cfg.arity then continue
    let some (rw, i) := choose? rules m | continue
    if m.length > cfg.degree && !(m.length <= cfg.degree + 1 && rw.cost <= 1) then continue
    -- rare: recursive keys with stale non-atom; skip
    if (← get).t.base[i]!.key != [i] then continue
    let d := repr (← get).t (m.erase i)
    let a ← morph d.val (atom d) rw.rel.lhs
    let b ← morph d.val (atom d) rw.rel.rhs
    for r in rw.rules do Gen.add (liftRule xs d.val r a b)

/-- Remove one key from another. -/
def divide : Key → Key → Option Key
  | m, [] => some m
  | [], _ :: _ => none
  | i :: is, j :: js =>
    if i > j then none
    else if i == j then divide is js
    else (divide is (j :: js)).map (i :: ·)

/-- Given x < y, and some monomial d multiplying one side,
introduce gap g=y-x and the product dg as well. -/
def gapsFor (pf : Pf) (x y : Rep) (keys : Array Key) (budget : Nat) :
    M Nat := do
  let sx := (Gen.scalar? x.val).isSome
  let sy := (Gen.scalar? y.val).isSome
  if sx && sy then return budget
  let mut k := budget
  let mut done : Std.HashSet Key := ∅
  let g := mkApp2 (← get).t.e.sub y.val x.val
  for (p, ps, left) in [(x, sx, true), (y, sy, false)] do
    if ps then continue
    for m in keys do
      if k == 0 then return k
      let some u := divide m p.key | continue
      if u.isEmpty || done.contains u then continue
      if done.isEmpty then
        Gen.add {
          result := .lt .zero (.var (← Gen.intern g))
          pf := pf.map (mkApp3 (mkConst ``Proof.grew) x.val y.val)
        }

      done := done.insert u
      k := k - 1
      let d := repr (← get).t u
      let (_, a, e) ← multiply d x
      let (_, b, f) ← multiply d y
      let i ← Gen.intern (mkApp2 (← get).t.e.mul d.val g)
      Gen.add {
        result := if left then .eq a (.add b (.neg (.var i))) else .eq b (.add a (.var i))
        pf := .pure (Thunk.mk fun _ =>
          mkApp7 (mkConst (if left then ``Proof.gapL else ``Proof.gapR))
            d.val x.val y.val e.get.y f.get.y e.get.pf f.get.pf)
      }
  return k

def main (cfg : Cfg) (xs : Array Expr) (rs : Array Rule) (first : Nat)
    (outer : Expr → Bool) : M Unit := do
  expand cfg xs (rewrites xs rs first)
  let keys := (← get).keys
  if keys.isEmpty then return
  let mut k := 12
  for j in [:first] do
    if k == 0 then break
    let r := rs[j]!
    if !r.guards.isEmpty then continue
    let ⟨.lt, .var a, .var b⟩ := r.result | continue
    if !outer xs[a]! || !outer xs[b]! then continue
    k ← gapsFor r.pf (← get).t.base[a]! (← get).t.base[b]! keys k

def run (cfg : Cfg) (first : Nat) (outer : Expr → Bool) : Gen.M Unit := do
  if (← get).products.isEmpty then return
  let xs := (← get).xs
  let rs := (← get).rules
  StateRefT'.run' (main cfg xs rs first outer) { t := ← table cfg.arity }
  Gen.close

end OAI.NumberTheory.Transcendence.Arith.Scl.Expand
end
