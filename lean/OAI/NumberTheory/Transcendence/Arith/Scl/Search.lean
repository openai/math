module

public import OAI.NumberTheory.Transcendence.Arith.Scl.Rules

/-!
# Search backend for `scl`

Input: guarded linear equalities and inequalities among real
quantities. Guards are also linear inequalities on those quantities.
Goal: derive a contradiction. We also add rules dynamically based on
the meaning of quantities (e.g., one is the log of another).

Algorithm overview:

* DPLL-style search, with a heuristic preference for saturating
  (finding consequences *without* case-splitting).
  The procedure is incomplete; it may not find the right cuts or
  may run out of resources.
* All the actual logical steps build (lazy) proofs. At a node, we want
  to prove False assuming all current branch literals. A new assumption
  may already give a conflict; there are also other possibilities, e.g.,
  no immediate effect, or triggering a wave of new inferences.
* `State.lp`: linear relaxation. We push unconditional facts (within
  the current branch) into the simplex engine; not the guarded clauses.
  We can check feasibility and get conflict proofs or a satisfying model
  (rational assignment). In particular this suffices for all the linear
  reasoning when there's no other structure.
* `infer`: exploit a rule for a new linear fact, forward when the guards
  are known, or backward when we can prove the negation of the conclusion
  and all guards but one. This uses an oracle (`prove?`: lookup, bounds,
  optionally LP entailment). Assertions to LP are implied by our problem
  and branch literals — *not* necessarily LP consequences of previous
  assertions.
* `State.known` / bounds: knowledge that should also hold in every model
  of the linear relaxation. We try to keep many guards resolved there
  because it's easier on the search. Much cheaper than making an LP query
  per guard, and more useful than just waiting for the model to suggest
  a cut on that guard. Interval propagation (`Bounds` below) is a
  workhorse.
* `Aliases`: direct equalities, also deriving equalities between
  logarithms by congruence.
* `lift`: when asserting a simple inequality, add a rule to lift it
  to logs (on the positive side). New assertions may in turn be lifted.
  E.g., an inequality on products of positives turns into an inequality
  on sums of logs; simplifying and lifting again might turn it into an
  inequality between logs-of-logs.
* `level`:
  1. Saturation loop (`State.step`) on interval bounds and deterministic
     rule propagation (watches for variables whose intervals/signs have
     changed). This doesn't call LP, so is fast and often incomplete.
  2. LP feasibility check. Try more deterministic inference (`eager`
     plugin and low-priority rules).
  3. The current model looks good so far. Find violated rules
     (`RuleViolated`) and run plugin producing suggested cuts by
     additional rules. Attempt deterministic propagation (`infer`)
     using LP queries as well, on a few high-priority cuts. Any new
     fact from such a propagation will cut off the model.
  4. Still stuck? Propose a case split on an unproved guard.
* `solve`: split and recurse if necessary. Conflict proofs come back
  with dependency information. If a branch wasn't used, we can prune.

Search parameters such as priorities and budget charges are heuristics
tuned to inequality problems from the project. Rank field on facts/rules:

* 0: primary; important also to lift. Through 3: used for cut generation,
  e.g., consider cancellations after lifting.
* 10: less useful for cuts; watch heuristic puts less emphasis on
  backward propagation.
* ≥100: don't watch.
* 200: flag to try after saturation (stored in `State.weak`).

The guardrails against excessive resource use are also heuristics.
-/

/-!
# Interval propagation

A fast but incomplete consequence procedure for the linear part.
We have hundreds of terms, and would like to know not just a feasible
assignment but the implied signs, to enable guarded rules. We propagate
explicit bounds on single variables (relative to our unit variable);
these are less sensitive to the choice of simplex basis.

This is a *finite* saturation: we limit the number of changes to
each endpoint. Sign improvements are prioritized.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

public theorem chainWW (a b c : ℝ) (x : a ≤ b) (y : b ≤ c) : a ≤ c := x.trans y
public theorem chainWS (a b c : ℝ) (x : a ≤ b) (y : b < c) : a < c := x.trans_lt y
public theorem chainSW (a b c : ℝ) (x : a < b) (y : b ≤ c) : a < c := x.trans_le y

public meta section
open Lean

/-- Fact concludes a lower bound: `num / den ≤ ±x`. -/
structure Bound where
  num : Int
  den : Nat
  strict : Bool
  pf : Pf -- unused at unit (trivial identity)
  updates : Nat
  deriving Inhabited

/-- Index of a simple sign comparison. -/
def si (x : Nat) (neg strict : Bool) : Nat := 4 * x + 2 * neg.toNat + strict.toNat

@[inline] def Lit.sign? (l : Lit) : Option Nat :=
  if l.r == .eq then none else
  match l.lhs, l.rhs with
  | .zero, .var x => some (si x false l.strict)
  | .var x, .zero => some (si x true l.strict)
  | _, _ => none

structure Bounds where
  u : Nat
  unitPos : Fact
  /-- index 2x = lower bound on x; 2x+1 on -x -/
  arr : Array (Option Bound)
  dirty : Nat := 0
  signs : Array (Option Pf)
  newSigns : Nat := 0

namespace Bounds

def init (n u : Nat) (pos : Fact) : Bounds :=
  let base (k : Int) : Option Bound := some ⟨k, 1, false, default, 0⟩
  let a := Array.replicate (2 * n) none
  ⟨u, pos, (a.set! (2 * u) (base 1)).set! (2 * u + 1) (base (-1)), 0, Array.replicate (4 * n) none, 0⟩

def setSign (b : Bounds) (i : Nat) (p : Pf) : Bounds :=
  if b.signs[i]!.isSome then b else
    {b with signs := b.signs.set! i (some p), newSigns := b.newSigns ||| (1 <<< (i / 4))}

@[inline] def lower (b : Bounds) (x : Nat) (neg : Bool := false) : Option Bound :=
  b.arr[2 * x + neg.toNat]!

private def weight (k : Nat) (x : Nat) : Side :=
  if k == 1 then .var x else if k == 0 then .zero else .scale k (.var x)

private def intWeight (k : Int) (x : Nat) : Side :=
  if k < 0 then .neg (weight k.natAbs x) else weight k.toNat x

def literal (u x : Nat) (neg : Bool) (num : Int) (den : Nat) (strict : Bool) : Lit :=
  let r := if strict then Rel.lt else Rel.le
  if neg then ⟨r, weight den x, intWeight (-num) u⟩
  else ⟨r, intWeight num u, weight den x⟩

def fact (u x : Nat) (neg : Bool) (e : Bound) : Fact :=
  ⟨literal u x neg e.num e.den e.strict, e.pf, 0⟩

/-- Interval upper bound has numerator -num, denominator den. -/
private structure Sum where
  num : Int := 0
  den : Nat := 1
  strict : Bool := false

private def accumulate (b : Bounds) (f : Simplex.Form) (skip : Nat) : Option Sum :=
  go f 0 0 1 false
where
  go (f : Simplex.Form) (i : Nat) (n : Int) (d : Nat) (s : Bool) : Option Sum :=
    match f with
    | [] => some ⟨n, d, s⟩
    | (x, c) :: fs =>
      if i == skip || c == 0 then go fs (i + 1) n d s
      else
        match b.lower x (c > 0) with
        | none => none
        | some e => go fs (i + 1) (n * e.den + (c.natAbs * d : Nat) * e.num) (d * e.den) (s || e.strict)

private abbrev Cert := Array (Fact × Int)

/-- Combination of endpoint facts used for elimination. Its linear form is
`-D * (sum of terms except skip) - n * unit`. -/
private def endpoints (b : Bounds) (f : Simplex.Form) (skip d : Nat) : Cert := Id.run do
  let mut cert := #[]
  let mut i := 0
  for (x, c) in f do
    if i != skip && c != 0 && x != b.u then
      let neg := decide (c > 0)
      let e := (b.lower x neg).get!
      cert := cert.push (fact b.u x neg e, Int.ofNat (c.natAbs * (d / e.den)))
    i := i + 1
  return cert

/-- Contradiction with form assigned nonnegative. -/
private def cut? (b : Bounds) (f : Simplex.Form) (strict : Bool) : Option (Nat × Cert) :=
  let end_ := f.length
  match accumulate b f end_ with
  | some {num, den, strict := s} =>
    if num > 0 || (num == 0 && (s || strict)) then
      let cert := endpoints b f end_ den
      let cert := if num == 0 then cert else cert.push (b.unitPos, num)
      some (den, cert)
    else none
  | none => none

private def shortcut (v : Array Expr) (cert : Cert) (target : Option (Lit × Nat)) : Option Expr := do
  let (t, _) ← target
  guard (cert.size == 1 || cert.size == 2)
  let x := orient cert[0]!
  if cert.size == 1 then
    guard (x.lit.lhs == t.lhs && x.lit.rhs == t.rhs && (!t.strict || x.lit.strict))
    return if t.strict then x.pf.get else (x.weaken v).pf.get
  let y := orient cert[1]!
  let (f, g) := if t.lhs == x.lit.lhs && t.rhs == y.lit.rhs then (x, y) else (y, x)
  guard (t.lhs == f.lit.lhs && t.rhs == g.lit.rhs && f.lit.rhs == g.lit.lhs)
  let app := fun n (a b : Fact) =>
    mkApp5 (mkConst n) (t.lhs.real v) (f.lit.rhs.real v) (t.rhs.real v) a.pf.get b.pf.get
  if !t.strict then return app ``chainWW (f.weaken v) (g.weaken v)
  if f.lit.strict then return app ``chainSW f (g.weaken v)
  guard g.lit.strict
  return app ``chainWS (f.weaken v) g
where
  orient (p : Fact × Int) : Fact := if p.2 < 0 then p.1.eqGe v else p.1

private def proveCert (v : Array Expr) (cert : Cert) (target : Option (Lit × Nat)) : Pf :=
  ⟨cert.foldl (fun d p => d ||| p.1.pf.deps) 0,
   Farkas.height cert,
   Thunk.mk fun _ =>
    match shortcut v cert target with
    | some p => p
    | none => Farkas.fromFacts v cert target⟩

/-- Try proving an inequality. -/
def prove? (b : Bounds) (v : Array Expr) (l : Lit) : Option Pf :=
  match cut? b l.opp.form (!l.strict) with
  | none => none
  | some (d, cert) => some (proveCert v cert (some (l, d)))

def sign (n : Int) (s : Bool) : Nat :=
  if n < 0 then 0 else if n == 0 && !s then 1 else 2

private def better (n : Int) (d : Nat) (s : Bool) (old : Bound) : Bool :=
  if old.updates >= 5 then sign old.num old.strict < sign n s
  else
    let x := n * old.den
    let y := old.num * d
    x > y || (x == y && s && !old.strict)

/-- Try the same single-row inference with just signs of the
other terms; the certificate tends to be much shorter. -/
private def record (v : Array Expr) (b : Bounds) (p : Fact) (flip : Bool) (f : Simplex.Form)
    (skip x d : Nat) (neg : Bool) (e : Bound) : Bounds :=
  if e.num < 0 then b else
    let t := e.num != 0 || e.strict
    let j := si x neg t
    if b.signs[j]!.isSome then b else
      let l := literal b.u x neg 0 1 t
      let pf := match small p f t with
      | some ps =>
        proveCert v (ps.push (p, if flip then -1 else 1)) (some (l, d))
      | none =>
        if e.num == 0 then e.pf
        else proveCert v #[(fact b.u x neg e, 1), (b.unitPos, e.num)] (some (l, e.den))
      let b := b.setSign j pf
      if !t then b else b.setSign (j - 1) (({lit := l, pf} : Fact).weaken v).pf
where
  small (p : Fact) (f : Simplex.Form) (t : Bool) : Option Cert := do
    let mut ps : Cert := #[]
    let mut i := 0
    let mut ok := !t || p.lit.strict
    for (y, c) in f do
      if i != skip && c != 0 then
        let n := decide (c > 0)
        let stronger := !ok && b.signs[si y n true]!.isSome
        let pf ← b.signs[si y n stronger]!
        ps := ps.push ({lit := literal b.u y n 0 1 stronger, pf}, c.natAbs)
        ok := ok || stronger
      i := i + 1
    guard ok
    return ps

private def target (b : Bounds) (v : Array Expr) (premise : Fact) (flip : Bool)
    (f : Simplex.Form) (i x : Nat) (c : Int) : Bounds :=
  if c == 0 || x == b.u then b else
  match accumulate b f i with
  | none => b
  | some r =>
    let den := c.natAbs * r.den
    let strict := r.strict || premise.lit.strict
    let neg := decide (c < 0)
    let idx := 2 * x + neg.toNat
    let old := b.arr[idx]!
    if !old.all (better r.num den strict) then b else
    let g := Nat.gcd r.num.natAbs den
    let num := if g == 1 then r.num else r.num.tdiv g
    let d := if g == 1 then den else den / g
    if d.log2 > 1024 || num.natAbs.log2 > 1024 then b else

    let cert := endpoints b f i r.den
    let pf := proveCert v
      (cert.push (premise, if flip then -Int.ofNat r.den else Int.ofNat r.den))
      (some (literal b.u x neg num d strict, g))
    let updates := old.elim 1 (fun e => e.updates + 1)

    let e : Bound := ⟨num, d, strict, pf, updates⟩
    let b := record v b premise flip f i x c.natAbs neg e
    let e := if num == 0 then {e with pf := b.signs[si x neg strict]!.get!} else e
    { b with arr := b.arr.set! idx (some e)
             dirty := b.dirty ||| (1 <<< x) }

private def pass (b : Bounds) (v : Array Expr) (p : Fact) (flip : Bool) (f : Simplex.Form) :
    Except Pf Bounds :=
  match cut? b f p.lit.strict with
  | some (d, cert) =>
    .error (proveCert v (cert.push (p, if flip then -Int.ofNat d else Int.ofNat d)) none)
  | none => .ok (go b f 0)
where
  go (b : Bounds) (fs : Simplex.Form) (i : Nat) : Bounds :=
    match fs with
    | [] => b
    | (x, c) :: gs => go (target b v p flip f i x c) gs (i + 1)

def transfer (b : Bounds) (v : Array Expr) (p : Fact) : Except Pf Bounds :=
  let f := p.lit.form
  if f.length > 8 then .ok b else
  match pass b v p false f with
  | .ok b =>
    if p.lit.r == .eq then pass b v p true (Simplex.scale (-1) f)
    else .ok b
  | err => err

end Bounds
end
end OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Sparse echelon normal form

Used heuristically to select pairs of terms to relate, particularly
when they only come together after cancellation.
-/

public meta section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Span

open Simplex

def ofVar (x : Nat) : Row := ⟨1, 0, [(x, 1)]⟩

abbrev NF := Array Row

structure State where
  rows : NF
  watchers : Array Nat -- Conservative bitset of rows containing variable.
  fuel : Nat := 30000
  deriving Inhabited

def init (n : Nat) : State :=
  let a := Array.range n
  { rows := a.map ofVar, watchers := a.map (1 <<< ·) }

def cheap (r : Row) : Bool :=
  r.d.log2 <= 1024 && r.form.length <= 24 && r.form.all (fun p => p.2.natAbs.log2 <= 1024)

/-- Eliminate x from the rows using the vanishing of r. If a row
gets too expensive, drop it (bring the variable back as independent). -/
partial def pivot (x : Nat) (c : Int) (r : Row) (s : State) : State :=
  let bs := s.watchers[x]!
  let (changed, rows, fuel) := go bs 0 s.rows s.fuel
  let watchers := r.form.foldl (fun a p =>
    if p.1 == x then a else a.modify p.1 (· ||| changed)) s.watchers
  {rows, watchers, fuel}
where
  go (scan changed : Nat) (a : NF) (k : Nat) : Nat × NF × Nat :=
    if scan == 0 then (changed, a, k) else
    let i := scan.log2
    let bit := 1 <<< i
    let scan := scan ^^^ bit
    let b := a[i]!
    let v := coeff x b.form
    if v == 0 then go scan changed a (k - 1)
    else
      let b := b.mix r c.natAbs (if c < 0 then v else -v)
      if cheap b then go scan (changed ||| bit) (a.set! i b) (k - 1)
      else go scan changed (a.set! i (ofVar i)) (k - 1)

def equation (s : State) (f : Form) (pref : Nat) (avoid : Nat) : State :=
  if s.fuel == 0 then s else
  let r := Table.reduce s.rows f
  if !cheap r then s else
  let p := s.rows[pref]!
  let cand := p.form.head?.map Prod.fst
  let pick := (r.form.find? (fun (x, _) => some x == cand && x != avoid)).orElse fun _ =>
    r.form.find? (fun (x, _) => x != avoid)
  match pick with
  | none => s
  | some (x, c) => pivot x c r s

def close (s : State) : NF := s.rows

def NF.reduce (a : NF) (f : Form) : Row :=
  Table.reduce a f

/-- Row x − nf(x), up to sign and positive scale. -/
def NF.diff (a : NF) (x : Nat) : Form :=
  let r := a[x]!
  if coeff x r.form != 0 then [] else (x, -Int.ofNat r.d) :: r.form

end OAI.NumberTheory.Transcendence.Arith.Scl.Span
end

/-!
# Search

A small search engine combining sparse linear real arithmetic with
guards and dynamic cut generation. All "known" facts carry proofs,
possibly depending on current case-split hypotheses.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

public section
/-- Under a hypothetical guard. -/
theorem skipGuard (P A B : Prop) (f : P → A → B) (x : A) (p : P) : B := f p x

section
variable (P : Prop) (a b : ℝ)

theorem revLt (f : P → a < b) (x : b ≤ a) (p : P) : False := (f p).not_ge x
theorem revLe (f : P → a ≤ b) (x : b < a) (p : P) : False := x.not_ge (f p)
theorem revEq (f : P → a = b) (x : b < a) (p : P) : False := x.ne' (f p)
theorem revEq' (f : P → a = b) (x : a < b) (p : P) : False := x.ne (f p)
end

theorem splitGuard (a b : ℝ) (h : a ≤ b → False) (g : b < a → False) : False :=
  (le_or_gt a b).elim h g

end

public theorem eqFlip (x y : ℝ) (e : x = y) : y = x := e.symm
public theorem eqComp (x y z : ℝ) (e : x = y) (f : y = z) : x = z := e.trans f
public theorem eqId (x : ℝ) : x = x := rfl
public theorem liftLe (b : Bool) (x y : ℝ) (h : x ≤ y) (p : 0 < x) : Rules.L b x ≤ Rules.L b y :=
  Rules.compareLe b false false 0 0 x y p h
public theorem liftLt (b : Bool) (x y : ℝ) (h : x < y) (p : 0 < x) : Rules.L b x < Rules.L b y :=
  Rules.compareLt b false false 0 0 x y p h

public meta section
open Lean

namespace Search

structure Cfg where
  /-- Number of stages of increasing eagerness -/
  maxPhase : Nat := 3
  /-- Bound on case splits attempted -/
  splits : Nat := 12
  fuel : Nat := 12000
  deriving Inhabited

/-- Congruence closure for direct aliases, respecting log edges.
Roots prefer variables that have a logarithm. -/
structure Aliases where
  root : Array Nat
  toRoot : Array Pf
  members : Array (List Nat)

def Aliases.init (v : Array Expr) : Aliases :=
  let xs := Array.range v.size
  ⟨xs, v.map fun x => .pure (mkApp (mkConst ``eqId) x),
   xs.map fun x => [x]⟩

def flip (v : Array Expr) (x y : Nat) (p : Pf) : Pf :=
  p.map fun h => mkApp3 (mkConst ``eqFlip) v[x]! v[y]! h

def comp (v : Array Expr) (x y z : Nat) (p q : Pf) : Pf :=
  if x == y then q else if y == z then p else
    p.map₂ q fun h k => mkApp5 (mkConst ``eqComp) v[x]! v[y]! v[z]! h k

def Aliases.attach (v : Array Expr) (a : Aliases) (x y : Nat) (p : Pf) : Aliases :=
  let xs := a.members[x]!
  let members := (a.members.set! x []).modify y (xs ++ ·)
  let root := xs.foldl (fun r i => r.set! i y) a.root
  let toRoot := xs.foldl (fun r i => r.modify i (fun e => comp v i x y e p)) a.toRoot
  {root, toRoot, members}

/-- Merge classes. If both roots have a log edge, return one more equality. -/
def Aliases.merge (v : Array Expr) (g : Edges) (a : Aliases)
    (x y : Nat) (pf : Pf) : Aliases × Option Fact :=
  let i := a.root[x]!
  let j := a.root[y]!
  if i == j then (a, none) else
    let p := comp v i x j (flip v x i a.toRoot[x]!) (comp v x y j pf a.toRoot[y]!)
    let ix := g.log[i]!
    let jy := g.log[j]!
    let a :=
      if (if ix.isSome != jy.isSome then jy.isSome else
            decide (a.members[i]!.length ≤ a.members[j]!.length)) then
        a.attach v i j p
      else a.attach v j i (flip v i j p)
    let next := do
      let lx ← ix
      let ly ← jy
      let pf := p.map fun h => mkApp4 (mkConst ``Rules.compareEq) (toExpr g.binary) v[i]! v[j]! h
      return { lit := .eq (.var lx) (.var ly), pf }
    (a, next)

partial def gather (arr : Array Nat) (acc bs : Nat) : Nat :=
  if bs == 0 then acc else
  let i := bs.log2
  gather arr (acc ||| arr[i]!) (bs ^^^ (1 <<< i))

structure State where
  g : Edges
  lp : LP
  aliases : Aliases
  span : Span.State
  known : Std.HashMap Lit Pf := ∅
  bounds : Bounds
  delta : Nat := 0
  last : Nat := 0 -- LP constraints
  todo : Nat := 0            -- assumption indices (shifted) to transfer

  weak : List Rule := []
  rules : Array Rule := #[]
  watch : Array Nat            -- map variable to rule indices for fast forward
  live : Nat := 0
  wake : Nat := 0

namespace State

@[inline] def v (s : State) : Array Expr := s.lp.v

def cache (s : State) (f : Fact) : State :=
  match f.lit.sign? with
  | some i => {s with bounds := s.bounds.setSign i f.pf}
  | none => {s with known := s.known.insert f.lit f.pf}

def knownLit (s : State) (l : Lit) : Bool :=
  match l.sign? with
  | some i => s.bounds.signs[i]!.isSome
  | none => s.known.contains l

def remember (s : State) (f : Fact) : State :=
  let s := s.cache f
  if f.lit.r == .le then s else
  let s := s.cache (f.weaken s.v)
  if f.lit.r != .eq then s else s.cache (f.eqGe s.v)

def addRule (s : State) (r : Rule) : State :=
  if r.rank == 200 then {s with weak := {r with rank := 0}::s.weak} else
  let bit := 1 <<< s.rules.size
  let fast := decide (r.rank < 100)

  let n := s.lp.t.n
  let watch := if !fast then s.watch else
    let signsOnly := r.rank == 10
    let ls := if signsOnly && r.result.r != .eq then r.guards else r.result :: r.guards
    ls.foldl (fun w l =>
      match l.sign? with
      | some i => w.modify (n + i / 4) (· ||| bit)
      | none => l.form.foldl (fun a p => a.modify p.1 (· ||| bit)) w) s.watch
  {s with rules := s.rules.push r, live := s.live ||| bit, watch,
          wake := if fast then s.wake ||| bit else s.wake}

def liftPf (b : Bool) (x y : Expr) (strict : Bool) (pf : Pf) : Pf :=
  pf.map (mkApp4 (mkConst (if strict then ``liftLt else ``liftLe)) (toExpr b) x y)

/-- Add a direct lift rule for an asserted binary comparison. -/
def lift (s : State) (f : Fact) : State := Id.run do
  if f.lit.r == .eq then return s
  let .var x := f.lit.lhs | return s
  let .var y := f.lit.rhs | return s
  let some i := s.g.log[x]! | return s
  let some j := s.g.log[y]! | return s
  let mut s := s
  if f.rank <= 2 then
    let w := mkApp3 (mkConst ``Rules.weak_le) (toExpr s.g.binary) s.v[x]! s.v[y]!
    let weak : Rule := {
      guards := [.le .zero (.var x), .le .zero (.var j)]
      result := .le (.var i) (.var j)
      pf := (f.weaken s.v).pf.map (mkApp w)
      rank := f.rank
    }
    s := {s with weak := weak :: s.weak}
  return s.addRule {
    guards := [.lt .zero (.var x)]
    result := ⟨f.lit.r, .var i, .var j⟩
    pf := liftPf s.g.binary s.v[x]! s.v[y]! f.lit.strict f.pf
    rank := f.rank
  }

def barePush (s : State) (f : Fact) : State :=
  let s := s.remember f
  let nf :=
    if f.lit.r != .eq then s.span else
      let form := f.lit.form
      let pref := ((f.lit.lhs.fma [] 1).head?.or form.head?)
      match pref with
      | none => s.span
      | some (x, _) => Span.equation s.span form x s.g.one
  let s := s.lift f
  {s with lp := s.lp.push f, span := nf, todo := s.todo ||| (1 <<< s.lp.t.size)}

partial def push (s : State) (f : Fact) : State :=
  match f.lit with
  | ⟨.eq, .var x, .var y⟩ =>
    if s.aliases.root[x]! == s.aliases.root[y]! then
      -- Redundant, do not burden LP
      s.remember f
    else
      let (a, next) := s.aliases.merge s.v s.g x y f.pf
      let s := barePush {s with aliases := a} f
      match next with
      | none => s
      | some e => push s e
  | _ => barePush s f

/-- Warm start: fix a large scale for the unit term.
In the homogeneous encoding the strict-slack nominal value (1)
is arbitrary. We can actually set *different* positive nominal
values for nonbasic slacks here. If the unit slack later enters
the basis, its previous nominal value is forgotten (a basic slack's
nominal value does not participate in the row identities).
This heuristic tends to avoid expensive pivots affecting the unit.
-/
def lp₀ (v : Array Expr) (pos : Fact) (u : Nat) : LP :=
  let lp := (LP.init v).push pos
  let t := lp.t
  let t := t.pivot v.size t.rows[u]! u 1
  let t := {t with rows := t.rows.modify u fun r => {r with value := 1 <<< 192}}
  {lp with t}

def init (v : Array Expr) (g : Edges) (input : Array Rule) : State :=
  let pos : Fact := ⟨.lt .zero (.var g.one), .pure (mkConst ``Rules.one_rule), 0⟩
  let s := input.foldl (fun (s : State) r =>
    if r.guards.isEmpty then s.push ⟨r.result, r.pf, r.rank⟩
    else s.addRule r)
    {lp := lp₀ v pos g.one, g, aliases := .init v, span := Span.init v.size,
     bounds := .init v.size g.one pos, watch := Array.replicate (2 * v.size) 0}
  {s with wake := 0}

def retire (s : State) (i : Nat) : State := { s with live := s.live ^^^ (1 <<< i) }

/-- Try proving an inequality. With budget, simplex is allowed too
(requires feasible). Cache the answer. -/
def prove? (s : State) (l : Lit) (budget : Option Nat) : Option Pf × State :=

  let (p, simple) := match l.sign? with
    | some i => (s.bounds.signs[i]!, true)
    | none => (s.known[l]?, false)
  if p.isSome || (simple && budget.isNone) then (p, s)
  else
    let p := match s.bounds.prove? s.v l with
      | some p => some p
      | none => match budget with | some n => s.lp.prove l n | _ => none
    match p with
    | none => (none, s)
    | some p => (some p, s.remember ⟨l, p, 0⟩)

def denial? (s : State) (l : Lit) (budget : Option Nat) : Option Pf × Bool × State :=
  let (p, s) := s.prove? l.opp budget
  if p.isSome || l.r != .eq then (p, false, s)
  else
    let (p, s) := s.prove? (.lt l.lhs l.rhs) budget
    (p, true, s)

def backward (v : Array Expr) (r : Rule) (fn : Pf) (flip : Bool) (p : Pf) (g : Lit) : Fact :=
  let pf := fn.map₂ p fun f h =>
    let a := r.result
    let lem := match a.r with
      | .lt => ``revLt
      | .le => ``revLe
      | .eq => if flip then ``revEq' else ``revEq
    let k := mkApp5 (mkConst lem) (g.real v) (a.lhs.real v) (a.rhs.real v) f h
    mkApp3 (mkConst (if g.strict then ``RealTerm.notLt else ``RealTerm.notLe))
      (g.lhs.real v) (g.rhs.real v) k
  ⟨g.opp, pf, r.rank⟩

def supply (v : Array Expr) (result : Lit) (missing : Option Lit) (fn : Pf)
    (l : Lit) (ls : List Lit) (p : Pf) : Pf :=
  match missing with
  | none => fn.app p
  | some g =>
    fn.map₂ p fun f x =>
      let body := ls.foldr (fun q b => .forallE `h (q.real v) b .default) (result.real v)
      mkApp5 (mkConst ``skipGuard) (g.real v) (l.real v) body f x

/-- Try forward or backward propagation. Returns `none` if the rule
may be retired (fired, result known or guard dead), otherwise an
unproved guard. With budget, called only on violated rules. -/
def infer (s : State) (r : Rule) (budget : Option Nat) : Option Lit × State :=
  go s none r.pf r.guards
where
  go (s : State) (missing : Option Lit) (fn : Pf) : List Lit → Option Lit × State
    | [] =>
      if s.knownLit r.result then (none, s) else
      match missing with
      | none => (none, s.push ⟨r.result, fn, r.rank⟩)
      | some g =>
        match s.denial? r.result budget with
        | (none, _, s) => (some g, s)
        | (some p, revDir, s) =>
          let f := backward s.v r fn revDir p g
          (none, s.push f)
    | l :: ls =>
      match s.prove? l budget with
      | (some p, s) => go s missing (supply s.v r.result missing fn l ls p) ls
      | (none, s) =>
        let (q, s) := if budget.isSome then (none, s) else s.prove? l.opp none
        if q.isSome then (none, s)
        else if missing.isSome then (missing, s)
        else go s (some l) fn ls

def fire (s : State) (i : Nat) : State :=
  let (out, s) := s.infer s.rules[i]! none
  if out.isNone then s.retire i else s

def tryWeak (s : State) : State := Id.run do
  let mut s' := {s with weak := []}
  for r in s.weak do
    match s'.infer r none with
    | (none, t) => s' := t
    | (some _, t) => s' := {t with weak := r :: t.weak}
  return s'

partial def transfer (v : Array Expr) (as : Array Fact) (b : Bounds) (bs : Nat) :
    Except Pf Bounds :=
  if bs == 0 then .ok b
  else
    let i := (bs ^^^ (bs - 1)).log2
    match b.transfer v as[i - v.size]! with
    | .ok b => transfer v as b (bs &&& (bs - 1))
    | .error p => .error p

partial def runFires (s : State) (bs : Nat) : Except Pf State :=
  if bs == 0 then .ok s
  else
    let i := (bs ^^^ (bs - 1)).log2
    runFires (s.fire i) (bs &&& (bs - 1))

def stable (s : State) : Bool :=
  s.todo == 0 && s.wake == 0 && s.bounds.dirty == 0 && s.bounds.newSigns == 0

def step (s : State) : Except Pf State := do
  let b ← transfer s.v s.lp.assumptions s.bounds s.todo
  let todo := gather s.lp.t.incident 0 b.dirty
  let wakes := gather s.watch s.wake (b.dirty ||| (b.newSigns <<< s.lp.t.n)) &&& s.live
  let delta := s.delta ||| b.dirty
  runFires {s with bounds := {b with dirty := 0, newSigns := 0}, todo, delta, wake := 0} wakes

end State
inductive Stop where
  | conflict (proof : Pf)
  | stuck (reason : String) (state : State)

/-- Search-local effort counter, charged across branches. -/
abbrev CounterM := StateRefT Nat MetaM

abbrev M := ExceptT Stop CounterM

def spend (ctx : Cfg) (s : State) (n : Nat) : M Unit := do
  liftM (m:=MetaM) (Core.checkSystem "scl search")
  let total ← modifyGet fun (k : Nat) => (k + n, k + n)
  if total > ctx.fuel then throwThe Stop (.stuck "search fuel" s)
  if s.lp.t.size > 8192 || s.rules.size > 8192 then throwThe Stop (.stuck "state too large" s)

def weight (t : Simplex.Table) : Nat :=
  t.rows.foldl (fun k r => entries (k + r.d.log2 / 256) r.form) 0
where
  entries k : Simplex.Form → Nat
    | [] => k
    | p :: ps =>
      let b := p.2.natAbs.log2
      if b > 32768 then 999999 else entries (k + 1 + b / 256) ps

def update (ctx : Cfg) (s : State) (t : Simplex.Table) (start : Nat) : M State := do
  let s := {s with lp := {s.lp with t}}
  if t.pivots > start then
    let w := weight t
    if w > 50000 then throwThe Stop (.stuck "LP too dense" s)
    spend ctx s ((t.pivots - start) * (w / 2048 + 1))
  return s

partial def repair (ctx : Cfg) (s : State) : M State :=
  let start := s.lp.t.pivots
  match s.lp.t.repairCore 16 with
  | .ok t => update ctx s t start
  | .conflict c _ => throwThe Stop (.conflict (Farkas.certify s.v s.lp.assumptions c none))
  | .exhausted t => do repair ctx (← update ctx s t start)

def RuleViolated (lp : LP) (r : Rule) : Bool :=
  !lp.test r.result && r.guards.all lp.test

/-- Candidate rule with priority (high first). -/
structure Cut where
  rule : Rule
  priority : Nat
  /-- If not already in the rule set -/
  new : Bool := true
  deriving Inhabited

structure Plugin where
  eager : Nat → Nat → State → State
  cuts : State → Nat → Array Cut → MetaM (Array Cut)

def priority (r : Rule) : Nat :=
  if r.rank >= 10 then 40
  else if r.guards.length == 1 then 130
  else 100

partial def core (s : State) (scan : Nat) (acc : Array Cut) : Array Cut :=
  if scan == 0 then acc
  else
    let i := (scan ^^^ (scan - 1)).log2
    let r := s.rules[i]!
    core s (scan &&& (scan - 1))
      (if RuleViolated s.lp r then acc.push ⟨r, priority r, false⟩ else acc)

def candidates (cfg : Cfg) (plugin : Plugin) (s : State) : MetaM (Array Cut) := do
  let mut acc := core s s.live #[]
  for phase in [:cfg.maxPhase] do
    acc ← plugin.cuts s phase acc
    if acc.any (fun c => c.priority ≥ 60) then break
  return acc.mergeSort fun x y => x.priority ≥ y.priority

structure Split where
  cut : Cut
  lit : Lit

/-- Try a few high-priority rules on which the putative model
fails. We prefer deterministic progress if possible: using
some simplex pivots we might prove the guards and propagate.

Returns a split suggestion when we didn't make progress. -/
def attempt (ctx : Cfg) (s : State) (cuts : Array Cut) : M (Option Split × State) := do
  let mut progressed := false
  let mut split := none
  let mut tried : Std.HashSet (List Lit) := ∅
  let mut n := 0
  let mut s := s
  for cut in cuts do
    if n >= 5 then break
    let r := cut.rule
    unless RuleViolated s.lp r do continue
    let key := r.result :: r.guards
    if tried.contains key then continue
    tried := tried.insert key
    n := n + 1
    spend ctx s r.guards.length
    let (guard, next) := s.infer r (some 16)
    s := next
    if let some l := guard then
      if split.isNone then split := some ⟨cut, l⟩
    else
      s ← repair ctx s
      progressed := true
      let last := s.lp.assumptions.back!
      trace[scl.cuts] "cut {cut.priority}: {last.lit.real s.v}"
  if progressed then return (none, s)
  if split.isNone then throwThe Stop (.stuck "no candidate" s)
  return (split, s)

def eager (plugin : Plugin) (s : State) : State :=
  let end_ := s.lp.t.size
  if s.delta == 0 && s.last == end_ then s else
  let start := max s.lp.t.n s.last
  let new := (1 <<< end_) - (1 <<< start)
  plugin.eager s.delta new {s with delta := 0, last := end_}

/-- Saturation and cuts between branches. -/
partial def level (ctx : Cfg) (plugin : Plugin) (s : State) : M (Split × State) := do
  spend ctx s (2 + s.lp.t.n / 32)
  if !s.stable then
    match s.step with
    | .ok s => level ctx plugin s
    | .error p => throwThe Stop (.conflict p)
  else
    let s ← repair ctx s
    let s := eager plugin s
    let s := if s.stable then s.tryWeak else s
    if !s.stable then level ctx plugin s else
    spend ctx s (1 + s.lp.t.n / 2)
    let cuts ← candidates ctx plugin s
    trace[scl.cuts] "{s.lp.t.pivots} pivots, {cuts.size} candidate(s)"
    match ← attempt ctx s cuts with
    | (some sp, s) => return (sp, s)
    | (none, s) => level ctx plugin s

def combine (v : Array Expr) (l : Lit) (hyp : Expr) (mask : Nat) (p q : Pf) : Pf :=
  if q.deps &&& mask == 0 then q else
  let (l, p, q) := if l.strict then (l.opp, q, p) else (l, p, q)
  let pf := p.map₂ q fun x y =>
    mkApp4 (mkConst ``splitGuard) (l.lhs.real v) (l.rhs.real v)
      (.lam `h (l.real v) (x.abstract #[hyp]) .default)
      (.lam `h (l.opp.real v) (y.abstract #[hyp]) .default)
  {pf with deps := pf.deps ^^^ mask}

/-- Search tree, tracking proof dependencies so we can backjump. -/
partial def solve (ctx : Cfg) (plugin : Plugin)
    (s : State) (depth := 0) (used := 0) : M (Pf × Nat) := do
  match ← liftM (m := CounterM) <| (level ctx plugin s).run with
  | .error (.conflict p) =>
    trace[scl.steps] "conflict, deps mask {p.deps}"
    return (p, used)
  | .error e => throwThe Stop e
  | .ok (cand, s) =>
    if used >= ctx.splits then throwThe Stop (.stuck "split budget" s)
    if depth >= 96 then throwThe Stop (.stuck "splits too deep" s)
    let s := if cand.cut.new then s.addRule cand.cut.rule else s
    let l := cand.lit
    trace[scl.steps] "split[{depth}] ({cand.cut.priority}) {l.real s.v}"
    let hyp := Expr.fvar (← mkFreshFVarId)
    let mask := 1 <<< depth
    let pf : Pf := ⟨mask, 0, hyp⟩
    let v := s.v
    let (p, n) ← solve ctx plugin (s.push ⟨l, pf, 0⟩) (depth + 1) (used + 1)
    if p.deps &&& mask == 0 then return (p, n)
    let (q, n) ← solve ctx plugin (s.push ⟨l.opp, pf, 0⟩) (depth + 1) n
    return (combine v l hyp mask p q, n)

end Search
end
end OAI.NumberTheory.Transcendence.Arith.Scl
