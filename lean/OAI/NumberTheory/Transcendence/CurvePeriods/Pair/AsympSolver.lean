module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.AsympRules
public meta import OAI.NumberTheory.Transcendence.Arith.Scl.Simplex
public meta import Lean.Meta.Canonicalizer
public meta import Lean.Data.RArray
public meta import Lean.Meta.Sym.Arith.ToExpr
public meta import Lean.Meta.Sym.Arith.VarRename

/-!
# Solver for the linear inequalities between logs

Part of the implementation of the price comparison tactic.

The facts we have are of several kinds. A weak fact is an inequality
`x ≤ 0` at a particular cut C. It descends to coarser cuts. A strict
fact `x < 0` at C also gives a weak inequality at *any* cut.

Given a target cut C, we try for a contradiction at C. We look for
a positive combination of usable rows summing literally to zero,
using at least one strict inequality at C. Search by linear programming.

Here rows are polynomials (e.g. bilinear in fixed exponents and log
magnitudes). Individual monomials become LP variables. We permit the
user to supply some positive real scalar multipliers; this generates
additional rows to improve usefulness even with symbolic exponents.
-/

public meta section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra.PriceTac

open Lean Meta
open PriceProof

/-- Given an expression representing a family, apply to a step (`bvar 0`). -/
def body (f : Expr) : Expr :=
  ((mkApp f (.bvar 0)).headBeta)

/-- Abstract a step (`bvar 0`). -/
def family (e : Expr) : Expr :=
  .lam `i (mkConst ``Step) e .instImplicit

def realType : Expr := mkConst ``Real

def natLit? (e : Expr) : Option Nat :=
  e.rawNatLit? <|> e.nat?

/-- Recognize a homogeneous binary operation on reals. -/
def realBin? (e : Expr) (op : Name) : Option (Expr × Expr) :=
  if e.isAppOfArity op 6 && e.getArg! 0 == realType && e.getArg! 1 == realType then
    some (e.getArg! 4, e.getArg! 5)
  else none

namespace LP

abbrev RingExp := Lean.Grind.CommRing.Expr

/-- A nonnegative (or positive) scalar, with proof. -/
structure Mult where
  val : Expr
  reif : RingExp
  pos : Bool
  proof : Expr
  deriving Inhabited

/-- Cut comparison with proof. -/
structure Edge where
  src : Expr
  dst : Expr
  proof : Expr

inductive Kind where
  | strict | weak | eq
  deriving Inhabited, BEq

structure Fact where
  kind : Kind
  cut : Expr
  val : Expr
  reif : RingExp
  proof : Expr
  deriving Inhabited

/-- A candidate row for the LP, given by one of the facts and a multiplier. -/
structure Row where
  fact : Fact
  mult? : Option Mult
  coeffs : List (Nat × Int)
  deriving Inhabited

structure State where
  facts : Array Fact := #[]
  rows : Array Row := #[]
  multipliers : Array Mult := #[]
  vars : Array Expr := #[]
  ids : Std.HashMap Expr Nat := {}
  monIds : Std.HashMap Lean.Grind.CommRing.Mon Nat := {}
  seenCuts : Std.HashSet Expr := {}
  edges : Array Edge := #[]
  targets : Array Expr := #[]
  canonState : Canonicalizer.State := {}
  canonCache : Std.HashMap Expr Expr := {}
  deriving Inhabited

abbrev M := StateRefT State MetaM

/-- Canonical keys for expressions (to smooth differences in implicit arguments).
Only closed-in-context expressions with no metavariables. Restore state as usual
when retreating from a branch. -/
def key (e : Expr) : M Expr := do
  if let some e' := (← get).canonCache[e]? then return e'
  let init ← modifyGet fun s => (s.canonState, { s with canonState := {} })
  let (e', st) ← (canon e).run .instances init
  modify fun s => { s with canonState := st, canonCache := s.canonCache.insert e e' }
  return e'

/-! ## Cuts -/

private def baseCut := mkConst ``base

private def addEdge (src dst proof : Expr) : M Unit :=
  modify fun s => { s with edges := s.edges.push ⟨src, dst, proof⟩ }

/-- Return a canonical key for a cut; also add standard edges on first occurrence. -/
private def seeCut (cut : Expr) : M Expr := do
  let c ← key cut
  if (← get).seenCuts.contains c then return c
  modify fun s => { s with seenCuts := s.seenCuts.insert c }
  addEdge baseCut c (mkApp (mkConst ``base_le) c)
  if c.isAppOfArity ``subpower 1 then
    let s := c.appArg!
    addEdge c (← key <| mkApp (mkConst ``power) s)
      (mkApp (mkConst ``subpower_le_power) s)
  return c

def incline (src dst proof : Expr) : M Unit := do
  addEdge (← seeCut src) (← seeCut dst) proof

/-- Proofs that cuts are ≤ the target cut. -/
private def lowerCuts (edges : Array Edge) (target : Expr) : Std.HashMap Expr Expr := Id.run do
  let mut proofs := (∅ : Std.HashMap Expr Expr).insert target (mkApp (mkConst ``cutRefl) target)
  for _ in edges do
    let old := proofs.size
    for ⟨a, b, hab⟩ in edges do
      if !proofs.contains a then
        if let some h := proofs[b]? then
          proofs := proofs.insert a (if b == target then hab else
            mkApp5 (mkConst ``cutTrans) a b target hab h)
    if old == proofs.size then break
  return proofs

/-! ## Reification and row generation -/

private def varId (e : Expr) : M Nat := do
  let e ← key (family e)
  if let some i := (← get).ids[e]? then return i
  modifyGet fun s =>
    let i := s.vars.size
    (i, { s with vars := s.vars.push (body e), ids := s.ids.insert e i })

private partial def reify (e : Expr) : M RingExp := do
  Core.checkSystem "price reify"
  if let some (a, b) := realBin? e ``HAdd.hAdd then return .add (← reify a) (← reify b)
  if let some (a, b) := realBin? e ``HSub.hSub then return .sub (← reify a) (← reify b)
  if let some (a, b) := realBin? e ``HMul.hMul then return .mul (← reify a) (← reify b)
  if e.isAppOfArity ``Neg.neg 3 then return .neg (← reify e.appArg!)
  if let some n := e.nat? then return .num n
  if e.isAppOfArity ``Nat.cast 3 then
    if let some n := natLit? e.appArg! then return .natCast n
  return .var (← varId e)

private def expansion (r : RingExp) : Nat :=
  match r with
  | .add a b | .sub a b => expansion a + expansion b
  | .mul a b => expansion a * expansion b
  | .neg a => expansion a
  | _ => 1

private def monId (mon : Lean.Grind.CommRing.Mon) : M Nat := do
  if let some i := (← get).monIds[mon]? then return i
  modifyGet fun s =>
    let i := s.monIds.size
    (i, { s with monIds := s.monIds.insert mon i })

private def vector (r : RingExp) : M (List (Nat × Int)) := do
  if expansion r > 512 then throwError "Large expansion in price"
  go [] r.toPoly
where
  go (acc : List (Nat × Int)) : Lean.Grind.CommRing.Poly → M (List (Nat × Int))
    | .num i => do
      if i == 0 then return acc
      return (← monId .unit, i) :: acc
    | .add i m p => do
      go ((← monId m, i) :: acc) p

/-- Register multipliers before adding facts. -/
def multiplier (positive : Bool) (val proof : Expr) : M Unit := do
  let m : Mult := ⟨val, ← reify val, positive, proof⟩
  modify fun s => { s with multipliers := s.multipliers.push m }

private def addRow (f : Fact) (m? : Option Mult) : M Unit := do
  let v ← vector (if let some m := m? then .mul m.reif f.reif else f.reif)
  modify fun s => { s with rows := s.rows.push ⟨f, m?, v⟩ }

/-- Add a weak, strict, or equality fact. Equality facts are always modulo
the base cut. `val` has type Fam ℝ (β/η-normal). -/
def addFact (kind : Kind) (cut val proof : Expr) : M Unit := do
  let c ← seeCut cut
  if kind == .strict && !(← get).targets.contains c then
    modify fun s => { s with targets := s.targets.push c }
  let f := { kind, cut := c, val, reif := ← reify (body val), proof : Fact }
  modify fun s => { s with facts := s.facts.push f }
  addRow f none
  for m in (← get).multipliers do addRow f (some m)

/-! ## Certificate construction -/

private structure Problem where
  target : Expr
  lower : Std.HashMap Expr Expr
  rows : Array Row

private def problem (s : State) (target : Expr) : Problem :=
  let lower := lowerCuts s.edges target
  let rows := s.rows.filter fun row =>
    row.fact.kind != .weak || lower.contains row.fact.cut
  -- Prefer unmultiplied rows
  let (plain, mult) := rows.partition (·.mult?.isNone)
  ⟨target, lower, plain ++ mult⟩

private def Problem.strict (p : Problem) (row : Row) : Bool :=
  row.fact.kind == .strict && row.fact.cut == p.target && row.mult?.all (·.pos)

private def coeffMult (n : Nat) : Mult :=
  let k := mkRawNatLit (n-1)
  ⟨mkApp (mkConst ``coefficient) k, .natCast n, true, mkApp (mkConst ``coefficientPos) k⟩

private def Mult.nonneg (m : Mult) : Expr :=
  if m.pos then mkApp2 (mkConst ``nonnegOfPos) m.val m.proof else m.proof

private def Fact.scale (f : Fact) (m : Mult) : Fact :=
  let (name, proof) := if f.kind == .strict then (``scaleStrict, m.proof) else
    (``scaleWeak, m.nonneg)
  { f with
    val := mkApp2 (mkConst ``PriceProof.scale) m.val f.val
    reif := .mul m.reif f.reif
    proof := mkApp5 (mkConst name) f.cut m.val f.val proof f.proof }

private def Fact.plus (f g : Fact) : Fact :=
  let name := if f.kind == .strict then ``plusStrict else ``plusWeak
  { f with
    val := mkApp2 (mkConst ``PriceProof.plus) f.val g.val
    reif := .add f.reif g.reif
    proof := mkApp5 (mkConst name) f.cut f.val g.val f.proof g.proof }

private def downgrade (p : Problem) (f : Fact) (neg : Bool) : Fact :=
  let c := p.target
  if neg then
    ⟨.weak, c, mkApp (mkConst ``minus) f.val, .neg f.reif,
      mkApp3 (mkConst ``weakNegOfBdd) c f.val f.proof⟩
  else
    let proof := match f.kind with
      | .eq => mkApp3 (mkConst ``weakOfBdd) c f.val f.proof
      | .strict => mkApp4 (mkConst ``weakOfStrict) f.cut c f.val f.proof
      | .weak => if f.cut == c then f.proof else
        mkApp5 (mkConst ``weaken) f.cut c f.val p.lower[f.cut]! f.proof
    ⟨.weak, c, f.val, f.reif, proof⟩

private partial def sum (fs : Array Fact) (lo hi : Nat) : Fact :=
  if hi ≤ lo + 1 then fs[lo]!
  else let mid := (lo+hi)/2; (sum fs lo mid).plus (sum fs mid hi)

private def close (vars : Array Expr) (f : Fact) : MetaM Expr := do
  let used := Meta.Grind.FoundVars.toArray (f.reif.collectVars {})
  let reif := f.reif.renameVars (Meta.Grind.mkVarRename used)
  let zero := Lean.Grind.CommRing.Poly.num 0
  unless reif.toPoly == zero do
    throwError "Bad LP solution in price (polynomial)"
  let rctx := if h : 0 < used.size then
    RArray.ofFn (fun i => vars[used[i]]!) h
  else .leaf (coeffMult 1).val
  let ctx ← RArray.toExpr realType id rctx
  return mkApp5 (mkConst ``impossible) f.cut (family ctx) (toExpr reif)
    (← mkEqRefl (toExpr zero)) f.proof

private def certificate (vars : Array Expr) (p : Problem) (coeffs : Array Int) : MetaM Expr := do
  let mut terms := #[]
  let mut strict? := none
  for row in p.rows, k in coeffs do
    if k == 0 then continue
    if k < 0 && row.fact.kind != .eq then
      throwError "Bad LP solution in price (sign)"
    let strict := strict?.isNone && p.strict row
    let mut f := if strict then row.fact else downgrade p row.fact (k < 0)
    if let some m := row.mult? then f := f.scale m
    if k.natAbs != 1 then f := f.scale (coeffMult k.natAbs)
    if strict then strict? := some terms.size
    terms := terms.push f
  let some i := strict? | throwError "Bad LP solution in price (strictness)"
  close vars (sum (terms.swapIfInBounds 0 i) 0 terms.size)

/-! ## Calling the LP oracle -/

open OAI.NumberTheory.Transcendence.Arith.Scl

/-- Try to find and prove a contradiction; returns a proof of False on success. -/
def refute? (s : State) : MetaM (Option Expr) := do
  let n := s.monIds.size
  for target in s.targets do
    Core.checkSystem "price solver"
    let p := problem s target
    -- Positive combination (signs arbitrary for equalities) summing to zero.
    -- Use Scl's simplex oracle; global sign convention immaterial here.
    let t := p.rows.foldl (init := Simplex.init n) fun t row =>
      let rel : Rel := if p.strict row then .lt
        else if row.fact.kind == .eq then .eq else .le
      t.push rel row.coeffs
    let some res := t.repair 1000 | throwError "price: pivot limit exceeded"
    if let .error cert := res then
      let coeffs := cert.foldl (init := Array.replicate p.rows.size 0)
        fun a (k, v) => a.set! (k - n) v
      return some (← certificate s.vars p coeffs)
  return none

end LP

end OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra.PriceTac
