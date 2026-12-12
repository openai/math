module

public import OAI.NumberTheory.Transcendence.Arith.Scl.Pack
public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.AsympSLPRows

/-!
# Replay a successful conflict search with proof construction

The engine keeps a log of clauses:

* input clauses, for which we already have justifications from compilation;
* clauses obtained by linear programming; these come with Farkas
  certificates, which we can prove with our lemmas about the proxy argument;
* learned clauses obtained by resolution.

This file constructs a proof using the relevant parts of that log.
-/

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra.SLP

public section
open Lean.Grind.CommRing

theorem crush (ctx : Context ℝ) (e : Expr) (h : e.toPoly_k = .num 0) :
    e.denote ctx = 0 := by
  rw [Expr.toPoly_k_eq_toPoly] at h
  rw [← e.denote_toPoly, h]
  change Int.cast (R := ℝ) 0 = 0
  simp

end

public meta section
namespace Cert

open Lean Meta Rows Engine

/-! ## LP certificates -/

open OAI.NumberTheory.Transcendence.Arith.Scl (Side)

private def asNumeral? : PolyExpr → Option Nat
  | .natCast n => some n
  | .num (.ofNat n) => if n ≥ 2 then some n else none
  | _ => none

private def linear? (u : Nat) : PolyExpr → Option Side
  | .num (.ofNat 0) => some .zero
  | .num (.ofNat 1) => some (.var u)
  | .num (.ofNat n) | .natCast n => some (.nat u n)
  | .var i => some (.var i)
  | .neg x => return .neg (← linear? u x)
  | .add x y => return .add (← linear? u x) (← linear? u y)
  | .sub x y => return .add (← linear? u x) (.neg (← linear? u y))
  | .mul x y => do
    if let some n := asNumeral? x then return .scale n (← linear? u y)
    else return .scaleRight (← linear? u x) (← asNumeral? y)
  | _ => none

private def ringProof (vars : Array Variable) (pol : PolyExpr) : MetaM Expr := do
  let used := Meta.Grind.FoundVars.toArray (pol.collectVars {})
  let pol := pol.renameVars (Meta.Grind.mkVarRename used)
  let z := Lean.Grind.CommRing.Poly.num 0
  unless pol.toPoly == z do
    throwError "scale_lp: bad LP certificate polynomial"
  if used.size < 256 then
    if let some x := linear? used.size pol then
      let v := (used.map fun i => vars[i]!.expr).push SLP.one
      return asVal (OAI.NumberTheory.Transcendence.Arith.Scl.Farkas.emitZero v x)
  let rctx := if h : 0 < used.size then
    RArray.ofFn (fun i => vars[used[i]]!.expr) h
  else .leaf SLP.one
  let ctx ← RArray.toExpr (mkConst ``Real) id rctx
  let p := mkApp3 (mkConst ``crush) ctx (toExpr pol) (← mkEqRefl (toExpr z))
  return asVal p

private structure Fact where
  strict : Bool
  val : Expr
  pol : PolyExpr
  proof : Expr
  deriving Inhabited

private def coefficient (r : Compiled) (literalProof : Expr) (k : Int)
    (useStrict : Bool) : MetaM Fact := do
  let proof := r.prove literalProof
  let mut f : Fact := ⟨false, r.val, r.pol, proof⟩
  if k == 0 || (k < 0 && r.row.rel != .eq) then
    throwError "scale_lp: bad LP certificate coefficient"
  match r.row.rel with
  | .le => pure ()
  | .lt =>
    if useStrict then f := {f with strict := true}
    else f := {f with proof := mkApp2 (mkConst ``gtGe) r.val proof}
  | .eq =>
    if k < 0 then
      f := ⟨false, mkApp (mkConst ``SLP.neg) r.val, .neg r.pol,
        mkApp2 (mkConst ``ezNeg) r.val proof⟩
    else
      f := {f with proof := mkApp2 (mkConst ``ezGe) r.val proof}
  if k.natAbs == 1 then return f
  let n := mkRawNatLit (k.natAbs-1)
  let a := mkApp (mkConst ``PriceProof.coefficient) n
  let ha := mkApp (mkConst ``PriceProof.coefficientPos) n
  return ⟨f.strict, mkApp2 (mkConst ``scale) a f.val, .mul (.natCast k.natAbs) f.pol,
    mkApp4 (mkConst (if f.strict then ``gtScale else ``geScale)) a f.val ha f.proof⟩

private def Fact.addRight (f g : Fact) : Fact :=
  ⟨f.strict, mkApp2 (mkConst ``SLP.add) f.val g.val, .add f.pol g.pol,
    mkApp4 (mkConst (if f.strict then ``gtAdd else ``geAdd)) f.val g.val f.proof g.proof⟩

private partial def sum (fs : Array Fact) (lo hi : Nat) : Fact :=
  if hi ≤ lo+1 then fs[lo]!
  else
    let mid := (lo+hi)/2
    let f := sum fs lo mid
    let g := sum fs mid hi
    if g.strict then g.addRight f else f.addRight g

private def lp (store : Store) (cert : List (Nat × Int)) (env : Lit → Expr) : MetaM Expr := do
  let mut needStrict := true
  let mut fs := #[]
  for (i,k) in cert do
    let r := store.rows[i]!
    let f ← coefficient r (env r.row.gate) k needStrict
    if f.strict then needStrict := false
    fs := fs.push f
  if needStrict then throwError "scale_lp: bad LP certificate strictness"
  let f := sum fs 0 fs.size
  return mkApp3 (mkConst ``SLP.close) f.val f.proof (← ringProof store.vars f.pol)

/-! ## Resolution certificates

Build closed (in context) functions witnessing clauses. To resolve a parent
clause, we use its function with the argument for the pivot literal moved
to the end, applying it to proofs of the other literals. This gives a
proof of the literal we need, possibly after removing double negation.

Use local bindings to avoid exponential blowup even as a tree (from
repeated clause uses).
-/

private def prop (s : SLP.State) (l : Lit) : Expr :=
  let p := s.atoms[l/2]!.prop
  if Engine.pos l then p else mkNot p

private def bind (s : SLP.State) (ls : List Lit) (e : Expr) : Expr :=
  ls.foldr (fun l b => .lam `hyp (prop s l) b .default) e

private structure Fn where
  ls : List Lit
  term : Expr
  deriving Inhabited

private structure Uses where
  count : Nat
  pivot : Option Lit
  deriving Inhabited

private def mark (clauses : Array Clause) (idx : Idx) : Array Uses := Id.run do
  let mut used := (Array.replicate (idx+1) ⟨0, none⟩).set! idx (⟨1, none⟩ : Uses)
  for j in [0:idx+1] do
    let i := idx - j
    if used[i]!.count == 0 then continue
    if let .learn conflict derive := clauses[i]!.log then
      used := used.modify conflict fun u => ⟨u.count + 1, u.pivot⟩
      for (l,k) in derive do
        used := used.modify k fun u => ⟨u.count + 1, some (Engine.neg l)⟩
  return used

private structure Binding where
  type : Expr
  val : Expr

private def wrap (bindings : List Binding) (e : Expr) : Expr :=
  bindings.foldl (fun r b => .letE `haveProof b.type b.val r true) e

/-- Context of literal proofs at given binding depths; no duplicate literal. -/
private abbrev Known := Std.HashMap Lit Nat

private def arg (m : Known) (l : Lit) : Expr :=
  .bvar (m.size - 1 - m[l]!)

private def Fn.use (f : Fn) (known : Known) : Expr :=
  f.ls.foldl (fun e l => mkApp e (arg known l)) f.term

private def addProof (m : Known) (l : Lit) : Known :=
  m.insert l m.size

private def Fn.resolve (f : Fn) (s : SLP.State) (known : Known) (l : Lit) : Expr :=
  let pivot := Engine.neg l
  let e :=
    if f.ls.getLast? == some pivot then
      Fn.use {f with ls := f.ls.dropLast} known
    else
      bind s [pivot] (f.use (addProof known pivot))
  if Engine.pos l then mkApp2 (mkConst ``Classical.byContradiction) (prop s l) e else e

private abbrev Done := Std.HashMap Idx Fn

private def body (s : SLP.State) (store : Store) (done : Done) (ls : List Lit)
    (entry : Engine.Log) : MetaM Expr := do
  let mut known := ls.foldl addProof {}
  match entry with
  | .input k => return s.clauses[k]!.conclude (arg known)
  | .lp cert => lp store cert (arg known)
  | .learn conflict derive =>
    let mut bindings := []
    for (l,j) in derive do
      bindings := ⟨prop s l, done[j]!.resolve s known l⟩ :: bindings
      known := addProof known l
    return wrap bindings (done[conflict]!.use known)

private def typeFor (s : SLP.State) (ls : List Lit) : Expr :=
  ls.foldr (fun l b => .forallE `hyp (prop s l) b .default) (mkConst ``False)

private def order (ls : List Lit) (pivot : Option Lit) : List Lit :=
  if let some t := pivot then ls.erase t ++ [t]
  else ls

def conflict (s : SLP.State) (store : Store)
    (clauses : Array Clause) (idx : Idx) : MetaM Expr := do
  let used := mark clauses idx
  let mut done : Done := {}
  -- Free-variable placeholders to build global bindings.
  let mut refs := #[]
  let mut bindings := []
  for u in used, i in [:used.size] do
    if u.count == 0 then continue
    Core.checkSystem "scale witness"
    let c := clauses[i]!
    let ls := order c.lits u.pivot
    let e := bind s ls (← body s store done ls c.log)
    if u.count == 1 then
      done := done.insert i ⟨ls, e⟩
    else
      bindings := ⟨typeFor s ls, e.abstract refs⟩ :: bindings
      let x := mkFVar (← mkFreshFVarId)
      done := done.insert i ⟨ls, x⟩
      refs := refs.push x
  return wrap bindings (done[idx]!.term.abstract refs)

end Cert
end
end OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra.SLP
