module

public meta import Lean.Meta.WHNF
public import OAI.Tactic.SIMD.Reify.OptimizeStep

/-!
# Peephole optimizer for scalar SIMD terms

A memoized bottom-up simplifier, producing proofs of semantic equality.
In particular:

* Normalizes `Tm` scalar parameters (widths/offsets as raw Nat literals,
  literal values similarly and in range).
* Propagates constants and simplifies identities.
* Pushes extracts through concat and mux; fuses extracts; uses in-range
  extracts only (e.g. zero extension by appending zero on high side).
* Simplifies width-0 and some width-1 operations.
* Turns shifts by literal amounts into static wiring. Likewise for
  multiplication/division/modulo by powers of two.

These are heuristics (e.g. projecting fields early may avoid dead code
but duplicate work on a DAG). The rewriter does not aim for completeness
or a guaranteed normal form. See `SIMD.Reify.OptimizeStep` for rule dispatch.
Labels are treated as atoms up to `Expr` BEq; simplification may change
lookup indices (within the same width, preserving semantics), or eliminate
variables/lookups. Assumes modest word widths, offsets and depth. As in
the reifier, use a stable context, explicit term constructors, closed
widths, and DAG-shared expressions. At constructors the `Var`, `Lut`
parameters of output terms match the provided expressions syntactically
(up to BEq), and likewise the Nat parameters are raw literals. Consumers
should beware defeq comparisons deep in a DAG between terms not
syntactically identical (potentially exponential even for small changes;
e.g. eta expanding a constructor parameter).
-/

public section

namespace OAI.Tactic.SIMD.Reify

namespace Optimize

theorem postData (w) (a b : BitVec w) (h : a = b)
    (c) (hc : b = c) : a = c := h.trans hc

theorem postNat (w) (a b : BitVec w) (h : a = b)
    (n) (hn : b.toNat = n) : a.toNat = n := by rw [h, hn]

theorem postProp (a b : BitVec 1) (h : a = b)
    (p) (hp : b = 1 ↔ p) : a = 1 ↔ p := by rw [h]; exact hp

end Optimize

meta section

open Lean Meta

/-- Simplified term with proof equating the result to the input under `Tm.eval`. -/
structure Simplified extends Bits where
  proof : Expr
deriving Inhabited

namespace Optimize

/-- Intermediate result with a proof on terms (`Same new old`). -/
structure Reduction extends Bits where
  proof : Expr
deriving Inhabited

private structure Ctx where
  Var : Expr
  Lut : Expr

private def Ctx.app (c : Ctx) (name : Name) (args : Array Expr) : Expr :=
  mkAppN (mkApp2 (mkConst name) c.Var c.Lut) args

private def applyRule (c : Ctx) (width : Nat) (rw : Rewrite) : MetaM Reduction := do
  let proof := c.app rw.lemmaName rw.args
  let type ← inferType proof
  let_expr Same _ _ _ _ new _ := type | throwError "bad optimizer rule: {rw.lemmaName}"
  return ⟨⟨width, new⟩, proof⟩

/-- If b → x → y, compose to b → y. -/
private def compose (c : Ctx) (b : Bits) (x y : Reduction) : Reduction :=
  if y.tm == x.tm then ⟨y.toBits, x.proof⟩
  else ⟨y.toBits, c.app ``trans #[mkRawNatLit b.w, y.tm, x.tm, b.tm, y.proof, x.proof]⟩

private def congrProof (c : Ctx) (width : Nat) (node : Node)
    (args : Array Bits) (newArgs : Array Reduction) : Expr :=
  let (ctor, params) := node.head width
  let congr := Name.str (``Congr.app).getPrefix ctor.getString!
  c.app congr (params ++ newArgs.map (·.tm) ++ args.map (·.tm) ++ newArgs.map (·.proof))

private def visit (c : Ctx) (recall : Bits → MetaM Reduction) (b : Bits) : MetaM Reduction := do
  if b.w == 0 then
    let z := (Node.lit 0).toExpr c.Var c.Lut 0
    return ⟨⟨0, z⟩, c.app ``nil #[b.tm]⟩
  let node ← b.node
  let args := node.children
  let newArgs ← args.mapM recall
  let new := node.rebuild (newArgs.map (·.toBits))
  let t : Bits := ⟨b.w, new.toExpr c.Var c.Lut b.w⟩
  if t.tm != b.tm then
    let r ← recall t
    -- If only scalar parameters changed at this node, defeq here.
    if args.zip newArgs |>.all (fun (x,y) => x.tm == y.tm) then return r
    -- Use congruence even for defeq changes in children: don't rely on
    -- defeq deep in a DAG.
    return compose c b ⟨t, congrProof c b.w node args newArgs⟩ r
  if let some rule ← step? b.w node then
    let x ← applyRule c b.w rule
    return compose c b x (← recall x.toBits)
  return ⟨b, c.app ``refl #[mkRawNatLit b.w, b.tm]⟩

private partial def run (c : Ctx) (cache : IO.Ref (Std.HashMap Expr Reduction))
    (b : Bits) : MetaM Reduction := do
  if let some r := (← cache.get)[b.tm]? then return r
  let r ← withIncRecDepth <| visit c (run c cache) b
  cache.modify (·.insert b.tm r)
  return r

def mkReducer (Var Lut : Expr) : MetaM (Bits → MetaM Reduction) := do
  let cache ← IO.mkRef {}
  return fun b => withTransparency .all <|
    withOptions (smartUnfolding.set · false) <| run ⟨Var, Lut⟩ cache b

end Optimize

/-- Make a simplifier. The proof in the result has type
`Tm.eval s.vars s.luts new = Tm.eval s.vars s.luts old`. -/
def mkSimplifier (s : Semantics) : MetaM (Bits → MetaM Simplified) := do
  let reduce ← Optimize.mkReducer s.Var s.Lut
  return fun b => do
    let r ← reduce b
    let pf := mkAppN (mkConst ``Optimize.Same.eq)
      #[s.Var, s.Lut, mkRawNatLit b.w, r.tm, b.tm, r.proof, s.vars, s.luts]
    return ⟨r.toBits, pf⟩

/-- Compose a reification result with simplification of its term. -/
def Result.afterSimplify (s : Semantics) (r : Result) (x : Simplified) : MetaM Result := do
  if x.tm == r.tm then return r
  let type ← withTransparency .all do whnf (← inferType r.proof)
  let start := fun name => mkApp (mkConst name) (mkRawNatLit r.w)
  let head := match r.kind with
    | .prop => mkConst ``Optimize.postProp
    | .nat => start ``Optimize.postNat
    | .data .. => start ``Optimize.postData
  let pf := mkApp5 head (s.mkEval x.toBits) (s.mkEval r.toBits) x.proof type.appArg! r.proof
  return { r with tm := x.tm, proof := pf }

/-- Make a simplifier of reified terms maintaining their proof (see `Result`). -/
def mkResultSimplifier (s : Semantics) : MetaM (Result → MetaM Result) := do
  let simplify ← mkSimplifier s
  return fun r => do r.afterSimplify s (← simplify r.toBits)

end

end OAI.Tactic.SIMD.Reify
