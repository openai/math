module
public import OAI.Tactic.SIMD.Backend
public import OAI.Tactic.SIMD.Reify
public import OAI.Tactic.SIMD.Reify.Optimize
public import OAI.Tactic.SIMD.Tactic.Bridge
public meta import Lean.Elab.ConfigEval

/-!
# Proving assertions about packed tables

`simd` proves a closed goal of the form `∀ i : Nat, i < n → P i`. For example,
the four rows of this two-bit table encode their own indices.

```lean
open OAI.Tactic.SIMD

def indices : Table (BitVec 2) := .packed 4 0xca
theorem row_indices : ∀ i < indices.size, (indices.row i).toNat = i := by simd
```

The tactic translates the assertion at one row into operations on whole
columns. The backend proves these operations correct by kernel reduction,
and `Tactic.Bridge` recovers the original assertion at each index.

Use concrete packed tables and fixed-width bit vectors. The reifier supports
arithmetic, comparisons, bitwise operations, Boolean connectives, conditionals,
and field projections from records with a `Codec` instance. Keep table sizes
closed and unfoldable. For large inputs, batch lookups to share the cost of
reading the table. Enable `trace.OAI.Tactic.SIMD` to inspect the schedule.
-/

public meta section
namespace OAI.Tactic.SIMD.Tactic

open Lean Meta Backend

private abbrev nat := mkRawNatLit

private def closed (what : String) (e : Expr) : MetaM Unit := do
  if e.hasMVar || e.hasFVar || e.hasLooseBVars || e.hasLevelParam then
    throwError "{what} not closed"

private def context (n : Nat) (i hi : Expr) : MetaM Reify.Context := do
  let sem : Reify.Semantics :=
    ⟨mkConst ``Var, mkConst ``Col, mkApp (mkConst ``vars) i, mkConst ``luts⟩
  let w := if n ≤ 1 then 0 else (n-1).log2+1
  let tm := mkApp4 (mkConst ``Tm.var) sem.Var sem.Lut (nat w)
    (mkConst ``PUnit.unit [.one])
  let proof := mkApp5 (mkConst ``bound) (nat w) (nat n) i hi
    (← mkEqRefl (mkConst ``Bool.true))
  return {
    toSemantics := sem
    custom? := fun recur e => do
      if e == i then return some { w, tm, kind := .nat, proof }
      if e.isMData then return some (← recur e.consumeMData)
      return none
    mkLookup := fun t _ => do
      let_expr Table ty := ← whnf (← inferType t) | throwError "expected table type"
      let (c,_) ← Reify.synthCodec ty
      return mkApp3 (mkConst ``label) ty c t
  }

private structure Check where
  n : Nat
  p : Expr
  tm : Expr
  proof : Expr

private def reify (goal : Expr) : MetaM Check := do
  closed "SIMD goal" goal
  forallBoundedTelescope goal (some 2) fun is p => do
    let #[i, hi] := is | throwError "expected ∀ i : Nat, i < n → ..."
    let type ← inferType hi
    unless type.isAppOfArity ``LT.lt 4 || type.isAppOfArity ``Nat.lt 2 do
      throwError "expected i < n"
    let n ← Reify.readNat type.appArg!
    let lt := mkApp2 (mkConst ``Nat.lt) i (nat n)
    unless (← isDefEq (← inferType i) (mkConst ``Nat)) && (← isDefEq type lt) do
      throwError "expected i < n"
    let c ← context n i hi
    let simplify ← Reify.mkResultSimplifier c.toSemantics
    let r ← simplify (← (← Reify.mkReifier c) p)
    let .prop := r.kind | throwError "expected proposition"
    let tm ← instantiateMVars r.tm
    closed "reified circuit" tm
    let proof ← mkLambdaFVars is (← instantiateMVars r.proof)
    closed "reification proof" proof
    return { n, p := ← mkLambdaFVars is p, tm, proof }

/-! ## Compiler -/

private structure Result where
  node : Nat
  depth : Nat
  proof : Expr
deriving Inhabited

private structure State where
  nodes : Array Backend.Node := #[]
  terms : Std.HashMap Expr Result := {}
  labels : Std.HashMap Expr Result := {}

private abbrev M := StateRefT State MetaM

private def getNode (r : Result) : M Backend.Node := do
  return (← get).nodes[r.node]!

private def sem (r : Result) : M Expr := do return (← getNode r).sem

private def add (n w : Nat) (op : Op) (xs : Array Result) (proof : Expr) : M Result := do
  let args := xs.map (·.node)
  let node ← modifyGet fun s =>
    (Backend.Node.withDefaultSem s.nodes { n, w, op, args }, s)
  -- Periodically alias semantics to keep defeq cheap.
  let depth := xs.foldl (fun d r => max d (r.depth + 1)) 0
  let (node, depth) ← if depth ≥ 4 then
    let e ← auxDef (mkApp (mkConst ``Col) (nat w)) node.sem
    pure ({ node with sem := e }, 0)
  else pure (node, depth)
  modifyGet fun s =>
    (⟨s.nodes.size, depth, proof⟩, { s with nodes := s.nodes.push node })

private def input (w : Nat) (lut : Expr) : M Result := do
  if let some r := (← get).labels[lut]? then return r
  let_expr label _ _ t := lut | throwError "expected lookup label"
  let some t ← whnfUntil t ``Table.packed | throwError "expected Table.packed"
  let_expr Table.packed ty c n x := t | throwError "expected Table.packed"
  let m ← Reify.readNat n
  let v ← Reify.readNat x
  -- Keep the literal folded.
  let x ← if x.isConst then pure x else auxDef (mkConst ``Nat) x
  let r ← add m w (.packed v x) #[] (mkApp4 (mkConst ``packed) ty c (nat m) x)
  modify fun s => { s with labels := s.labels.insert lut r }
  return r

private def scalar? : Reify.Node → Option Scalar
  | .var .. | .lookup .. => none
  | .lit k => some (.lit k)
  | .extract s _ _ => some (.extract s)
  | .app .. => some .app
  | .mux .. => some .mux
  | .not .. => some .not
  | .and .. => some .and
  | .or .. => some .or
  | .xor .. => some .xor
  | .add .. => some .add
  | .sub .. => some .sub
  | .mul .. => some .mul
  | .udiv .. => some .udiv
  | .umod .. => some .umod
  | .eq .. => some .eq
  | .ult .. => some .ult
  | .shl .. => some .shl
  | .lshr .. => some .lshr

private partial def compile (n : Nat) (b : Reify.Bits) : M Result := withIncRecDepth do
  if let some r := (← get).terms[b.tm]? then return r
  let r ← match ← b.node with
    | .var _ =>
      add n b.w .index #[] (mkApp (mkConst ``Bridge.var) (nat b.w))
    | .lookup lut i =>
      let t ← input b.w lut
      let m := (← getNode t).n
      let j ← compile n i
      add n b.w .lookup #[t,j] (mkAppN (mkConst ``Bridge.lookup)
        #[nat b.w, nat i.w, nat m, lut, ← sem t, t.proof, i.tm, ← sem j, j.proof])
    | node =>
      let some op := scalar? node | throwError "expected scalar op"
      let (name, params) := node.head b.w
      let lemmaFn := mkConst ((``Bridge).str name.getString!)
      let children := node.children
      let xs ← children.mapM (compile n)
      add n b.w (.scalar op) xs (mkAppN lemmaFn
        (params ++ children.map (·.tm) ++ (← xs.mapM sem) ++ xs.map (·.proof)))
  modify fun s => { s with terms := s.terms.insert b.tm r }
  return r

/-- Prove a closed single-index check. See the `simd` tactic.
May add auxiliary declarations like `Backend.Program.prove`. -/
def prove (goal : Expr) (cfg : Backend.Config := {}) : MetaM Expr := do
  let (c, r, s) ← MetaM.run' <| withTransparency .all <|
      withOptions (smartUnfolding.set · false) do
    let c ← reify goal
    let (r, s) ← (compile c.n ⟨1, c.tm⟩).run {}
    return (c, r, s)
  trace[OAI.Tactic.SIMD] s!"SIMD: checking {c.n} rows, {s.nodes.size} nodes"
  let p : Program := ⟨s.nodes, #[r.node]⟩
  let #[ok] ← p.prove cfg | throwError "unexpected backend result"
  let proof := mkAppN (mkConst ``finish)
    #[nat c.n, c.p, c.tm, s.nodes[r.node]!.sem, c.proof, r.proof, ok]
  auxThm goal proof

open Lean Elab Tactic

declare_config_elab elabConfig Backend.Config

/-- Verify a concrete row-wise assertion `∀ i : Nat, i < n → ...`.
The module documentation describes the supported expressions. -/
elab &"simd" cfg:optConfig : tactic => withMainContext do
  let config ← elabConfig cfg
  let p ← prove (← getMainTarget) config
  (← getMainGoal).assign p
  replaceMainGoal []

end OAI.Tactic.SIMD.Tactic
