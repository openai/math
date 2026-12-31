module

public import OAI.Tactic.RelationalAlgebra.Front.Metadata
public import OAI.Tactic.SIMD.Reify.Node

public section

namespace OAI.Tactic.RelationalAlgebra.Front

open SIMD

/-!
# Scalar reifier

Wrap `SIMD.Reify`, producing direct `Op` expression DAGs and proofs.
-/

meta section
open Lean Meta

private def sem : Reify.Semantics :=
  ⟨mkConst ``BitVec, mkConst ``Col, mkConst ``vars, mkConst ``luts⟩

private def context : Reify.Context where
  toSemantics := sem
  custom? := fun recall e => do
    if e.isMData then return some (← recall e.consumeMData)
    if let .fvar f := e then
      let decl ← f.getDecl
      if decl.isLet then return none
      if decl.type.isAppOf ``BitVec then
        return some (← Reify.mkDefEqVar sem e e)
    return none
  mkLookup := fun t _ => do
    let_expr Table ty := ← whnf (← inferType t) | throwError "expected Table"
    let (c,_) ← Reify.synthCodec ty
    return mkApp3 (mkConst ``encoded) ty c t

private def lookup (out : Emitter) (w : Nat) (lut : Expr) :
    MetaM (ColRef × Expr) := do
  let_expr encoded ty c t := lut | throwError "expected encoded label"
  let t ← withCanUnfoldPred
    (fun _ ci => pure (ci.name != ``decoded && ci.name != ``Table.packed)) (whnf t)
  let (size,col) ← match_expr t with
    | decoded _ _ n f => pure (← whnf n, ← whnf f)
    | Table.packed _ _ n x =>
      let n ← Reify.readNat n
      pure (mkRawNatLit n, ← out.input n w (← Reify.readNat x))
    | _ => throwError "not a parameter or packed LUT: {t}"
  return (⟨size,col⟩, mkApp4 (mkConst ``encoded_decoded) ty c size col)

private partial def bridge (out : Emitter)
    (cache : IO.Ref (Std.HashMap Expr (Expr × Expr))) (b : Reify.Bits) :
    MetaM (Expr × Expr) := withIncRecDepth do
  if let some r := (← cache.get)[b.tm]? then return r
  let node ← b.node
  let w := mkRawNatLit b.w
  let r ← match node with
    | .var v =>
      pure (v, mkApp2 (mkConst ``Bridge.var) w v)
    | .lit k =>
      let d := k &&& ((1 <<< b.w) - 1)
      let x := mkLit b.w d
      pure (x, mkApp4 (mkConst ``Bridge.lit) w (mkRawNatLit k) (mkRawNatLit d) (← mkEqRefl x))
    | .lookup lut i =>
      let (ref,h) ← lookup out b.w lut
      let (x,p) ← bridge out cache i
      let args := #[w, mkRawNatLit i.w, ref.size, ref.col]
      pure (mkAppN (mkConst ``Op.row) (args.push x),
            mkAppN (mkConst ``Bridge.row) (args ++ #[lut,h,i.tm,x,p]))
    | _ =>
      -- Scalar operation `Tm.<op>`, matched signatures to `Op.<op>`
      -- and corresponding lemma `Bridge.<op>`.
      let (name,args) := node.head b.w
      let mkHead := fun sample => mkAppN
        (mkConst ((sample : Name).getPrefix.str name.getString!)) args
      let cs := node.children
      let rs ← cs.mapM (bridge out cache)
      let xs := rs.map (·.1)
      pure (mkAppN (mkHead ``Op.app) xs,
            mkAppN (mkHead ``Bridge.app)
              (cs.map (·.tm) ++ xs ++ rs.map (·.2)))
  cache.modify (·.insert b.tm r)
  return r

/-- Reify scalar terms (same context, sharing). For data `e` returns a
scalar and a proof that it equals `Codec.encode e`. For propositions
returns a proof `scalar = Op.lit 1 1 ↔ e`; for naturals a proof
`scalar.toNat = e`. Variables must be bitvectors. -/
def mkReifier (out : Emitter) : MetaM (Expr → MetaM (Expr × Expr)) := do
  let reify ← Reify.mkReifier context
  let cache ← IO.mkRef {}
  return fun e => withTransparency .all <| withOptions (smartUnfolding.set · false) do
    let r ← reify e
    let (a,p) ← bridge out cache r.toBits
    let w := mkRawNatLit r.w
    return (a, match r.kind with
      | .prop => mkApp5 (mkConst ``Bridge.prop) r.tm a e p r.proof
      | .nat => mkApp6 (mkConst ``Bridge.nat) w r.tm a e p r.proof
      | .data ty c => mkApp6 (mkConst ``Bridge.data) w r.tm a
          (mkApp3 (mkConst ``Codec.encode) ty c e) p r.proof)
