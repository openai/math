module

public import OAI.Tactic.RelationalAlgebra.Front.Rule

public section

namespace OAI.Tactic.RelationalAlgebra.Front

open SIMD

/-!
# Forward Horn clause rule wrappers
-/

theorem tupleIff (α : Type) [Codec α] (p : α → Prop)
    (x : α) (k) (e : k = Codec.encode x) :
    p (Codec.decode k) ↔ p x := by
  rw [e, Codec.decode_encode]

meta section
open Lean Meta

private structure Packed where
  type : Expr
  iffOrig : Expr
  code : String
deriving Inhabited

private def packForward (c : Compile) (ps : Array Predicate) (e : Expr)
    (requireAtom := false) : MetaM Packed := do
  let some (p,xs) ← atom? ps e | do
    if requireAtom then throwError "expected predicate atom"
    let r ← c.prop e
    return ⟨r.holds, r.iffProof, s!"scalar {← c.serialize r.scalar}"⟩
  let x := p.tuple.pack xs
  let (k,h) ← c.reify x
  let f ← withLocalDeclD `y p.tuple.type fun y =>
    mkLambdaFVars #[y] (p.predTuple y)
  return {
    type := mkApp p.packed k
    iffOrig := mkApp6 (mkConst ``tupleIff) p.tuple.type p.tuple.codec f x k h
    code := s!"atom {asText p.name} {← c.serialize k}"
  }

def makeForward (c : Context) (ps : Array Predicate) (name : Name)
    (rule : Expr) : MetaM Unit := do
  let (ds,stmt) ← forallData (← inferType rule)
  let vars ← mkTuple ds
  withLocalDeclD `v vars.BV fun v => do
    let args := vars.fromBV v
    let (hyps,concl) ← parts (stmt.instantiateRev args)
    let f ← c.mkCompile #[v]
    let hs ← hyps.mapM (packForward f ps ·)
    let t ← packForward f ps concl true
    c.out.write s!"forward {asText name} {widths ds} {hs.size}"
    for h in hs do c.out.write h.code
    c.out.write t.code
    c.out.modify fun m => { m with forwards := m.forwards.push name }
    bindTypes (hs.map (·.type)) fun ys => do
      let mut pf := mkAppN rule args
      for h in hs, orig in hyps, y in ys do
        pf := mkApp pf (mkApp4 (mkConst ``Iff.mp) h.type orig h.iffOrig y)
      pf := mkApp4 (mkConst ``Iff.mpr) t.type concl t.iffOrig pf
      let binders := #[v] ++ ys
      c.addDecl (`forward ++ name) true
        (← mkForallFVars binders t.type)
        (← mkLambdaFVars binders pf)
