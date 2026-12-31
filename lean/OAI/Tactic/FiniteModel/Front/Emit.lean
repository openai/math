module

public import OAI.Tactic.FiniteModel.Front.Lower
public import OAI.Tactic.FiniteModel.Tables
public import OAI.Tactic.SIMD.Reify

/-! Generate low theory definitions and the frontend bridge theorem. -/

public meta section
namespace OAI.Tactic.FiniteModel.Front
open Lean Meta

def emit (ns rules query : Name) : MetaM Unit := withExporting do
  let theoryTy := mkConst ``Low.Theory
  let alias : Lower.Alias := fun tag id e =>
    Tables.define (ns.str s!"{tag}{id}") theoryTy e
  withHigh rules query fun c h => do
    let (_,t,q?) ← Lower.run SIMD.Reify.mkReifier c h alias
    let some q := q? | throwError "missing query"
    let theory ← Tables.define (ns.str "theory") theoryTy t
    let goal ← Tables.define (ns.str "goal") (mkConst ``Low.Query) q.low
    withLocalDeclD `claim (pf ``Low.Claim #[theory,goal]) fun claim => do
      let params := #[claim,c.s,c.x,c.hx]
      let type ← mkForallFVars params (pf query #[c.s,c.x])
      let value ← mkLambdaFVars params (mkApp q.proof claim)
      addDecl (.thmDecl { name := ns.str "bridge", levelParams := [], type, value })

end OAI.Tactic.FiniteModel.Front
