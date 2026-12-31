module
public import OAI.Tactic.RelationalAlgebra.Compiler.Catalog
public import OAI.Tactic.RelationalAlgebra.ColumnRewrite.GatherBatch
public import OAI.Tactic.RelationalAlgebra.Compiler.Job

/-!
# Column proof compilation

SIMD discharges goals computationally; we postprocess these via a DAG
of lemma applications to prove goals about the original columns.
-/

public meta section
namespace OAI.Tactic.RelationalAlgebra.Compiler
open SIMD Lean

namespace ColumnProof

private def arg (c : Catalog) (ps : Array Expr) : RD Expr := do
  match ← nat with
  | 0 => return mkRawNatLit (← nat)
  | 1 => return mkRawNatLit (← bigNat)
  | 2 => return c[← nat]!.sem
  | 3 => return ps[← nat]!
  | _ => return mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

private def step (ns : Name) (c : Catalog) (ps : Array Expr) : RD (Expr × Option Expr) := do
  let alias := (← nat) != 0
  match ← nat with
  | 0 =>
    let g ← Goal.read
    return (mkConst (g.backendName ns), none)
  | 1 =>
    let name := Name.str `OAI.Tactic.RelationalAlgebra.ColumnRewrite (← string)
    return (mkAppN (mkConst name) (← array (arg c ps)), none)
  | 2 =>
    let a := c[← nat]!
    let b := c[← nat]!
    return (ps[← nat]!, if alias then some <|
      mkApp4 (mkConst ``Col.Agree) (mkRawNatLit a.w) (mkRawNatLit a.n) a.sem b.sem
    else none)
  | 3 =>
    let a := c[← nat]!
    let b := c[← nat]!
    return (ps[← nat]!, if alias then some <|
      mkApp5 (mkConst ``ColumnRewrite.Same) (mkRawNatLit a.n) (mkRawNatLit a.w) (mkRawNatLit b.w) a.sem b.sem
    else none)
  | _ =>
    let g ← Goal.read
    return (ps[← nat]!, if alias then some (g.type c) else none)

def run (ns : Name) : M Unit := do
  let c ← catalog ns
  let count ← parse nat
  let mut ps := Array.emptyWithCapacity count
  for _ in [:count] do
    let (pf, ty?) ← parse (step ns c ps)
    let e ← if let some ty := ty? then auxThm ty pf else pure pf
    ps := ps.push e
  let goals ← parse nat
  for _ in [:goals] do
    let g ← parse Goal.read
    discard <| addTheorem (g.goalName ns) (g.type c) ps[← parse nat]!

end ColumnProof
end OAI.Tactic.RelationalAlgebra.Compiler
