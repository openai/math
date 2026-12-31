module
public import OAI.Tactic.RelationalAlgebra.Compiler.Catalog
public import OAI.Tactic.RelationalAlgebra.Bridge
public import OAI.Tactic.RelationalAlgebra.Compiler.Render

/-!
# Scalar proof compilation

For each required unary term, build a bridge proof as in `Bridge`.
This allows discharging unary checks, and also unfolding a computed
table (`Map`) on demand, using exactly the same closed column
expression as in any other proof. Then compile general symbolic
proofs (see `Render`) and register the exports.
-/

public meta section
namespace OAI.Tactic.RelationalAlgebra.Compiler
open SIMD Lean

namespace Scalar

private def tag : RD Tag := do
  match ← nat with
  | 0 => return .var (← nat) (← nat)
  | 1 => return .lit (← nat) (← bigNat)
  | 2 => return .row (← nat) (← nat) (← nat)
  | 3 => return .rank (← nat) (← nat) (← nat)
  | 4 => return .extract (← nat) (← nat) (← nat)
  | 5 => return .mux (← nat)
  | 6 => return .not (← nat)
  | 7 => return .app (← nat) (← nat)
  | 8 => return .and (← nat)
  | 9 => return .or (← nat)
  | 10 => return .xor (← nat)
  | 11 => return .eq (← nat)
  | 12 => return .ult (← nat)
  | 13 => return .add (← nat)
  | 14 => return .sub (← nat)
  | 15 => return .mul (← nat)
  | 16 => return .udiv (← nat)
  | 17 => return .umod (← nat)
  | 18 => return .shl (← nat) (← nat)
  | _ => return .lshr (← nat) (← nat)

private structure Terms where
  info : Export
  /-- Table ID to catalog ID. -/
  tables : Std.HashMap Nat Nat
  /-- Topological node IDs for render. -/
  ids : Array Nat

private def terms (c : Catalog) : RD Terms := do
  let mut tables : Std.HashMap Nat Nat := {}
  let mut cols : Std.HashMap Nat ColRef := {}
  let tableCount ← nat
  for _ in [:tableCount] do
    let id ← nat
    let j ← nat
    tables := tables.insert id j
    cols := cols.insert id ⟨mkRawNatLit c[j]!.n, c[j]!.sem⟩

  let count ← nat
  let mut ids := Array.emptyWithCapacity count
  let mut nodes : Std.HashMap Nat Node := {}
  for _ in [:count] do
    let id ← nat
    let tag ← tag
    let args ← array nat
    ids := ids.push id
    nodes := nodes.insert id { tag, args }

  return { info := { nodes, cols }, tables, ids }

/-- In context of one variable `i : BitVec k`, derive
`sem i.toNat = term`. -/
private structure Entry where
  k : Nat
  col : Nat
  term : Expr
  proof : Expr
deriving Inhabited

private def i := mkBVar 0

private def bridge (c : Catalog) (xs : Terms) : RD (Std.HashMap (Nat × Nat) Entry) := do
  let count ← nat
  let mut m : Std.HashMap (Nat × Nat) Entry := {}
  for _ in [:count] do
    let t ← nat
    let n ← nat
    let k ← nat
    let col ← nat
    let node := xs.info.node t
    let head := node.tag.head (fun _ _ => i) xs.info.col
    let args := node.args.map fun t' => m[(t',n)]!
    let terms := args.map (·.term)
    let term := mkAppN head terms

    let proof :=
      if head.isBVar then mkApp2 (mkConst ``Bridge.index) (mkRawNatLit k) i
      else
        let name := Name.str `OAI.Tactic.RelationalAlgebra.Bridge head.getAppFn.constName!.getString!
        let j := mkApp2 (mkConst ``BitVec.toNat) (mkRawNatLit k) i
        let params := head.getAppArgs.push j
        let cols := args.map fun e => c[e.col]!.sem
        mkAppN (mkConst name) (params ++ cols ++ terms ++ args.map (·.proof))

    m := m.insert (t,n) { k, col, term, proof }

  return m

private def Entry.check (c : Catalog) (ns : Name) (e : Entry) : Expr :=
  let col := c[e.col]!
  let pf := mkConst (Goal.goalName ns ⟨e.col, false⟩)
  let body := mkAppN (mkConst ``Bridge.check)
    #[mkRawNatLit e.k, mkRawNatLit col.n, i, col.sem, e.term, e.proof, pf]
  mkLambda `i .default (mkBV e.k) body

private def Entry.expand (c : Catalog) (e : Entry) : CoreM Expr := do
  let col := c[e.col]!
  let w := mkRawNatLit col.w
  let k := mkRawNatLit e.k
  let n := mkRawNatLit col.n
  let row := mkApp5 (mkConst ``Op.row) w k n col.sem i
  let goal := mkBEqType col.w row e.term
  let bound := mkHolds (mkApp3 (mkConst ``Op.ult) k i (RelationalAlgebra.mkLit e.k col.n))
  let ty := mkForall `hi .default bound (goal.liftLooseBVars 0 1)
  let body := mkAppN (mkConst ``Bridge.expand) #[w, k, n, i, col.sem, e.term, e.proof]
  auxThm (mkForall `i .default (mkBV e.k) ty)
    (mkLambda `i .default (mkBV e.k) body)

private def world (ns : Name) : M ScalarWorld := do
  let c ← catalog ns
  let xs ← parse (terms c)
  let bridges ← parse (bridge c xs)

  let checkCount ← parse nat
  let mut checks : Std.HashMap Nat Expr := {}
  for _ in [:checkCount] do
    let th ← parse nat
    let t ← parse nat
    let n ← parse nat
    checks := checks.insert th (bridges[(t,n)]!.check c ns)

  let sortedCount ← parse nat
  let mut sorted : Std.HashMap Nat Expr := {}
  for _ in [:sortedCount] do
    let id ← parse nat
    let pf := mkConst (Goal.goalName ns ⟨xs.tables[id]!, true⟩)
    sorted := sorted.insert id pf

  let unfoldCount ← parse nat
  let mut unfolds : Std.HashMap Nat Expr := {}
  for _ in [:unfoldCount] do
    let id ← parse nat
    let t ← parse nat
    let n := c[xs.tables[id]!]!.n
    unfolds := unfolds.insert id (← bridges[(t,n)]!.expand c)

  return { ns := ns ++ `Scalar, info := xs.info, terms := xs.ids, checks, sorted, unfolds }

@[inline] private def restrict {α : Type} [Inhabited α] (m : Std.HashMap Nat α) :
    RD (Std.HashMap Nat α) := do
  let count ← nat
  let mut out := {}
  for _ in [:count] do
    let i ← nat
    out := out.insert i m[i]!
  return out

def run (ns : Name) : M Unit := do
  let w ← world ns
  let info ← (← parse render) w
  let nodes ← parse (restrict info.nodes)
  let cols ← parse (restrict info.cols)
  let thms ← parse (restrict info.thms)
  registerExport ns { nodes, cols, thms }

end Scalar
end OAI.Tactic.RelationalAlgebra.Compiler
