module
public import OAI.Tactic.SIMD.Backend.Gather

/-!
# Chunk size policy and input checks
-/

public meta section
namespace OAI.Tactic.SIMD.Backend

open Lean

namespace Build

def packetCap (cfg : Config) := min cfg.packetBits (2^25)

private def checkValue (n w v : Nat) : Except String Unit := do
  if n * max 1 w > 2^27 then throw "packed input too large"
  if v != 0 && v.log2 ≥ n*w then throw "high bits in packed input"

private def checkLimits (x : Node) : Except String Unit := do
  if x.n ≥ 2^40 then throw "column too long"
  if x.w > 2^20 then throw "column too wide"
  match x.op with
  | .packed v _ => checkValue x.n x.w v
  | .scalar (.extract s) =>
    if s > 2^20 then throw "extract offset too large"
  | _ => pure ()

private def packet (p : Program) (x : Node) : Nat × Nat :=
  match x.op with
  | .lookup =>
    let m := p.nodes[x.args[0]!]!.n
    (max 1 (x.w + tagBits m), max x.n m)
  | .rank =>
    let src := p.nodes[x.args[0]!]!
    let k := src.n+1
    (2*src.w + tagBits k, max x.n k)
  | _ => (0,0)

private def start (cfg : Config) := max 1 (min cfg.rows (2^20))

private def rowsFor (p : Program) (cfg : Config) (x : Node) : Nat := Id.run do
  let (pw,pn) := packet p x
  let ws := x.args.map (p.nodes[·]!.w)
  let w := match x.op with
    | .scalar (.extract s) => max s x.w
    | _ => x.w
  let w := if cfg.localRows then ws.foldl max w else w
  let scalar? := match x.op with
    | .scalar op => some (op.blockOp ws x.w).2
    | _ => none
  let mut r := start cfg
  for _ in [:21] do
    if r ≤ 1 then return 1
    let cap n := if cfg.localRows then r else min r n
    let bits := match scalar? with
      | some op => (op.cost (min x.n r) x.w).bits
      | none => 0
    if pw * cap pn ≤ packetCap cfg && w * cap x.n ≤ 2^26 &&
        bits ≤ max 1_000_000_000 (cfg.budget/2) then return r
    r := r/2
  return 1

/-- Lookup at rank using the same table; reuse the packet deliveries. -/
def reuse (p : Program) (x : Node) : Bool := Id.run do
  let .lookup := x.op | return false
  let t := x.args[0]!
  let r := p.nodes[x.args[1]!]!
  let .rank := r.op | return false
  return r.args[0]! == t && r.w ≥ tagBits p.nodes[t]!.n

def override (p : Program) (ext : Extras) : Program :=
  -- For downstream dependency analysis. We use op=index (dummy)
  -- on imported nodes to mark "no inputs or special requirements".
  let nodes := ext.imports.foldl (init := p.nodes) fun xs (i,_) =>
    xs.modify i ({ · with op := .index, args := #[] })
  { p with nodes }

/-- Grid sizes by node (for program with overrides applied). -/
def grids (p : Program) (cfg : Config) : Except String (Array Nat × Nat) := do
  let mut rows := #[]
  let mut low := start cfg
  for x in p.nodes do
    checkLimits x
    let r := if reuse p x then rows[x.args[1]!]! else rowsFor p cfg x
    rows := rows.push r
    low := min low r
  if !cfg.localRows then rows := .replicate rows.size low
  return (rows, low)

def checkImports (p : Program) (ext : Extras) : Except String Unit := do
  for (i,im) in ext.imports do
    let x := p.nodes[i]!
    let mut n := 0
    for piece in im do
      if piece.len == 0 then throw "empty imported piece"
      checkValue piece.len x.w piece.val
      n := n + piece.len
    if n != x.n then throw "imported column has wrong length"

end Build

end OAI.Tactic.SIMD.Backend
