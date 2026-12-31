module

public import OAI.Tactic.FiniteModel.Front.Lower
public import OAI.Tactic.SIMD.Packed

/-!
# Export to grounder

Untrusted interchange format for experimenting with schemas and generating
certificates outside Lean. None of the grounder's output is trusted.
-/

public meta section
namespace OAI.Tactic.FiniteModel.Front.Serialize
open Lean Meta SIMD Reify

private partial def hexCore (len n : Nat) : String :=
  if len < 128 then
    let cs := Nat.toDigits 16 n
    String.ofList (List.replicate (len - cs.length) '0' ++ cs)
  else
    let k := len / 2
    hexCore (len-k) (n >>> (4*k)) ++ hexCore k (n &&& ((1 <<< (4*k)) - 1))

private def hex (n : Nat) : String :=
  hexCore (n.log2 / 4 + 1) n

private def name (n : Name) : String :=
  "x" ++ String.join (n.toString.toUTF8.data.toList.map fun b => hexCore 2 b.toNat)

private def opt {α : Type} (f : α → String) (x : Option α) : String :=
  if let some a := x then f a else "-"

private def bit (b : Bool) : String := if b then "1" else "0"

structure State where
  nodes : Std.HashMap Expr Nat := {}
  tables : Std.HashMap Expr Nat := {}
  lines : Array String := #[]

abbrev Out := StateRefT State MetaM

def emit (s : String) : Out Unit :=
  modify fun st => { st with lines := st.lines.push s }

def table (w : Nat) (e : Expr) : Out Nat := do
  if let some id := (← get).tables[e]? then return id
  unless e.isAppOf ``Low.lookup do throwError "expected lookup label"
  let some p ← whnfUntil e.appArg! ``Table.packed | throwError "expected Table.packed"
  let n ← readNat p.appFn!.appArg!
  let x ← readNat p.appArg!
  let id := (← get).tables.size
  emit s!"table {id} {w} {n} {hex x}"
  modify fun st => { st with tables := st.tables.insert e id }
  return id

def varText (e : Expr) : MetaM String := do
  match_expr e with
  | Low.Var.lot => return "lot"
  | Low.Var.piece _ k => return s!"arg {← readNat k}"
  | Low.Var.idx _ => return "idx"
  | _ => throwError "expected variable"

partial def node (b : Bits) : Out Nat := do
  if let some id := (← get).nodes[b.tm]? then return id
  let op ← match ← b.node with
  | .var v => do varText v
  | .lookup l i => pure s!"lookup {← table b.w l} {← node i}"
  | .lit k => pure s!"lit {hex k}"
  | .extract s _ x => pure s!"extract {s} {← node x}"
  | .not x => pure s!"not {← node x}"
  | .mux c x y => pure s!"mux {← node c} {← node x} {← node y}"
  | .app x y => pure s!"app {← node x} {← node y}"
  | .and x y => pure s!"and {← node x} {← node y}"
  | .or x y => pure s!"or {← node x} {← node y}"
  | .xor x y => pure s!"xor {← node x} {← node y}"
  | .eq x y => pure s!"eq {← node x} {← node y}"
  | .ult x y => pure s!"ult {← node x} {← node y}"
  | .add x y => pure s!"add {← node x} {← node y}"
  | .sub x y => pure s!"sub {← node x} {← node y}"
  | .mul x y => pure s!"mul {← node x} {← node y}"
  | .udiv x y => pure s!"udiv {← node x} {← node y}"
  | .umod x y => pure s!"umod {← node x} {← node y}"
  | .shl x y => pure s!"shl {← node x} {← node y}"
  | .lshr x y => pure s!"lshr {← node x} {← node y}"
  let id := (← get).nodes.size
  emit s!"node {id} {b.w} {op}"
  modify fun st => { st with nodes := st.nodes.insert b.tm id }
  return id

def lit (l : Code.Lit) : Out String := do
  return s!"lit {l.id} {bit l.neg} {← node l.arg}"

def bounds : Option (Bits × Bits) → Out String
  | none => return "-"
  | some (x,y) => return s!"range {← node x} {← node y}"

def body : Code.D → Out String
  | .lit l => lit l
  | .or a b => return s!"or {← body a} {← body b}"
  | .guard g a => return s!"guard {← node g} {← body a}"
  | .loop w bs a => return s!"loop {w} {← bounds bs} {← body a}"

def sig (n : Option Name) (ps : Code.Layout) : String :=
  ps.foldl (fun s (p,w) => s!"{s} {name p} {w}") s!"{opt name n} {ps.size}"

def schema (s : Code.Schema) : Out Unit := do
  emit "finite-model-schema 1"
  for a in s.syms, i in [:s.syms.size] do
    emit s!"sym {i} {sig a.name? a.params} {← node a.rigid} {opt toString a.rule?}"
  for a in s.rules, i in [:s.rules.size] do
    let hd ← a.head.mapM lit
    let props := s!"{bit a.want} {← node a.guard} {← bounds a.rg}"
    emit s!"rule {i} {sig a.name? a.params} {props} {opt id hd} {← body a.body}"
  if let some q := s.query then
    emit s!"query {q.n} {← node q.lot} {← node q.ix} {← node q.keep} {← body q.body}"
  emit "end-schema"

def text (r : Lower.Builder) (rules : Name) (q : Option Name) : MetaM String :=
  withHigh rules q fun c h => do
    let (_,st) ← (schema (← Lower.schema r c h)).run {}
    return String.intercalate "\n" st.lines.toList

end OAI.Tactic.FiniteModel.Front.Serialize
