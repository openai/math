module

public meta import OAI.Tactic.ProofInput
public import OAI.Tactic.SAT.Tables
public import OAI.Tactic.SIMD.Auxiliary
public meta import OAI.Tactic.SIMD.Binary

/-!
# Loading SAT interface tables

Crossing point between two certificate paths: concrete tables of clauses
and literals. The generated declarations serve for both paths.
-/

public meta section
namespace OAI.Tactic.FiniteModel
open Lean SIMD

namespace Tables

structure Data where
  file : ByteArray
  pos : Nat := 0

abbrev M := StateRefT Data CoreM

def bytes (len : Nat) : M Nat := do
  let s ← get
  unless s.pos + len ≤ s.file.size do throwError "unexpected EOF"
  set { s with pos := s.pos + len }
  return readNatLE s.file s.pos len

def runFile {α : Type} (path : String) (m : M α) : CoreM α := do
  let (a,s) ← m.run { file := ← readBinaryInput path }
  unless s.pos == s.file.size do throwError "trailing bytes"
  return a

/-- Define a public (exposed) constant of the given name. -/
def define (name : Name) (type value : Expr) : CoreM Expr := withExporting do
  let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) value + 1)
  modifyEnv (addNoncomputable · name)
  addDecl (.defnDecl { name, levelParams := [], type, value, hints, safety := .safe })
  return mkConst name

structure Block where
  n : Nat
  col : Expr
deriving Inhabited

def block (name : Name) (w : Nat) : M Block := do
  let n ← bytes 4
  let data ← bytes ((n*w + 7)/8)
  let word ← define name (mkConst ``Nat) (mkBigNat data)
  let col := mkApp3 (mkConst ``lane) (mkRawNatLit n) (mkRawNatLit w) word
  return ⟨n,col⟩

partial def concat (w : Expr) (blocks : Array Block) (i count : Nat) : Block :=
  if count ≤ 1 then blocks[i]!
  else
    let k := count / 2
    let a := concat w blocks i k
    let b := concat w blocks (i+k) (count-k)
    ⟨a.n+b.n, mkApp4 (mkConst ``Col.cat) w (mkRawNatLit a.n) a.col b.col⟩

def column (name : Name) (w : Nat) (blocks : Array Block) : CoreM Block := do
  let w := mkRawNatLit w
  let b := concat w blocks 0 blocks.size
  let col ← define name (mkApp (mkConst ``Col) w) b.col
  return { b with col }

def readTable (ns : Name) (label : String) : M Unit := do
  let count ← bytes 4
  if count == 0 then throwError "expected at least one chunk"
  let mut rows := #[]
  let mut lits := #[]
  for i in [:count] do
    rows := rows.push (← block (ns.str s!"{label}Rows{i}") 129)
    lits := lits.push (← block (ns.str s!"{label}Lits{i}") 32)
  let r ← column (ns.str s!"{label}Rows") 129 rows
  let l ← column (ns.str s!"{label}Lits") 32 lits
  let val := mkApp4 (mkConst ``SAT.ofColumns) (mkRawNatLit r.n) (mkRawNatLit l.n) r.col l.col
  let _ ← define (ns.str label) (mkConst ``SAT.Clauses) val

/-- Declare both clause tables in `ns`.

Each table starts with a chunk count. A chunk consists of a block of rows followed by
a block of literals. Each block has a length followed by vertically packed bits padded
to whole bytes. Counts and lengths are little-endian 32-bit integers. -/
def load (ns : Name) (path : String) : CoreM Unit := runFile path do
  readTable ns "input"
  readTable ns "output"

end Tables

end OAI.Tactic.FiniteModel
