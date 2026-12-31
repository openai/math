module
public import OAI.Tactic.RelationalAlgebra.Access
public import OAI.Tactic.SIMD.Auxiliary
public meta import OAI.Tactic.SIMD.Binary

/-!
# RelationalAlgebra compiler interfaces
-/

public meta section
namespace OAI.Tactic.RelationalAlgebra.Compiler
open Lean

/-- Binary certificate. Assumes well-formed data from the certificate
generator; correctness ultimately rests on checking the produced proofs. -/
structure Input where
  bytes : ByteArray
  pos : Nat := 0
deriving Inhabited

abbrev RD := StateM Input

/-- Base 128, high bit indicates continuation. -/
def nat : RD Nat := fun s => Id.run do
  let mut p := s.pos
  let mut x := 0
  for i in [:10] do
    let b := s.bytes[p]!.toNat
    p := p + 1
    x := x + ((b%128) <<< (7*i))
    if b < 128 then break
  return (x, { s with pos := p })

def string : RD String := do
  let n ← nat
  let s ← get
  set { s with pos := s.pos + n }
  return String.fromUTF8! (s.bytes.extract s.pos (s.pos + n))

def bigNat : RD Nat := do
  let n ← nat
  let s ← get
  set { s with pos := s.pos + n }
  return SIMD.readNatLE s.bytes s.pos n

@[inline] def array {α : Type} (read : RD α) : RD (Array α) := do
  let n ← nat
  let mut xs := Array.emptyWithCapacity n
  for _ in [:n] do
    xs := xs.push (← read)
  return xs

def addTheorem (name : Name) (type value : Expr) : CoreM Expr := do
  addDecl (.thmDecl { name, levelParams := [], type, value })
  return mkConst name

/-- Input to scalar proof replay. -/
structure ScalarWorld where
  /-- Namespace for declarations by scalar replay. -/
  ns : Name
  /-- Scalar nodes and column references. -/
  info : Export
  /-- IDs of terms (`info.nodes` keys), topological. -/
  terms : Array Nat
  /-- Theorem ID → proof (for direct unary checks). -/
  checks : Std.HashMap Nat Expr
  /-- Table ID → sortedness proof (when called for). -/
  sorted : Std.HashMap Nat Expr
  /-- Table ID → proof (when called for): in bounds, lookup =
  defining scalar expression. -/
  unfolds : Std.HashMap Nat Expr

end OAI.Tactic.RelationalAlgebra.Compiler
