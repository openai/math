module
public import OAI.Tactic.SIMD.Backend.Program
public import OAI.Tactic.SIMD.Backend.Cert

/-!
# Cross-job checkpoints

Can save and reuse whole columns between programs (and between files,
with client support). Here is the extra interface.
-/

public meta section
namespace OAI.Tactic.SIMD.Backend

open Lean

/-- A certified chunk of data. Length > 0 and
length × max(1,width) ≤ 2^27 for imports. -/
structure Piece where
  len : Nat
  /-- Vertically packed data, no high junk bits. -/
  val : Nat
  /-- Expression reducing to val. -/
  term : Expr
  /-- Proof of `Valid w node.sem ⟨start,len⟩ term`. -/
  proof : Expr
  /-- Estimate of additional work units to decode term in the kernel
  (0 for a literal or something as cheap as `mkBigNat`). -/
  cost : Nat := 0
deriving Inhabited

/-- Pieces partitioning a column in order. -/
abbrev Image := Array Piece

/-- Additional inputs and outputs. As in Program, all expressions closed.
Can use dummy expression fields for dry run. -/
structure Extras where
  /-- Request sortedness proofs for these nodes. -/
  sorted : Array Nat := #[]
  /-- Save certified values of these nodes. -/
  save : Array Nat := #[]
  /-- Override computation of these nodes by reading certified values.
  The node op and args are ignored. -/
  imports : Array (Nat × Image) := #[]
  /-- Known sortedness proofs (`Col.Sorted node.n node.sem`). -/
  knownSorted : Array (Nat × Expr) := #[]
  /-- For expensive `.packed` inputs, as in `Piece.cost`. -/
  packedCosts : Array (Nat × Nat) := #[]
  /-- Give each saved value a name and certify the returned images in their own
  theorem. Use this when passing an image to another module. -/
  wrapImages : Bool := false
deriving Inhabited

/-- Outputs of `Program.proveMore`. -/
structure Results where
  goals : Array Expr
  sorted : Array Expr
  /-- For saved nodes, Images with partition into uniform blocks (see
  `nodeRowsMore`), last block possibly shorter.
  For use across modules: clients should provide a suitable interface,
  e.g. wrapping terms in constants, then proving public theorems from
  returned proofs. Term formats: see `Program.proveMore`. -/
  images : Array Image

end OAI.Tactic.SIMD.Backend
