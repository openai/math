module

/-!
# SAT compiler API

Data types for communicating between the SAT binary decoder and
Lean metaprogram that builds proofs.
-/

@[expose] public section
namespace OAI.Tactic.SAT.Plan

/-- One format across the entire proof run. -/
structure Format where
  /-- 2–32 inclusive. -/
  literalBits : Nat
  /-- Positive repeats summing to 32: endpoint compressed bit i (little endian)
  expands into a run of repetitions[i] copies. -/
  repetitions : List Nat
deriving Inhabited

/-- A clause database. Represents `size` clauses, `rows` literal positions.
Arrays are packed vertically (bit k of lane i at offset k*length + i);
tuples from low bits to high, unused high bits ignored (send zero). -/
structure Block where
  size : Nat
  rows : Nat
  /-- `rows` lanes, one bit each. Marks start of each clause. -/
  starts : Nat
  /-- `size` lanes (lo, hi, goal). Compressed endpoints. -/
  desc : Nat
  /--
Lit has literalBits bits.
-/
  vals : Nat
deriving Inhabited

/-- Checker witness in the bundle's row order. -/
structure Witness where
  /-- Number of cells. -/
  n : Nat
  /-- Bit mask per target.
  Free slot choice: all seed literals global (require for goal-conflict target). -/
  free : Nat
  /-- Beneš control: forward permute from reason layout to mark layout. -/
  benes : List Nat
  /-- Segmentation mark layout: start of each target proof. -/
  marks : Nat
  /-- Segmentation reason layout: start of each source position. -/
  runs : Nat
  /-- Reason layout: has this reason already seen its event
  (pivot, or the alarm in case of conflict)? -/
  before : Nat
  /-- State after that position. -/
  after : Nat
  timeWidth : Nat
  /-- Timestamp in reason layout, vertically packed. -/
  time : Nat
deriving Inhabited

/-- Rule for deriving a bundle of clauses from another. -/
inductive Rule where
  /-- Monadic RUP proof. -/
  | derive (witness : Witness)
  /-- Straight copy. -/
  | copy
  /-- Prove a bundle of tautologies (two-literal clauses [l, flip l]).
  Requires empty sources bundle and no filter. -/
  | taut
deriving Inhabited

inductive Job where
  /-- One step of proof. -/
  | step
    (id : Nat)
    (sources targets : Array Nat)
    (filter? : Option Nat)
    (rule : Rule)
  /-- Check one block of interface tables against the exact database. -/
  | link
    (output : Bool)
    (id : Nat)
    (literalOffset : Nat)
    (blocks : Array Nat)
deriving Inhabited

inductive Request where
  /-- Declare global format parameters if present, and these blocks by ID. -/
  | data (format? : Option Format) (blocks : Array (Nat × Block))
  /-- Check these jobs. -/
  | verify (jobs : Array Job)
deriving Inhabited

end OAI.Tactic.SAT.Plan
