module
public import OAI.Tactic.SIMD.Backend.Compile
public import OAI.Tactic.SIMD.Backend.Emit

/-!
# SIMD proof backend

Verifies assertions on concrete data. Vectorized computation by kernel
reduction; metaprogram constructs proof terms, splitting into a DAG of
lemmas for larger computations.

Public entry points here in the `Program` namespace. See also:
* `Backend.Program`: input IR (high-level DAG)
* `Backend.Image`: extras (cross-job checkpoints)
* `Backend.Report`: tuning and rough cost estimates

Additional limits (some checked):
* Actual literals (including scalar literal parameters) must fit
  Lean compact object size limits; keep to ≤480Ki bits. Use
  `mkBigNat` or similar to form larger inputs.
* Widths, bit extraction offsets ≤ 2^20.
* Column lengths < 2^40.
* Each packed input node: length × max(1,width) ≤ 2^27.
  Split into chunks if needed (preferably aligned to the row block size).
* Keep widths much smaller for operations like multiplication and division.
* Expression depth and reduction depth should be manageable for kernel stack.
* Clients generating big inputs are responsible for job/file partitioning,
  disk+memory+time budgets, and setting adequate heartbeats.

Memory: expect to hold (among other things) the input, output, internal DAG,
and a frontier of live columns (program order); also row-level arrays for gathers.
With local grids enabled we may hold multiple variants of a live
column for its different consumers. Re-blocking costs (if needed)
are attributed to producers, as is dictionary construction for rank.
We may piggyback a lookup on an earlier rank on the same table (computing
the lookup results early; costs attributed to rank).

Gathers can share across the whole program; see Dispatch. Expect also to retain row-index arrays, cached rows on live columns,
and packed gather results. Early routing can increase the low-level
live frontier (during rematerialization).

The streaming estimator mode skips the full DAG and only needs gather scratch
data for one Program node at a time (no global sharing between gathers).
Cost estimates do not account for
decoding input values repeatedly across lemma boundaries.
-/

public meta section
namespace OAI.Tactic.SIMD.Backend

open Lean

namespace Program

/-- Grid (rows per chunk) for each node, in particular for Image
export. With local grids enabled, consumers can also ask their
arguments for other sizes; conversions built as needed.
-/
def nodeRowsMore (p : Program) (extras : Extras) (cfg : Config := {}) :
    Except String (Array Nat) := do
  return (← Build.grids (Build.override p extras) cfg).1

/-- Predict minimum grid (uniform unless local grids enabled). -/
def blockRowsMore (p : Program) (extras : Extras) (cfg : Config := {}) : Except String Nat := do
  return (← Build.grids (Build.override p extras) cfg).2

/-- Dry run (expression fields can be dummy). Also checks assertions
in the metaprogram. -/
def estimateMore (p : Program) (extras : Extras) (cfg : Config := {}) :
    Except String Report := do
  let g ← Build.compile p cfg extras
  return g.report (g.schedule cfg)

/-- Lower-memory dry run without scheduling: stats by Program node.
Gathers per-node (can overestimate, or be slow e.g. for many small lookups).
No spill cost; each internal node counted once even if its proof won't be
needed. Prunes dead code at Program node granularity only.
-/
def streamingMore (p : Program) (extras : Extras) (cfg : Config := {}) :
    Except String (Array Stats) :=
  Build.streaming p cfg extras

/-- Prove `Col.All n f` for each goal and `Col.Sorted n f` for each sortedness
request, where `n` is the column length and `f` is `node.sem`. Use the resulting
proof terms as theorem bodies in the calling module. They may refer to private lemmas.

Each returned `Piece.term` is a numeral constructed with `mkBigNat`, a compressed
expression recognized by `Compress.parse?`, or a term reused from the inputs.
To pass images to another module, enable `extras.wrapImages` and call in an
exporting context. Then each piece has a named value and the image facts have
their own public theorem. Any input terms reused here must also be public.

Auxiliary declarations use `Lean.addDecl`. Supply a declaration name generator
whose names are unique across modules.
-/
def proveMore (p : Program) (extras : Extras) (cfg : Config := {}) : CoreM Results := do
  let g ← ofExcept (Build.compile p cfg extras)
  let plan := g.schedule cfg
  trace[OAI.Tactic.SIMD] s!"SIMD: {g.report plan}"
  g.prove plan cfg extras.wrapImages

-- Simpler variants:

/-- Per-node grids (see `nodeRowsMore`). -/
def nodeRows (p : Program) (cfg : Config := {}) : Except String (Array Nat) :=
  p.nodeRowsMore {} cfg

/-- Predict minimum grid (uniform unless local grids enabled). -/
def blockRows (p : Program) (cfg : Config := {}) : Except String Nat :=
  p.blockRowsMore {} cfg

/-- Dry run. See `estimateMore`. -/
def estimate (p : Program) (cfg : Config := {}) (sorted : Array Nat := #[]) :
    Except String Report :=
  p.estimateMore { sorted } cfg

/-- Lower-memory dry run. See `streamingMore`. -/
def estimateStreaming (p : Program) (cfg : Config := {}) (sorted : Array Nat := #[]) :
    Except String (Array Stats) :=
  p.streamingMore { sorted } cfg

/-- Generate (proofs of goals, proofs of sortedness). See `proveMore`. -/
def proveWithSorted (p : Program) (sorted : Array Nat) (cfg : Config := {}) :
    CoreM (Array Expr × Array Expr) := do
  let r ← p.proveMore { sorted } cfg
  return (r.goals, r.sorted)

/-- Generate proofs of goals. See `proveMore`. -/
def prove (p : Program) (cfg : Config := {}) : CoreM (Array Expr) := do
  return (← p.proveWithSorted #[] cfg).1

end Program

end OAI.Tactic.SIMD.Backend
