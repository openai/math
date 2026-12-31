module
public import OAI.Tactic.SIMD.Backend.Program
public meta import Lean.Util.Trace

/-!
# Backend tuning and cost estimates

Enable `trace.OAI.Tactic.SIMD` to see row counts, memory estimates, and checkpoint sizes.
-/

public meta section
namespace OAI.Tactic.SIMD.Backend

open Lean

initialize registerTraceClass `OAI.Tactic.SIMD

structure Config where
  /-- Target number of rows per vector chunk.
  Backend may reduce this, e.g. depending on column widths. -/
  rows : Nat := 131072
  /-- Approx. budget per kernel declaration, in work units (see `Stats.work`).
  Try ~8 per byte of RAM for a single kernel thread, with safety margin.
  Not a hard limit! Also we may budget extra (~25%) for decoding spills.
  A single indivisible operation might already cost more. -/
  budget : Nat := 24_000_000_000
  /-- Weight of spill cost (raw disk bits to work units) in scheduler.
  Raise for fewer spills via more recomputations; 0 to forbid recomputations.
  Heuristic only, not necessarily monotone. -/
  factor : Nat := 160
  /-- Target upper limit for bits routed locally in a single routing operation. -/
  packetBits : Nat := 12 * 2^20
  /-- Allow per-node grid sizing (instead of uniform block size). For
  alignment, prefer powers of two for `rows`. -/
  localRows : Bool := false
  /-- Enable compression of spilled values if positive. Approximate
  weight for disk bits vs kernel decoding work. Try e.g. 500.
  Independent of this, the backend tries to deduplicate values
  (also against packed inputs and imports). Estimates in Report
  don't account for either of these. -/
  compress : Nat := 0
deriving Inhabited, Repr

/-- Rough estimates only. -/
structure Stats where
  /-- Low-level DAG nodes (e.g. one vectorized operation on one chunk). -/
  tasks : Nat := 0
  /-- Bit work (roughly cumulative bits in kernel intermediate results). -/
  bits : Nat := 0
  /-- Scalar overhead in microseconds. -/
  overheadUs : Nat := 0
  /-- Checkpoints. -/
  spills : Nat := 0
  /-- Checkpoint bits. -/
  spillBits : Nat := 0
  /-- Extra disk bits (e.g. routing witnesses). -/
  witnessBits : Nat := 0
deriving Inhabited, Repr

instance : Zero Stats := ⟨{}⟩
instance : Add Stats := ⟨fun x y =>
  ⟨x.tasks+y.tasks, x.bits+y.bits, x.overheadUs+y.overheadUs, x.spills+y.spills,
    x.spillBits+y.spillBits, x.witnessBits+y.witnessBits⟩⟩

/-- Unified work estimate (primarily to estimate memory in kernel from this check).
To ballpark kernel time, try dividing by ~10^10 for seconds.
-/
def Stats.work (s : Stats) := s.bits + s.overheadUs * 8192

/-- Disk estimate (bits) for proofs, not counting Program column semantics and
packed literal inputs themselves. -/
def Stats.disk (s : Stats) :=
  s.witnessBits + s.spillBits + s.tasks*1024 + s.spills*4096

instance : ToString Stats where
  toString s :=
    let mb b := (b + 4000000) / 8000000
    s!"{s.tasks} tasks, {s.bits/10^6} Mbits, {s.overheadUs/1000}ms; work {s.work/10^6}M; " ++
     s!"{s.spills} exports ({mb s.spillBits}MB), witness {mb s.witnessBits}MB, disk {mb s.disk}MB"

structure Report where
  /-- Smallest row grid (as in `Program.blockRows`). -/
  rows : Nat
  /-- One group per kernel declaration. -/
  groups : Array Stats
  /-- Stats attributed to Program nodes in order. This is *after* scheduling,
  e.g. dead code not included. -/
  nodes : Array Stats
deriving Inhabited, Repr

def Report.total (r : Report) := r.groups.foldl (·+·) 0

def Report.peak (r : Report) := r.groups.foldl (fun x g => max x g.work) 0

instance : ToString Report where
  toString r :=
    s!"{r.rows} rows; {r.groups.size} groups up to {r.peak/10^6}M; {r.total}"

end OAI.Tactic.SIMD.Backend
