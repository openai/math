module
public import OAI.Tactic.SIMD.LiteralPool
public import OAI.Tactic.SIMD.Backend.Report
public import OAI.Tactic.SIMD.Backend.Image
public meta import OAI.Tactic.SIMD.Backend.Cert
public import OAI.Tactic.SIMD.Auxiliary
public import OAI.Tactic.SIMD.Reify.VerticalNodes

public meta import OAI.Tactic.SIMD.Transpose

/-!
# Low-level DAG builder used by the backend

Normally each task computes a certified value. Dependencies are passed around in
the generator explicitly as `Ref`s (token index + value). This lets us
release potentially large data on the fly even while building up the DAG.
Each task has an evaluator so values can be rematerialized as needed,
after checkpoint placement.

Except: delivery tasks are planned later, see Dispatch.

To allow a streaming mode that doesn't store tasks, we also accumulate
stats on the fly.
-/

public meta section
namespace OAI.Tactic.SIMD.Backend

open Lean

namespace Build

def truth : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

structure Encoding where
  term : Expr
  cost : Nat
deriving Inhabited

/-- Specification and evaluation of a node. Proof reconstruction: apply
`step` to the dependencies, then to `truth` `checks` times. The result should
have type `Cert spec`, with value the output of `eval`.
-/
structure OpInfo where
  spec : Expr
  step : Expr
  checks : Nat := 0
  eval : Array Nat → Nat
  /-- If set, eval also works without arguments (to shorten rematerialization). -/
  cached : Bool := false
  cost : Reify.Cost := 0
  witnessBits : Nat := 0
  /-- Planar layout hint; 0 if none -/
  rows : Nat := 0
  saveBits : Nat
  /-- If provided, this expression can be used when checkpointing instead
  of storing the value; it should reduce to the same value.
  If provided, `eval #[]` should work too (for rematerialization). -/
  saved? : Option Encoding := none
deriving Inhabited

structure Job extends OpInfo where
  deps : Array Nat
  origin : Nat
deriving Inhabited

def OpInfo.stats (op : OpInfo) : Stats :=
  { tasks := 1, bits := op.cost.bits, overheadUs := 24 + op.cost.overheadUs,
    witnessBits := op.witnessBits }

structure Ref where
  id : Nat
  val : Nat
deriving Inhabited

structure Ctx where
  rows : Nat
  packetBits : Nat
  origin : Nat := 0
  streaming : Bool := false

/-- A column's type and meaning. -/
structure Desc where
  n : Nat
  w : Nat
  sem : Expr
deriving Inhabited, BEq, Hashable

structure Source extends Desc where
  rows : Nat
  ids : Array Nat
deriving BEq, Hashable

structure Pending where
  source : Source
  demands : Array (Nat × Array Nat)

structure State where
  /-- Gather jobs in this list are placeholders until the routing pass:
  only deps and origin are filled in. -/
  pending : Array Pending := #[]
  pool : LiteralPool := {}
  jobs : Array Job := #[]
  costs : Array Stats := #[]

abbrev M := ReaderT Ctx (StateT State (Except String))

def shareApps (e : Expr) : M Expr :=
  modifyGet fun s =>
    let (e,pool) := s.pool.shareApps e
    (e, { s with pool })

def issue (op : OpInfo) (deps : Array Nat) : M Nat := do
  let ctx ← read
  modifyGet fun s =>
    let i := s.jobs.size
    if ctx.streaming then
      (i, { s with costs := s.costs.modify ctx.origin (· + op.stats) })
    else
      (i, { s with jobs := s.jobs.push ⟨op, deps, ctx.origin⟩ })

def make (op : OpInfo) (deps : Array Ref := #[]) : M Ref := do
  return ⟨← issue op (deps.map (·.id)), op.eval (deps.map (·.val))⟩

def ticket (prop step : Expr) (deps : Array Ref := #[]) (checks : Nat := 0)
    (cost : Reify.Cost := 0) : M Ref :=
  make { spec := mkApp (mkConst ``Fact) prop, step, checks, cost
         eval := fun _ => 0, saveBits := 0, saved? := some ⟨mkRawNatLit 0, 0⟩ } deps

structure Target where
  len : Nat
  id : Nat

structure Outputs where
  goals : Array Nat  -- tickets
  sorted : Array Nat  -- tickets
  images : Array (Array Target)

/-- Result of a full (non-streaming) build. -/
structure Graph where
  rows : Nat
  numOrigins : Nat
  jobs : Array Job
  out : Outputs
  pool : LiteralPool

def Outputs.roots (out : Outputs) :=
  out.goals ++ out.sorted ++ (out.images.flatten.map (·.id))

def Graph.roots (g : Graph) := g.out.roots

/-- A certified block. The descriptor is implicit (usually shared across many). -/
structure Part extends Ref, Span where
  lanes : Thunk (Array Nat)

/-- A whole column. Typically chunked on the current grid (see `Ctx.rows`). -/
structure Series extends Desc where
  parts : Array Part
deriving Inhabited

instance : Inhabited Part := ⟨⟨default, ⟨0, 0⟩, default⟩⟩

def chunks {α : Type} (n : Nat) (f : Nat → Span → M α) : M (Array α) := do
  let rows := (← read).rows
  (Array.range ((n+rows-1)/rows)).mapM fun i =>
    let a := i * rows
    f i ⟨a, min rows (n-a)⟩

def call (nm : Name) (ns : Array Nat) (args : Array Expr := #[]) : Expr :=
  mkAppN (mkAppN (mkConst nm) (ns.map mkRawNatLit)) args

def span (s : Span) := call ``Span.mk #[s.start, s.len]

def delay (n w x : Nat) : Thunk (Array Nat) := ⟨fun _ => unpack n w x⟩

def Series.lanes (src : Series) : M (Array (Thunk (Array Nat))) := do
  if (← read).streaming then return src.parts.map fun x => delay x.len src.w x.val
  return src.parts.map (·.lanes)

/-- Make a block, applying the step to the dependencies, then checks. -/
def block (d : Desc) (s : Span) (step : Expr) (deps : Array Ref)
    (eval : Array Nat → Nat) (cost : Reify.Cost := 0) (checks : Nat := 0)
    (save : Option Encoding := none) : M Part := do
  let r ← make {
    spec := call ``Valid #[d.w] #[d.sem, span s], step, eval, checks, cost
    rows := s.len
    saved? := save, saveBits := if save.isSome then 0 else d.w*s.len
  } deps
  return ⟨r, s, delay s.len d.w r.val⟩

/-- Similar, when we know the row values (with no high garbage).
Cache the packed value to cut dependencies in rematerialization. -/
def rowsBlock (d : Desc) (s : Span) (step : Expr) (deps rows : Array Nat)
    (cost : Reify.Cost) (checks : Nat) : M Part := do
  let val := pack d.w rows
  let id ← issue {
    spec := call ``Valid #[d.w] #[d.sem, span s], step, checks, cost
    rows := s.len
    saveBits := d.w*s.len
    eval := fun _ => val
    cached := true
  } deps
  let lanes := if (← read).streaming then delay s.len d.w val else ⟨fun _ => rows⟩
  return ⟨⟨id,val⟩, s, lanes⟩

def pass (xs : Array Nat) := xs[0]!

end Build

end OAI.Tactic.SIMD.Backend
