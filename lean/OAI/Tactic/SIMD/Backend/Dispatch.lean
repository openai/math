module
public import OAI.Tactic.SIMD.Backend.Arithmetic
public import OAI.Tactic.SIMD.Backend.Packets
public meta import OAI.Tactic.SIMD.Backend.Packets
public import OAI.Tactic.SIMD.Vertical.Route.Meta
public meta import OAI.Tactic.SIMD.Backend.Engine

/-!
# Building columns: gather communication

The proof rules operate on bundles carrying an implicit invariant
(`Packets`). The send/join/route/slice jobs themselves prove nothing
about *which* rows got delivered, just packet validity. That’s enough:
the caller will check the tags at destination.

Important optimization: combine **all** demands from the same source
(chunks on one grid), even if a lookup result feeds into another lookup!
Simulate each lookup in order, initially just recording demands with
placeholder jobs. After pruning, expand each group into jobs for the whole
routing plan (see `Engine`). Still topological because the source jobs,
the only prerequisites, already precede every delivery.

In streaming estimator mode (no job IDs), plan locally per dispatch call.
-/

public meta section
namespace OAI.Tactic.SIMD.Backend

open Lean

namespace Build

private structure Mail where
  id : Nat
  len : Nat
deriving Inhabited

def Desc.packetWidth (d : Desc) := d.w + tagBits d.n

private def pkg (nm : Name) (d : Desc) (ns : Array Nat) :=
  mkAppN (call nm #[d.w,d.n] #[d.sem]) (ns.map mkRawNatLit)

private def mail (d : Desc) (n : Nat) (step : Expr) (deps : Array Nat)
    (eval : Array Nat → Nat) (cost : Reify.Cost) (checks := 0) (witnessBits := 0) : M Mail := do
  let r ← issue {
    spec := pkg ``Packets d #[n], step, eval, checks, cost, witnessBits
    rows := n
    saveBits := d.packetWidth*n
  } deps
  return ⟨r,n⟩

private def sendEval (w m a n : Nat) (xs : Array Nat) := attachTags w m a n xs[0]!

private def send (d : Desc) (x : Span) (id : Nat) : M Mail :=
  mail d x.len (pkg ``Bundle.send d #[x.len,x.start]) #[id]
    (sendEval d.w d.n x.start x.len)
    (indexCost x.len (tagBits d.n) + ⟨6*d.packetWidth*x.len, 25⟩) 1

private def routeEval (w m : Nat) (idx : Array Nat) (xs : Array Nat) :=
  Engine.route w m xs[0]! idx

private def portion (d : Desc) (x : Mail) (off n : Nat) : M Mail :=
  mail d n (pkg ``Bundle.slice d #[x.len,off,n]) #[x.id]
    (sliceEval d.packetWidth x.len off n) (sliceCost d.packetWidth x.len n) 1

private def route (d : Desc) (x : Mail) (idx : Array Nat) : M Mail := do
  let n := idx.size
  if let some off := Engine.span? x.len idx then
    if n == x.len then return x
    return ← portion d x off n
  let plan := Vertical.Route.plan x.len idx
  let step ←
    if (← read).streaming then pure default
    else pure (mkApp (pkg ``Bundle.route d #[x.len,n]) (← shareApps plan.expr))
  let (bits,overhead) := plan.cost d.packetWidth
  mail d n step #[x.id] (routeEval d.packetWidth x.len idx)
    ⟨bits + 3*d.packetWidth*n, overhead⟩ 0 plan.diskBits

private def pair (d : Desc) (x y : Mail) : M Mail :=
  mail d (x.len+y.len) (pkg ``Bundle.join d #[x.len,y.len]) #[x.id,y.id]
    (joinEval d.packetWidth x.len y.len) (joinCost d.packetWidth (x.len+y.len))

/-- Split [a,b) in two with row counts close to balanced (closest cut to midpoint). -/
private def halve (a b n : Nat) (size : Nat → Nat) : Nat × Nat := Id.run do
  let mut sum := size a
  for i in [a+1:b-1] do
    let next := sum + size i
    if sum + next ≥ n then return (i,sum)
    sum := next
  return (b-1,sum)

private partial def cutUp (d : Desc) (size : Nat → Nat) (a b : Nat) (x : Mail) :
    M (Array Mail) := do
  if a+1 == b then return #[x]
  let (i,k) := halve a b x.len size
  let xs ← cutUp d size a i (← portion d x 0 k)
  let ys ← cutUp d size i b (← portion d x k (x.len-k))
  return xs ++ ys

private partial def combine (d : Desc) (xs : Array Mail) (a b n : Nat) : M Mail := do
  if a+1 == b then return xs[a]!
  let (i,k) := halve a b n fun j => xs[j]!.len
  pair d (← combine d xs a i k) (← combine d xs i b (n-k))

/-- Route a group of demands from one source. -/
private def fulfill (src : Source) (req : Array (Array Nat)) : M (Array Mail) := do
  let d := src.toDesc
  let c ← read
  let cap := max 1 (min (2^20) (c.packetBits / (max 1 d.packetWidth)))
  let plan := Engine.plan d.n src.rows cap req
  let mut slots := Array.replicate plan.numTiles default
  for solution in plan.sources, i in [:src.ids.size] do
    if !solution.batches.isEmpty then
      let a := src.rows*i
      let mut source ← send d ⟨a,min src.rows (d.n-a)⟩ src.ids[i]!
      if let some idx := solution.thin? then source ← route d source idx
      for batch in solution.batches do
        let pivot ← route d source (batch.flatMap (·.idx))
        let cuts ← cutUp d (fun j => batch[j]!.idx.size) 0 batch.size pivot
        for x in cuts, tile in batch do
          slots := slots.set! tile.id x

  let parts ← plan.deliveries.mapM fun dest => do
    let xs := dest.ids.map (slots[·]!)
    let batch ← combine d xs 0 xs.size (xs.foldl (fun n x => n+x.len) 0)
    let bundle ← route d batch dest.idx
    cutUp d (dest.lengths[·]!) 0 dest.lengths.size bundle
  return parts.flatten

/-! ### Deferred routing -/

/-- Request a bundle per destination; source on grid,
request lengths at most grid size. -/
def dispatch (src : Series) (req : Array (Array Nat)) : M (Array Nat) := do
  let c ← read
  let d := src.toDesc
  let ids := src.parts.map (·.id)
  let source : Source := ⟨d,c.rows,ids⟩
  let mut demands := #[]
  let mut refs := #[]
  for r in Engine.dependencies d.n c.rows ids req do
    if r.deps.isEmpty then
      let n := r.idx.size
      let x ← mail d n (pkg ``Bundle.zero d #[n]) #[] (fun _ => 0) 0
      refs := refs.push x.id
    else
      let i ← if c.streaming then pure 0 else issue default r.deps
      refs := refs.push i
      demands := demands.push (i,r.idx)
  if !demands.isEmpty then
    if c.streaming then
      discard <| fulfill source (demands.map (·.2))
    else
      modify fun s => { s with pending := s.pending.push ⟨source,demands⟩ }
  return refs

private def active (jobs : Array Job) (roots : Array Nat) : Array Bool := Id.run do
  let mut live := Array.replicate jobs.size false
  for i in roots do live := live.set! i true
  for k in [:jobs.size] do
    let i := jobs.size-1-k
    if live[i]! then
      for d in jobs[i]!.deps do live := live.set! d true
  return live

/-- Place each group at its first active placeholder's index.
Each dependency, in fact each source block, comes before the
first demand. -/
private def arrange (pending : Array Pending) (live : Array Bool) :
    Array (Option Pending) := Id.run do
  let mut groups : Std.HashMap Source (List (Nat × Array Nat)) := {}
  for p in pending do
    groups := groups.alter p.source fun prev =>
      some (p.demands.foldl (fun a d => if live[d.1]! then d::a else a) (prev.getD []))
  let mut plan := Array.replicate live.size none
  for (source, demands) in groups do
    if !demands.isEmpty then
      let demands := demands.reverse.toArray
      plan := plan.set! demands[0]!.1 (some { source, demands })
  return plan

private def renameIds (mapping : Array Nat) (xs : Array Nat) : Array Nat :=
  xs.map (mapping[·]! - 1)

/-- Rebuild the live jobs with new IDs, substituting for placeholders. -/
private def rebuild (old : Array Job) (plan : Array (Option Pending)) (live : Array Bool) :
    M (Array Nat) := do
  let mut mapping := Array.replicate old.size 0
  for i in [:old.size] do
    if live[i]! && mapping[i]! == 0 then
      let job := old[i]!
      if let some p := plan[i]! then
        -- Blocks of the source that weren't live are unused by this group;
        -- their new IDs don't matter.
        let source := { p.source with ids := renameIds mapping p.source.ids }
        let result ← withReader (fun c => { c with origin := job.origin }) <|
          fulfill source (p.demands.map (·.2))
        for d in p.demands, x in result do
          mapping := mapping.set! d.1 (x.id+1)
      else
        let job := { job with deps := renameIds mapping job.deps }
        let id ← modifyGet fun s => (s.jobs.size, { s with jobs := s.jobs.push job })
        mapping := mapping.set! i (id+1)
  return mapping

/-- Resolve deferred demands. -/
def finish (out : Outputs) : M Outputs := do
  if (← get).pending.isEmpty then return out
  let (old,pending) ← modifyGet fun s =>
    ((s.jobs,s.pending), { pool := s.pool })
  let live := active old out.roots
  let mapping ← rebuild old (arrange pending live) live
  return {
    goals := renameIds mapping out.goals
    sorted := renameIds mapping out.sorted
    images := out.images.map (·.map fun t => {t with id := mapping[t.id]! - 1})
  }

end Build

end OAI.Tactic.SIMD.Backend
