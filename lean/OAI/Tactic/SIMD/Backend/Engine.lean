module
public import OAI.Tactic.SIMD.Transpose
import Std.Data.HashMap.Basic

/-!
Gather helpers for SIMD certificate generation.

We have a table of m rows in source blocks, and requests (source row IDs)
for each destination block. Plan using local routes:

* Group tiny destinations, splitting deliveries later.
* Each destination draws on a tile for each source block it reads.
  A tile is just the distinct rows needed, in source order.
  (Thus often a tile, or batch, can be produced without a permutation.)
* At each source, route out batches of tiles and split.
* At each destination, assemble the needed tiles and do a final route.

To use the plan: within a source block, optionally thin to the
active rows. Each batch is one route (tile index arrays concatenated).
Within a destination, concatenate tiles then route by requested indices
(translated; out-of-bounds for zero).

As elsewhere: suggestions only; final proofs are kernel checked.
-/

namespace OAI.Tactic.SIMD.Backend.Engine

public structure Tile where
  id : Nat
  idx : Array Nat
deriving Inhabited

public structure Solution where
  thin? : Option (Array Nat)
  batches : Array (Array Tile)
deriving Inhabited

public structure Delivery where
  /-- Lengths if several requests grouped -/
  lengths : Array Nat
  ids : Array Nat
  idx : Array Nat
deriving Inhabited

public structure Plan where
  sources : Array Solution
  deliveries : Array Delivery
  numTiles : Nat
deriving Inhabited

/-- Consecutive batches, respecting a length cap.
Items longer than the cap go individually (caller handles limits). -/
def batches {α : Type _} (xs : Array α) (cap : Nat) (size : α → Nat) : Array (Array α) := Id.run do
  let mut ans := #[]
  let mut batch := #[]
  let mut n := 0
  for x in xs do
    let k := size x
    if n+k > cap && !batch.isEmpty then
      ans := ans.push batch
      batch := #[]
      n := 0
    batch := batch.push x
    n := n+k
  if !batch.isEmpty then ans := ans.push batch
  return ans

/-! ### Destination planning -/

structure DestGroup where
  lengths : Array Nat
  req : Array Nat
deriving Inhabited

def grouping (req : Array (Array Nat)) (cap : Nat) : Array DestGroup :=
  (batches req (min 65536 cap)
    (fun r => if r.size ≤ 4096 then r.size else cap)).map fun xs =>
      ⟨xs.map (·.size), if xs.size == 1 then xs[0]! else xs.flatten⟩

structure Chunk where
  block : Nat
  idx : Array Nat

/-- By inverting row uses, obtain sorted subsets needed
(per group, by source block). -/
def byGroup (m rows : Nat) (gs : Array DestGroup) : Array (Array Chunk) := Id.run do
  let mut uses := Array.replicate m ([] : List Nat)
  for d in [:gs.size] do
    for i in gs[d]!.req do
      if i < m then
        let v := uses[i]!
        if v.headD gs.size != d then uses := uses.set! i (d::v)
  let mut lists := Array.replicate gs.size #[]
  let mut buckets := Array.replicate gs.size #[]
  for b in [:(m+rows-1)/rows] do
    let mut touched := #[]
    let base := b*rows
    for i in [:min rows (m-base)] do
      for d in uses[base+i]! do
        if buckets[d]!.isEmpty then touched := touched.push d
        buckets := buckets.modify d (·.push i)
    for d in touched do
      let idx := buckets[d]!
      lists := lists.modify d (·.push ⟨b,idx⟩)
      buckets := buckets.set! d #[]
  return lists

structure Tiles where
  outgoing : Array (Array Tile)
  deliveries : Array Delivery
  num : Nat

deriving instance BEq, Hashable for Chunk

def tiles (m rows : Nat) (gs : Array DestGroup) : Tiles := Id.run do
  let mut outgoing := Array.replicate ((m+rows-1)/rows) #[]
  let mut deliveries := #[]
  let mut dict : Std.HashMap Chunk Nat := {}
  let mut pos := Array.replicate m 0
  for g in gs, chunks in byGroup m rows gs do
    let mut k := 0
    let mut ids := #[]
    for c in chunks do
      if let some id := dict[c]? then
        ids := ids.push id
      else
        let id := dict.size
        dict := dict.insert c id
        ids := ids.push id
        outgoing := outgoing.modify c.block (·.push ⟨id,c.idx⟩)
      let base := c.block*rows
      for i in c.idx do
        pos := pos.set! (base+i) k
        k := k+1
    let idx := g.req.map fun i => if i < m then pos[i]! else k
    deliveries := deliveries.push ⟨g.lengths,ids,idx⟩
  return ⟨outgoing,deliveries,dict.size⟩

/-! ### Source planning

Routing a batch can have a big fixed cost (scanning the source);
but over-batching could introduce expensive permutations.

Heuristic per source: group in destination order up to the length cap;
DP on a binary tree to decide where further splitting is preferable.
Also consider first thinning the source once for all its outputs.
-/

structure RangeInfo where
  lo : Nat
  hi : Nat
  rows : Nat
  sorted : Bool := true
deriving Inhabited

def span (t : Tile) : RangeInfo :=
  { lo := t.idx[0]!, hi := t.idx.back!, rows := t.idx.size }

def RangeInfo.plus (a b : RangeInfo) : RangeInfo :=
  ⟨min a.lo b.lo, max a.hi b.hi, a.rows+b.rows, a.sorted && b.sorted && a.hi < b.lo⟩

/-- Relative cost, charging for compaction if needed, and extra
for permutation and getting tiles out of batches. -/
def price (m : Nat) (s : RangeInfo) (count : Nat := 1) : Nat :=
  let hull := s.hi + 1 - s.lo
  let dense := s.sorted && hull == s.rows
  let thin :=
    if dense && hull == m then 0
    else 2*m + 8000 + (if dense then 0 else 10*hull + 40000)
  let perm := if s.sorted then 0 else 28*s.rows + 50000
  let split := 3*s.rows*count.log2 + 16000*(count-1)
  thin + perm + split

structure Choice where
  span : RangeInfo
  cost : Nat
  /-- Elements per batch -/
  lengths : Array Nat
deriving Inhabited

partial def choose (m : Nat) (ts : Array Tile) (a b : Nat) : Choice :=
  if b == a+1 then
    let s := span ts[a]!
    ⟨s,price m s,#[1]⟩
  else
    let mid := (a+b)/2
    let x := choose m ts a mid
    let y := choose m ts mid b
    let s := x.span.plus y.span
    let p := price m s (b-a)
    if p < x.cost + y.cost then ⟨s,p,#[b-a]⟩
    else ⟨s,x.cost+y.cost,x.lengths ++ y.lengths⟩

def split (m cap : Nat) (ts : Array Tile) : Nat × Array (Array Tile) := Id.run do
  let mut cost := 0
  let mut outs := #[]
  for batch in batches ts cap (·.idx.size) do
    let d := choose m batch 0 batch.size
    cost := cost + d.cost
    let mut a := 0
    for n in d.lengths do
      outs := outs.push (batch.extract a (a+n))
      a := a+n
  return (cost,outs)

def source (m cap : Nat) (ts : Array Tile) : Solution := Id.run do
  let (cost,outs) := split m cap ts
  let direct := ⟨none,outs⟩
  if outs.size ≤ 1 then return direct
  let mut pos := Array.replicate m m
  for t in ts do
    for i in t.idx do pos := pos.set! i 0
  let mut keep := #[]
  for i in [:m] do
    if pos[i]! != m then
      pos := pos.set! i keep.size
      keep := keep.push i
  if keep.size == m then return direct
  let ts' := ts.map fun t => {t with idx := t.idx.map (pos[·]!)}
  let (cost',outs') := split keep.size cap ts'
  if cost' + price m (span ⟨0,keep⟩) < cost then
    return ⟨some keep,outs'⟩
  return direct

/-- Plan routes. `m` rows in blocks of size `rows > 0` (last possibly
shorter); each request and source block size ≤ cap. Assumes at least
one request, each with some index in bounds. -/
public def plan (m rows cap : Nat) (req : Array (Array Nat)) : Plan :=
  let t := tiles m rows (grouping req cap)
  let sources := t.outgoing.mapIdx fun i => source (min rows (m-i*rows)) cap
  ⟨sources,t.deliveries,t.num⟩

/-! ### Simulation and other helpers -/

public structure Demand where
  idx : Array Nat
  deps : Array Nat

/-- Source dependency IDs; also normalize OOB indices. -/
public def dependencies (m rows : Nat) (ids : Array Nat) (req : Array (Array Nat)) :
    Array Demand := Id.run do
  let mut last := Array.replicate ids.size req.size
  let mut result := #[]
  for q in req do
    let mut deps := #[]
    let mut oob := false
    for i in q do
      if i < m then
        let b := i / rows
        if last[b]! != result.size then
          deps := deps.push ids[b]!
          last := last.set! b result.size
      else oob := true
    let idx := if oob then q.map (min m) else q
    result := result.push ⟨idx,deps⟩
  return result

public def lookup (m rows : Nat) (lanes : Array (Thunk (Array Nat)))
    (idx : Array Nat) : Array Nat :=
  idx.map fun i => if i < m then lanes[i/rows]!.get[i%rows]! else 0

public def truncate (k : Nat) (xs : Array Nat) : Array Nat :=
  let mask := (1 <<< k)-1
  xs.map (· &&& mask)

public def hits (keys idx : Array Nat) : Array Nat :=
  idx.map (keys[·]?.getD 0)

public def route (w m x : Nat) (idx : Array Nat) : Nat :=
  let a := unpack m w x
  pack w (idx.map fun i => a[i]?.getD 0)

/-- Fast path contiguous. -/
public def span? (m : Nat) (idx : Array Nat) : Option Nat := do
  let a ← idx[0]?
  if a+idx.size > m then return ← none
  for i in [1:idx.size] do if idx[i]! != a+i then return ← none
  return a

public def exactKeys (m : Nat) (idx : Array Nat) := idx.all (· < m)

partial def search (keys : Array Nat) (x lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := (lo+hi)/2
    if keys[mid]! < x then search keys x (mid+1) hi
    else search keys x lo mid
  else lo

public def ranks (keys query : Array Nat) :=
  query.map fun x => search keys x 0 keys.size

end OAI.Tactic.SIMD.Backend.Engine
