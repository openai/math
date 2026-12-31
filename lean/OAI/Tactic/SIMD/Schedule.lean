module

/-!
# Heuristic partitioner for kernel checker tasks

Given a DAG for the computation, partition into smaller jobs. We can export
a result from a job (at some estimated disk cost), or recompute it in a later
job. Each possible cut has two costs. Recomputing a value adds work for the kernel.
Exporting it records a literal on disk. A minimum cut seeks the least expensive
way to divide the job using both costs.

The partition determines the size of the generated terms. Each term is checked
by the kernel.
-/

namespace OAI.Tactic.SIMD.Schedule

public structure Node where
  /-- Strictly earlier node IDs. -/
  deps : Array Nat
  /-- Estimated checking cost. -/
  cost : Nat
  /-- Estimated disk cost of exporting this value from a checker task. -/
  disk : Nat
deriving Inhabited, Repr

/-!
### Low cut helper

FIFO push-relabel with global relabeling. Saturate the arcs from the
source and then forget that vertex (start with excesses). We only need a
cut, not a flow, so for a minimum cut we'd stop when no excess can
reach the sink. We cap the number of rounds; we don't require optimality.

Specifically: return the cut with the sink side `T` all vertices with a
residual path to the sink after our pushes (source excluded). All arcs
entering T, including any from the source, carry their full capacity net,
since they have zero forward residual capacity. So the cost of this cut
is the sum of final excesses in T. It cannot exceed the total capacity out
of the source.
-/

namespace Flow

abbrev sink := 0
abbrev source := 1

structure Graph where
  -- adjacency linked lists; paired arcs e and e ^^^ 1; index 0 for null
  first : Array Nat := #[0,0]
  excess : Array Nat := #[0,0]
  dst : Array Nat := #[0,0]
  chain : Array Nat := #[0,0]
  cap : Array Nat := #[0,0]

def Graph.vertex (g : Graph) : Nat × Graph :=
  (g.first.size, { g with first := g.first.push 0, excess := g.excess.push 0 })

def Graph.edge (g : Graph) (i j w : Nat) (back : Nat := 0) : Graph :=
  if i == j then g
  else if i == source then { g with excess := g.excess.modify j (·+w) }
  else if j == source then { g with excess := g.excess.modify i (·+back) }
  else
    let ⟨first, excess, dst, chain, cap⟩ := g
    let e := dst.size
    let chain := (chain.push first[i]!).push first[j]!
    ⟨(first.set! i e).set! j (e+1), excess, (dst.push j).push i,
      chain, (cap.push w).push back⟩

structure State where
  cap : Array Nat
  excess : Array Nat
deriving Inhabited

partial def distances (first dst chain : Array Nat) (s : State) :
    Array Nat × List Nat :=
  let n := first.size
  go ((Array.replicate n n).set! sink 0) [] #[sink] 0 0 0
where
  go (h : Array Nat) (work : List Nat) (queue : Array Nat) (k e d : Nat) :
      Array Nat × List Nat :=
    if e == 0 then
      if k == queue.size then (h, work)
      else
        let i := queue[k]!
        go h work queue (k+1) first[i]! (h[i]!+1)
    else
      let j := dst[e]!
      if h[j]! == first.size && s.cap[e ^^^ 1]! != 0 then
        let work := if s.excess[j]! != 0 then j :: work else work
        go (h.set! j d) work (queue.push j) k chain[e]! d
      else go h work queue k chain[e]! d

-- h : lower bounds on distances to sink (n means disconnected).
-- Queue holds non-sink vertices below n with positive excess (other
-- than the current i, if any). Re-enqueue at relabel. Current arc can
-- skip arcs already saturated/non-downhill at this height.
partial def run (first dst chain : Array Nat) (i budget : Nat) (queue rev : List Nat)
    (h arc cap excess : Array Nat) : State :=
  if budget == 0 then ⟨cap, excess⟩
  else if i == sink then
    match queue with
    | [] =>
      if rev.isEmpty then ⟨cap, excess⟩
      else run first dst chain sink budget rev.reverse [] h arc cap excess
    | j :: qs => run first dst chain j budget qs rev h arc cap excess
  else
    let b := budget-1
    let e := arc[i]!
    if e == 0 then
      let d := h[i]!+1
      let rev := if d < h.size then i :: rev else rev
      run first dst chain sink b queue rev (h.set! i d) (arc.set! i first[i]!) cap excess
    else
      let j := dst[e]!
      let w := cap[e]!
      if w == 0 || h[i]! ≤ h[j]! then
        run first dst chain i b queue rev h (arc.set! i chain[e]!) cap excess
      else
        let x := excess[i]!
        let y := excess[j]!
        let t := min x w
        let rev := if j != sink && y == 0 then j :: rev else rev
        let excess := (excess.set! i (x-t)).set! j (y+t)
        let cap := (cap.set! e (w-t)).modify (e ^^^ 1) (·+t)
        run first dst chain (if x == t then sink else i) b queue rev h arc cap excess

-- Reset heights and queue by a fresh BFS after enough local work.
partial def solve (first dst chain : Array Nat) (s : State) (rounds : Nat) : Array Bool :=
  let (h, work) := distances first dst chain s
  if rounds == 0 || work.isEmpty then h.map (· == first.size)
  else
    let budget := 3 * dst.size
    solve first dst chain (run first dst chain sink budget work [] h first s.cap s.excess) (rounds-1)

/-- Return source side. -/
def Graph.cut (g : Graph) : Array Bool :=
  solve g.first g.dst g.chain ⟨g.cap, g.excess⟩ 8

end Flow

/-!
### Split a DAG into two overlapping pieces

A subproblem asks for exports of certain nodes (roots). Nodes guaranteed
available at its start are not included. We split it into two subproblems,
left (earlier) then right (later). A node goes to the left, right, or both (duplication):

* A node on the left requires all its deps on the left.
* A node on the right can use a left-only node, but then that left-only
  node must be exported on the left (we make it a root).
* Charge for duplication and exports. Exports already required (roots)
  cost nothing here.
* We also ask that a prefix of our chosen layout go to the left (possibly
  also the right), and a suffix to the right only.

This is a min-cut. Two flags per node:

    L: on left
    X: on left *only*

A flag is a vertex, on source side for true. Implications cost an infinite
capacity arc. Require X → L. Require L of a user → L here. Pay duplication
cost on L → X. Finally pay export cost if X true here and at least one user's
X false; model by a paid arc feeding infinite arcs to all those flags
(or simplify, e.g. if one user already has X fixed false).
Prefix fixes L true, suffix fixes both false.

Can forbid duplication if it would cost at least as much as export: instead
make this node left-only and export it (inputs aren't needed on the right
for it anymore). Then X=L; identify the vertices.
-/

structure Request where
  id : Nat -- global node ID
  root : Bool
deriving Inhabited

/-- Items will be in *reverse* topological/layout order. -/
structure Item extends Request where
  cost : Nat
  dup : Nat -- current duplication price
  spill : Nat -- local export price (0 if root)
  users : List Nat -- earlier item indices
deriving Inhabited

structure Flags where
  l : Nat
  x : Nat
deriving Inhabited

structure Placement where
  left : Bool
  right : Bool
deriving Inhabited

def exportArc (g : Flow.Graph) (x cost inf : Nat) (targets : List Nat) : Flow.Graph :=
  match targets with
  | [] => g
  | [t] => g.edge x t cost
  | _ =>
    if targets.contains Flow.sink then g.edge x Flow.sink cost
    else
      let (v,g) := g.vertex
      targets.foldl (fun g t => g.edge v t inf) (g.edge x v cost)

def addItem (g : Flow.Graph) (flags : Array Flags) (a : Item) (head : Bool)
    (mult inf : Nat) : Flags × Flow.Graph := Id.run do
  let (l,g₀) := if head then (Flow.source,g) else g.vertex
  let mut g := g₀
  let mut targets := []
  for j in a.users do
    let f := flags[j]!
    if !head && f.l != Flow.sink then g := g.edge f.l l inf
    if f.x != Flow.source then targets := f.x :: targets
  let price := a.dup * mult
  if a.spill == 0 || targets.isEmpty then return (⟨l,l⟩, g)
  let (x,g₁) := if price < a.spill then
    let (x,g) := g.vertex
    (x, g.edge l x price inf)
  else (l,g)
  return (⟨l,x⟩, exportArc g₁ x a.spill inf targets)

def oneCut (items : Array Item) (total anchor mult : Nat) : Nat × Array Placement := Id.run do
  -- Our cut can't cost more than all capacity out of the source. L arcs
  -- never leave it (prefix closed under deps); X→L never leaves it.
  -- Paying duplication out of source would cost less than paying spill,
  -- or else we identified L and X. Per prefix node we thus have out of
  -- source at most its spill capacity (duplication OR export arc).
  let inf := items.foldl (fun t a => t+a.spill) 1
  let mut g : Flow.Graph := {}
  let mut fs : Array Flags := #[]
  let mut weight := 0
  let mut headCost := 0
  for a in items do
    let stop := weight+a.cost
    if weight < anchor && stop < total then
      fs := fs.push ⟨Flow.sink, Flow.sink⟩
    else
      let head := weight > 0 && total - stop < anchor
      if head then headCost := headCost + a.cost
      let (f,g₂) := addItem g fs a head mult inf
      g := g₂
      fs := fs.push f
    weight := stop
  let side := g.cut
  return (headCost, fs.map fun f => ⟨side[f.l]!, !side[f.x]!⟩)

/-- Here total cost is over budget but each item fits. Thus at least
two items have positive cost. An anchor of positive cost forces at least one
item onto each side of the cut. Increase the duplication penalty until enough cost
is left-only; eventually duplication would be disabled everywhere. Thus
in our recursive subproblems the total cost will strictly decrease. -/
partial def choose (items : Array Item) (total anchor : Nat) (mult : Nat := 1) :
    Array Placement := Id.run do
  let (headCost, p) := oneCut items total anchor mult
  let mut progress := 0
  for a in items, side in p do
    if !side.right then progress := progress+a.cost
  if 2*progress < headCost then return choose items total anchor (mult*4)
  return p

/-!
### Recursive partition
-/

structure Problem where
  nodes : Array Node
  budget : Nat
  weight : Nat
  wide : Bool

structure State where
  out : Array (Array Nat)
  /-- Duplication price. Zero marks already exported. -/
  price : Array Nat
  /-- Scratch, empty lists. -/
  inbox : Array (List Nat)
  /-- Total work plus weighted export size for the emitted groups. -/
  score : Nat
deriving Inhabited

/-- Prepare a subproblem for solving. Requests may include dead code
or nodes exported in earlier recursive calls; prune by reverse sweep. -/
def prepare (p : Problem) (s : State) (req : Array Request) :
    Nat × Array Item × State := Id.run do
  let ⟨out,price,scratch,score⟩ := s
  let mut inbox := scratch
  let mut items := #[]
  let mut total := 0
  for r in req do
    let dup := price[r.id]!
    let users := inbox[r.id]!
    if dup != 0 && (r.root || !users.isEmpty) then
      let node := p.nodes[r.id]!
      inbox := inbox.set! r.id []
      let index := items.size
      for j in node.deps do
        if price[j]! != 0 then inbox := inbox.modify j (index :: ·)
      let spill := if r.root then 0 else node.disk*p.weight
      total := total+node.cost
      items := items.push { toRequest := r, cost := node.cost, dup, spill, users }
  return (total, items, { out, price, inbox, score })

def emitGroup (p : Problem) (s : State) (items : Array Item) (total : Nat) : State := Id.run do
  let ⟨out,prices,inbox,score⟩ := s
  let mut price := prices
  let mut exports := #[]
  let mut score := score + total
  for a in items do
    if a.root then
      price := price.set! a.id 0
      exports := exports.push a.id
      score := score + p.weight * p.nodes[a.id]!.disk
  return { out := if exports.isEmpty then out else out.push exports.reverse, price, inbox, score }

def divide (p : Problem) (s : State) (items : Array Item) (total : Nat) :
    State × Array Request × Array Request := Id.run do
  -- Use a wider window of possible cuts for the second trial.
  let anchor := if p.wide then (total + 7) / 8 else (3 * total + 9) / 10
  -- When one child nearly fits, there may be a cheap cut near an end.
  let placement := choose items total (min anchor (total - p.budget))
  let ⟨out,prices,inbox,score⟩ := s
  let mut price := prices
  let mut left := #[]
  let mut right := #[]
  for a in items, side in placement do
    if side.right then right := right.push a.toRequest
    if side.left then
      let mustSave := a.root || (!side.right && a.users.any (placement[·]!.right))
      left := left.push ⟨a.id,mustSave⟩
      if side.right then
        -- Don't lose sight of duplication costs for this node if it keeps
        -- getting duplicated. This also limits blowup of total solver work:
        -- only logarithmically many duplications per node overall before
        -- the price exceeds the export cost.
        price := price.set! a.id (a.dup + (a.dup+3)/4)
  return ({ out, price, inbox, score }, left, right)

/--
Input invariant: Requests are given once each in reverse layout order.
They include all nodes reachable from requested roots stopping before already
exported nodes. The left subproblem has this property since its side is
closed under dependencies. In the right subproblem we need not include
dependencies that are left-only: for these we requested export on the left.
There may also have been additional exports; good (we may get to prune some
duplicate computation).
-/
partial def partition (p : Problem) (s : State) (req : Array Request) : State :=
  let (total, items, s) := prepare p s req
  if total ≤ p.budget then emitGroup p s items total
  else
    let (s, left, right) := divide p s items total
    partition p (partition p s left) right

/-!
### Entry point

Just DFS for layout. This often keeps similar row ranges of related columns
together; for instance, in independent chunkwise computations feeding a
single output column. Of course it can do worse with more sharing.
-/

inductive Task where
| visit (id : Nat)
| place (id : Nat)

partial def layout (nodes : Array Node) (root seen : Array Bool) (out : List Request)
    (stack : List Task) : List Request :=
  match stack with
  | [] => out
  | .place i :: todo => layout nodes root seen (⟨i,root[i]!⟩::out) todo
  | .visit i :: todo =>
    if seen[i]! then layout nodes root seen out todo
    else
      let more := nodes[i]!.deps.foldr (fun j => (.visit j :: ·)) (.place i :: todo)
      layout nodes root (seen.set! i true) out more

/-- Partition a topologically ordered DAG for use by the proof generator.

Output a sequence of groups, each specified by the nodes it *exports*.
The group checks these nodes and any needed dependencies, with exports of
previous groups already available. We want:

* exports disjoint, including all requested roots
* cost sum per group ≤ budget (budget raised to fit any one reachable node)

Among such schedules we prefer smaller total cost (counting repetitions)
plus `factor` times total disk of exported nodes. Use 0 to
forbid duplication (still care about the disk cost).
-/
public def solve (nodes : Array Node) (roots : Array Nat) (budget factor : Nat) :
    Array (Array Nat) := Id.run do
  if roots.isEmpty then return #[]
  let unseen := Array.replicate nodes.size false
  let root := roots.foldl (fun a i => a.set! i true) unseen
  let requests (order : Array Nat) :=
    let stack := order.foldr (fun i => (Task.visit i :: ·)) []
    (layout nodes root unseen [] stack).toArray
  let req := requests roots
  let budget := req.foldl (fun b r => max b nodes[r.id]!.cost) budget
  let price := nodes.map fun n => max 1 (if factor == 0 then n.disk else n.cost)
  let inbox := Array.replicate nodes.size []
  let plan (rs : Array Request) (wide : Bool) :=
    let s := partition ⟨nodes, budget, max 1 factor, wide⟩ ⟨#[], price, inbox, 0⟩ rs
    (s.score, s.out)
  let cheaper (a b : Nat × Array (Array Nat)) := if b.1 < a.1 then b else a
  let best := plan req false
  if best.2.size ≤ 1 then return best.2
  let forward := cheaper best (plan req true)
  -- Visiting the roots in reverse order changes where shared dependencies
  -- occur in the layout, giving a different set of available cuts.
  let rev := requests roots.reverse
  let backward := cheaper (plan rev false) (plan rev true)
  return (cheaper forward backward).2

end OAI.Tactic.SIMD.Schedule
