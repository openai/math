module

public import OAI.Tactic.SIMD.Benes

/-!
Route planner for SIMD certificate generation.

Main strategy:
* First route sources into a *sorted multiset* (the sorted sequence of
  requested source indices), using stable compression/deposition and
  filling.
* Then permute into final order.
* For few runs, first route representatives, then expand the runs.

Some heuristics (slice to active span, fast constant-offset case).
-/

namespace OAI.Tactic.SIMD.Vertical.Route

public inductive Op where
  | zero (m n : Nat)
  | clean (n : Nat)
  | restrict (n s : Nat)
  | resize (m n : Nat)
  | down (n d : Nat)
  | up (n d : Nat)
  | compact (n d s : Nat)
  | expand (n d t : Nat)
  | runs (n t : Nat)
  | perm (n : Nat) (ctrl : List Nat)
  deriving Inhabited

public structure Plan where
  ops : List Op
  m : Nat
  n : Nat
  stripes : Nat
  deriving Inhabited

def depth2 (n : Nat) := if n ≤ 1 then 0 else (n-1).log2 + 1

namespace Planner

def resize (m n : Nat) : List Op :=
  if m == n then [] else [.resize m n]

def down (m d : Nat) : List Op :=
  if d == 0 then [] else [.down m d]

/-- Nonempty `idx`, no holes (entries ≥ m). -/
def dense (m : Nat) (idx : Array Nat) : List Op := Id.run do
  let n := idx.size
  let mut counts := Array.replicate m 0
  let mut perm := false
  let mut prev := 0
  let mut num := 0
  let mut lo := m
  let mut hi := 0
  for j in idx do
    let c := counts[j]!
    counts := counts.set! j (c+1)
    if c == 0 then
      num := num+1
      lo := min lo j
      hi := max hi (j+1)
    if j < prev then perm := true
    prev := j

  let sparse := hi-lo != num
  let repeatRows := num != n

  -- For injective requests needing permutation anyway, consider
  -- permuting directly (more wires, saves a compaction).
  if perm && sparse && !repeatRows && 8*m ≤ 9*n then
    let mut src := idx
    for j in [:m] do
      if counts[j]! == 0 then src := src.push j
    return [.perm m (benesCtrl src)] ++ resize m n

  -- Bring selected sources to front. Compact low bits of distances
  -- to move; depth chosen to cover relevant hole counts.
  let sel : List Op :=
    if !sparse then down m lo
    else
      let s := pack 1 (counts.map fun c => if c == 0 then 0 else 1)
      [.compact m (depth2 (hi-num+1)) s]
  let base := sel ++ resize m n
  if !perm && !repeatRows then return base
  if num == 1 then return base ++ [.runs n 1]

  -- Prefix sums assign intervals in sorted multiset.
  let mut starts := Array.emptyWithCapacity (if perm then m else 0)
  let mut pos := 0
  let mut mask := Array.replicate (if repeatRows then n else 0) 0
  for c in counts do
    if perm then starts := starts.push pos
    if c != 0 then
      if repeatRows then mask := mask.set! pos 1
      pos := pos+c
  let expansion :=
    if !repeatRows then base
    else base ++ [.expand n (depth2 (n-num+1)) (pack 1 mask)]

  if !perm then return expansion

  -- Permutation (stable to preserve locality where possible).
  let mut src := Array.emptyWithCapacity n
  for j in idx do
    let i := starts[j]!
    starts := starts.set! j (i+1)
    src := src.push i
  return expansion ++ [.perm n (benesCtrl src)]

def byRuns (m : Nat) (idx : Array Nat) : List Op := Id.run do
  let mut runs := 0
  let mut monotone := true
  let mut prev := 0
  for j in idx do
    if j < prev then monotone := false
    if j != prev || runs == 0 then runs := runs + 1
    prev := j
  let n := idx.size
  if monotone || 2*runs > n then return dense m idx
  let mut reps := Array.emptyWithCapacity runs
  let mut mask := Array.replicate n 0
  for i in [:n] do
    if i == 0 || idx[i]! != idx[i-1]! then
      reps := reps.push idx[i]!
      mask := mask.set! i 1
  return dense m reps ++ resize runs n ++ [.expand n (depth2 (n-runs+1)) (pack 1 mask)]

def main (m : Nat) (idx : Array Nat) : List Op := Id.run do
  let n := idx.size
  let some i₀ := idx.findIdx? (· < m) | return [.zero m n]
  let j₀ := idx[i₀]!
  let mut shift := true
  let mut lo := j₀
  let mut hi := j₀
  let mut holes := false
  for i in [:n] do
    let j := idx[i]!
    if j < m then
      if j + i₀ != j₀ + i then shift := false
      lo := min lo j
      hi := max hi j
    else holes := true

  let last : Op :=
    if holes then .restrict n (pack 1 (idx.map fun j => if j < m then 1 else 0))
    else .clean n

  if shift then
    -- A single offset suffices.
    if i₀ ≤ j₀ then return down m (j₀-i₀) ++ resize m n ++ [last]
    else return resize m n ++ [.up n (i₀-j₀), last]

  -- Slice source if helpful; fill holes so as not to add more runs.
  let trim := 2*(hi+1-lo) ≤ m
  if !trim && !holes then return byRuns m idx ++ [last]
  let d := if trim then lo else 0
  let k := if trim then hi+1-lo else m
  let mut idx' := Array.emptyWithCapacity n
  let mut j := j₀
  for r in idx do
    if r < m then j := r
    idx' := idx'.push (j-d)
  return down m d ++ resize m k ++ byRuns k idx' ++ [last]

end Planner

def Op.netSize : Op → Nat
  | .compact n .. | .expand n .. | .perm n .. => n
  | _ => 0

/-- Plan a route for gather by array of indices; out of bounds return zero.
Candidate used by proof generator; kernel checks the claims. The plan
aims to compute exact packed output (no high garbage). See
`OAI.Tactic.SIMD.Vertical.Route.Meta` for emitting the route. -/
public def plan (m : Nat) (idx : Array Nat) : Plan :=
  let ops := Planner.main m idx
  let n : Nat := ops.foldl (fun i op => max i op.netSize) 0
  let stripes := if n < 2048 then 1 else if n < 8192 then 2 else if n < 32768 then 4 else 8
  ⟨ops,m,idx.size,stripes⟩

def diskNat (x : Nat) : Nat :=
  1800 + x.log2

def Op.diskBits (op : Op) : Nat :=
  1800 + match op with
  | .restrict _ s | .compact _ _ s | .expand _ _ s | .runs _ s => diskNat s
  | .perm _ ctrl => (ctrl.map diskNat).sum
  | _ => 0

/-- Rough estimate for stored route expression (disk bits). -/
public def Plan.diskBits (p : Plan) : Nat :=
  (p.ops.map Op.diskBits).sum

def addCost (a b : Nat × Nat) := (a.1+b.1, a.2+b.2)

/-- Operation costs, including all stripes that might be nonzero. `w` their
total width, `b` width per stripe. Rough estimates account for memoization
of masks across stripes (in particular controls, splats). -/
def Op.cost (op : Op) (w b k : Nat) : Nat × Nat :=
  let split (m n : Nat) := w*(m+2*n)*(1+depth2 b) + 2*b*(m+n)
  let compact (n d : Nat) :=
    (n*(4*w + 4*b + 20 + 2*depth2 n)*d, (130+8*depth2 n+24*k)*d)
  let shift (n : Nat) := (n*(5*w+5*b), 125+25*k)
  let fill (n : Nat) := (n*(6*w+6*b), 125+25*k)
  match op with
  | .zero .. => (0, 10)
  | .clean n => (3*n*w, 20*k)
  | .down n .. | .up n .. | .restrict n .. => shift n
  | .resize m n => (split m n, 40*w)
  | .compact n d _ => compact n d
  | .expand n d _ => addCost (compact n d) (fill n)
  | .runs n _ => fill n
  | .perm n ctrl =>
    let both := 2 * ctrl.countP (· != 0)
    let planes := ctrl.length
    (18*n*planes + (6*w+4*b+3)*n*both, 80*planes + (70+24*k)*both)

public def Plan.cost (p : Plan) (w : Nat) : Nat × Nat :=
  let w := max w 1
  let b := (w+p.stripes-1)/p.stripes
  let k := (w+b-1)/b
  let w := k*b
  let extra :=
    if p.stripes == 1 then (0,0)
    else (w*(p.m+2*p.n)*(2+depth2 k), 40*p.stripes)
  p.ops.foldl (fun c op => addCost c (op.cost w b k)) extra

end OAI.Tactic.SIMD.Vertical.Route
