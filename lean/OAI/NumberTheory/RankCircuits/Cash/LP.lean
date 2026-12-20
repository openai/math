module

public meta import OAI.NumberTheory.RankCircuits.Cash.Build

/-!
Incremental sparse simplex for linear inequalities between polynomials (treated as
linear forms in moments). We also do objective minimization for probing/implied-sign
propagation.

Maintain a basis of constraints held tight, completed to full rank by "free" moments
fixed at 0, and store its sparse inverse both by row and by column. (We don't maintain
the full tableau.) Homogeneity: strict constraints get lower bound 1.
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.Cash

open Lean Proof

abbrev Work := StateT Nat CoreM

/-- Coarse-grained effort cap to give up on difficult goals. -/
def spend (n : Nat) : Work Unit := do
  let k ← get
  if k < n then throwError "cash: effort exhausted. Try 'only' or adjust '(effort := ...)'."
  set (k-n)
  Core.checkSystem "cash search"

namespace LP

/-- Moment and corresponding slot. A slot holds the moment if free,
otherwise a tight constraint. -/
structure Cell where
  /-- Value of moment. -/
  y : Rat
  /-- Column of constraint matrix. -/
  inc : Vec
  /-- Row of basis inverse: express moment via slots. -/
  row : Vec
  /-- Which constraint, or none if free. -/
  con : Option Nat
  /-- Column of basis inverse: change in moments per change of slot. -/
  col : Vec
deriving Inhabited

structure State where
  facts : PersistentArray Fact := {}
  cells : PersistentHashMap Nat Cell := {}
  /-- Current values, slack relative to targets. -/
  slacks : PersistentArray Rat := {}
  /-- Bitset of violated constraint indices. -/
  bad : Nat := 0
  pivots : Nat := 0
deriving Inhabited

@[inline] def size (s : State) := s.facts.size

def cell (s : State) (k : Nat) : Cell :=
  if let some c := s.cells.find? k then c else
    let v := Vec.var k
    ⟨0, 0, v, none, v⟩

@[inline] def update (k : Nat) (f : Cell → Cell) (s : State) : State :=
  let c := f (cell s k)
  {s with cells := s.cells.insert k c}

@[inline] def fact (s : State) (i : Nat) := s.facts[i]!
@[inline] def slack (s : State) (i : Nat) := s.slacks[i]!

def eval (s : State) (p : Vec) : Rat :=
  p.fold (fun t k a => t + a * (cell s k).y) 0

@[inline] def violation (f : Fact) (r : Rat) : Bool :=
  r < 0 || (f.kind == .eq && r != 0)

def push (s : State) (f : Fact) : State :=
  let i := size s
  let v := eval s f.p
  let r := if f.kind == .gt then v - 1 else v
  let s := {s with
    facts := s.facts.push f
    slacks := s.slacks.push r
    bad := if violation f r then s.bad ||| (1 <<< i) else s.bad}
  f.p.fold (fun s k a =>
    update k (fun c => { c with inc := c.inc + Vec.one i a }) s) s

/-- Dot product in a sparse module. -/
@[specialize] def combine (p : Vec) (get : Nat → Vec) : Vec :=
  match p with
  | .zero => 0
  | .one k a => Vec.scale a (get k)
  | .fork _ _ _ _ x y => combine x get + combine y get

@[specialize] def meet (s : State) (p : Vec) (f : Cell → Vec) : Work Vec := do
  let g := fun k => f (cell s k)
  spend (2+p.size+p.fold (fun n k _ => n + (g k).size) 0)
  return combine p g

def row (s : State) (p : Vec) := meet s p Cell.row

def incidences (s : State) (p : Vec) := meet s p Cell.inc

def changeSlack (s : State) (i : Nat) (r : Rat) : State :=
  let r := slack s i + r
  let toggle := violation (fact s i) r != s.bad.testBit i
  {s with slacks := s.slacks.set i r, bad := if toggle then s.bad ^^^ (1 <<< i) else s.bad}

/--
Move in slot k (inverse basis column v) and pivot constraint i into that slot.
r is row i expressed in slots, a = r[k], dv are the incidences on v.
-/
def pivot (s : State) (k : Nat) (v : Vec) (i : Nat) (r : Vec) (a : Rat)
    (dv : Vec) : Work State := do
  spend (2+dv.size+2*r.size*v.size)
  let dist := -slack s i / a
  let s := if dist == 0 then s else
    dv.fold (fun s j b => changeSlack s j (dist*b)) s
  -- Rank-one update to inverse basis: add v (eₖ - r) / a
  let w := Vec.scale (-a.inv) (r + Vec.one k (-1))
  let s := v.fold (fun s j b =>
    update j (fun c => { c with y := c.y + dist*b, row := c.row + Vec.scale b w }) s) s
  let s := w.fold (fun s j b =>
    update j (fun c => { c with col := c.col + Vec.scale b v }) s) s
  let s := update k (fun c => { c with con := some i }) s
  return {s with pivots := s.pivots + 1}

/--
Pick a slot in which we can move (while preserving all other tight
constraints of the basis) to increase/decrease given form, expressed
as a row on slots. Always prefer free; heuristics proxy the
column update cost via col/incident sparsity, with jitter. Revert to Bland order
for extended runs. Movement allows zero distance for primal ratio test.
-/
def pick (s : State) (r : Vec) (decrease bland : Bool) : Option (Nat × Rat) :=
  let best : Option ((Bool × Nat) × Nat × Rat) := r.fold (fun best k a =>
    let c := cell s k
    let eligible := match c.con with
      | none => true
      | some i => decide (a < 0) == decrease && (fact s i).kind != .eq
    if !eligible then best else
    let free := c.con.isNone
    let cost :=
      if !free && bland then c.con.getD 0
      else
        let jitter := ((mixHash (hash k) (hash s.pivots)).toNat >>> 40) + 1
        jitter * (1+c.col.size*c.col.size) * (1+c.inc.size)
    match best with
    | some ((f, n), _) =>
      if (if f == free then decide (n ≤ cost) else f) then best
      else some ((free, cost), k, a)
    | _ => some ((free, cost), k, a)) none
  best.map (·.2)

/-- Given a combination on slots, get certified combination of constraints
(where no free coefficient and inequality coefficients nonnegative). -/
def prove (s : State) (r : Vec) : Work Fact := do
  let g := fun k => fact s ((cell s k).con.getD 0)
  spend (r.fold (fun n k _ => n + (g k).p.size) 0)
  return Fact.combination g r

/--
Dual simplex to feasibility or conflict certificate. In conflict,
a violated row minus its combination via slots certifies contradiction:
one positively weighted strict summand must be present by violation.
-/
def repair (s : State) : Work (Except Cert State) := do
  let cap := s.pivots + 64 + size s
  let mut s := s
  while s.bad != 0 do
    Core.checkSystem "cash dual"
    let i := (Key.low s.bad).log2
    let f := fact s i
    let r ← row s f.p
    let decrease := decide (0 < slack s i)
    if let some (k, a) := pick s r decrease (cap < s.pivots) then
      let v := (cell s k).col
      s ← pivot s k v i r a (← incidences s v)
    else
      let proof ← if decrease then do pure ((f.scale (-1)).plus (← prove s r))
                  else do pure (f.plus (← prove s (-r)))
      return .error proof.absurd
  return .ok s

/-- Minimum ratio rule for movement in the given slot,
increasing or decreasing as specified. -/
def ratio (s : State) (dv : Vec) (decrease : Bool) :
    Option (Nat × Rat × Rat) :=
  dv.fold (fun best i a =>
    if decide (a > 0) != decrease && (fact s i).kind != .eq then best
    else
      let r := slack s i / (if decrease then a else -a)
      match best with
      | some (j, _, q) =>
        if r < q || (r == q && i < j) then some (i, a, r) else best
      | none => some (i, a, r)) none

/--
From feasible basis, try to get a tighter sign on p.
If full, prove p ≥ 0 or p > 0 (strongest) if it follows
from the linear system; `already` formation skips weak if already known.
Returns row for certification and resulting basis.
-/
def probe (s : State) (p : Vec) (full already : Bool) :
    Work (Option Vec × State) := do
  let cap := s.pivots + 64 + size s
  let mut s := s
  repeat
    let x := eval s p
    if x < 0 || (already && x == 0) then break
    let r ← row s p
    let some (k, c) := pick s r true (cap < s.pivots) | return (some r, s)
    if !full then break
    Core.checkSystem "cash primal"
    let v := (cell s k).col
    let dv ← incidences s v
    let some (i, a, _) := ratio s dv (decide (c > 0)) | break
    let rr ← row s (fact s i).p
    s ← pivot s k v i rr a dv
  return (none, s)
