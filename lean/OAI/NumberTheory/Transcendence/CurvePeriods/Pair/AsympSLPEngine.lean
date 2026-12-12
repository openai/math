module

public meta import OAI.NumberTheory.Transcendence.Arith.Scl.Simplex

/-!
# A small SAT + linear arithmetic engine

For the scale inference tactic. This module is just search. Input:

* propositional clauses;
* integer linear constraints over rational variables, each gated on a
  literal.

The search is basically CDCL keeping an LP alongside, doing some LP-based
propagation by learned clauses on LP conflict. For decisions, use an LP model
and find something violated: there's no need to make arbitrary decisions on
unconstrained Boolean variables.

The output we want is a conflict (which a different part of the tactic will
turn into a proof). The conflict log uses only

* input clauses,
* positive combinations certifying LP infeasibility (this yields a clause on
  the gating literals),
* resolution.

We expect small problems and mostly short clauses; in particular no watched
literals or sophisticated heuristics for activity tracking.
-/

public meta section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra.SLP.Engine

open Lean OAI.NumberTheory.Transcendence.Arith.Scl

/-- Positive literals even, negative odd. -/
abbrev Lit := Nat

def pos (l : Lit) : Bool := l &&& 1 == 0
def neg (l : Lit) : Lit := l ^^^ 1

structure Row where
  gate : Lit
  rel : Rel
  form : Simplex.Form
  deriving Inhabited

/-- Clause represented as a list of literals that can't all hold. -/
abbrev Forbid := List Lit

structure Problem where
  /-- Number of literals -/
  size : Nat
  /-- Number of LP variables -/
  vars : Nat
  /-- Clauses, each already de-duplicated -/
  clauses : Array Forbid
  rows : Array Row

abbrev Idx := Nat

inductive Log where
  | input (idx : Nat)
  | lp (cert : List (Nat × Int))
  | learn (conflict : Idx) (derive : List (Lit × Idx))
  deriving Inhabited

structure Clause where
  lits : Forbid
  log : Log
  deriving Inhabited

structure Budget where
  steps : Nat
  pivots : Nat

structure Stats where
  steps : Nat := 0
  conflicts : Nat := 0
  pivots : Nat := 0
  deriving Repr

inductive Result where
  | exhausted
  | model (table : Simplex.Table)
  | conflict (clauses : Array Clause) (idx : Idx)

/-! ## Search state -/

private structure Trail where
  assigned : Array Lit
  /-- Trail position+1 of true literals (0 otherwise) -/
  atPos : Array Nat
  reason : Array (Option Idx)
  level : Array Nat
  currLevel : Nat
  /-- Index of next literal to do propositional propagation -/
  next : Nat := 0

private structure LP where
  /-- Next literal to activate its constraints -/
  next : Nat := 0
  table : Simplex.Table
  added : Array Nat := #[]

private structure State where
  trail : Trail
  lp : LP
  parents : Array LP
  clauses : Array Clause
  occurrence : Array (List Idx)
  stats : Stats := {}

private structure Input where
  problem : Problem
  budget : Budget
  gated : Array (List Nat)

private def add (c : Clause) (s : State) : Idx × State :=
  let i := s.clauses.size
  (i, {s with
    occurrence := c.lits.foldl (fun a l => a.modify l (i :: ·)) s.occurrence
    clauses := s.clauses.push c})

/-! ## Trail assignment and propagation -/

private def Trail.assign (t : Trail) (l : Lit) (why : Option Idx) : Trail :=
  {t with
   atPos := t.atPos.set! l (t.assigned.size+1)
   assigned := t.assigned.push l
   reason := t.reason.push why
   level := t.level.push t.currLevel}

private inductive Status where
  | skip | unit (l : Lit) | conflict

private def status (atPos : Array Nat) : Forbid → Status :=
  go none
where
  go (missing : Option Lit) : Forbid → Status
  | [] => if let some l := missing then .unit (neg l) else .conflict
  | l::ls =>
    if atPos[l]! != 0 then go missing ls
    else if missing.isSome || atPos[neg l]! != 0 then .skip
    else go (some l) ls

private def propagate (clauses : Array Clause) (occ : Array (List Idx)) (t : Trail) :
    Option Idx × Trail := Id.run do
  let mut t := t
  while t.next < t.assigned.size do
    let l := t.assigned[t.next]!
    t := {t with next := t.next+1}
    for i in occ[l]! do
      match status t.atPos clauses[i]!.lits with
      | .skip => continue
      | .conflict => return (some i, t)
      | .unit l' => t := t.assign l' (some i)
  return (none, t)

private def init (p : Problem) (b : Budget) : Input × Option Idx × State := Id.run do
  let gated := p.rows.foldr (fun row (i,a) =>
      (i-1, a.modify row.gate ((i-1) :: ·)))
    (p.rows.size, Array.replicate p.size [])
  let input : Input := ⟨p, b, gated.2⟩
  let clauses := p.clauses.mapIdx fun i lits => {lits, log := .input i}
  let mut occ := Array.replicate p.size []
  for lits in p.clauses, i in [:p.clauses.size] do
    for l in lits do occ := occ.modify l (i :: ·)
  let mut trail : Trail := ⟨#[], Array.replicate p.size 0, #[], #[], 0, 0⟩
  let mut conflict := none
  for lits in p.clauses, i in [:p.clauses.size] do
    match status trail.atPos lits with
    | .skip => continue
    | .unit l => trail := trail.assign l (some i)
    | .conflict =>
      conflict := some i
      break
  return (input, conflict, {
    trail, clauses, occurrence := occ.map List.reverse, parents := #[]
    lp := {table := Simplex.init p.vars} })

private def decideLit (s : State) (l : Lit) : State :=
  {s with
    parents := s.parents.push s.lp
    trail := {s.trail with currLevel := s.trail.currLevel + 1}.assign l none}

private def Trail.back (t : Trail) (k : Nat) : Trail := Id.run do
  let mut t := t
  while !t.assigned.isEmpty && t.level.back! > k do
    t := {t with
      atPos := t.atPos.set! t.assigned.back! 0
      assigned := t.assigned.pop
      level := t.level.pop
      reason := t.reason.pop}
  return {t with currLevel := k, next := t.assigned.size}

private def backjump (s : State) (k : Nat) (l : Lit) (i : Idx) : State :=
  let lp := if let some lp := s.parents[k]? then lp else s.lp
  {s with lp, parents := s.parents.shrink k, trail := (s.trail.back k).assign l (some i)}

/-! ## Conflict analysis and learning

Resolve out the latest propagations until there's a unique latest-level
literal remaining, or, in the root case, until none remain.
-/

private def bitIndices (mask : Nat) : List Nat := Id.run do
  let mut m := mask
  let mut acc := []
  while m != 0 do
    let i := m.log2
    m := m ^^^ (1 <<< i)
    acc := i :: acc
  return acc

private structure Resolution where
  lits : Forbid
  derive : List (Lit × Idx)
  jump : Option (Nat × Lit)

private def resolve (t : Trail) (clauses : Array Clause) (conflict : Idx) :
    Resolution := Id.run do
  -- bitset of trail indices in current resolvent
  let insert (m : Nat) (l : Lit) := m ||| (1 <<< (t.atPos[l]! - 1))
  let mut m := clauses[conflict]!.lits.foldl insert 0
  let mut derive := []
  while m != 0 do
    let i := m.log2
    let l := t.assigned[i]!
    m := m ^^^ (1 <<< i)
    let level := if m == 0 then 0 else t.level[m.log2]!
    if level < t.level[i]! then
      return ⟨l :: (bitIndices m).map (t.assigned[·]!), derive, some (level, neg l)⟩
    let reason := t.reason[i]!.get!
    derive := (l, reason) :: derive
    m := clauses[reason]!.lits.foldl (fun acc k => if k == neg l then acc else insert acc k) m
  return ⟨[], derive, none⟩

private def learn (s : State) (i : Idx) : Option Idx × State :=
  let s := {s with stats := {s.stats with conflicts := s.stats.conflicts+1}}
  let r := resolve s.trail s.clauses i
  let (j,s) := if r.derive.isEmpty then (i,s)
    else add ⟨r.lits, .learn i r.derive⟩ s
  if let some (level, l) := r.jump then (none, backjump s level l j)
  else (some j, s)

/-! ## Theory -/

private def activate (ip : Input) (trail : Array Lit) (lp : LP) : LP := Id.run do
  let mut lp := lp
  for i in [lp.next:trail.size] do
    for j in ip.gated[trail[i]!]! do
      let row := ip.problem.rows[j]!
      lp := {lp with added := lp.added.push j, table := lp.table.push row.rel row.form}
  return {lp with next := trail.size}

private def lpConflict (ip : Input) (added : Array Nat) (cert : Simplex.Table.Cert) : Clause :=
  let cert := cert.map fun (i,k) => (added[i-ip.problem.vars]!, k)
  ⟨(cert.map fun (i,_) => ip.problem.rows[i]!.gate).eraseDups, .lp cert⟩

private def holds (table : Simplex.Table) (r : Row) : Bool :=
  match r.rel with
  | .le => table.holds r.form false
  | .lt => table.holds r.form true
  | .eq => Simplex.Table.eval table.rows false r.form == 0

/-- Try extending the trail using an LP solution. For an unassigned variable,
one or both literals may be incompatible with the LP solution. Prefer the
negative literal when possible (in our application, this picks equality rather
than disequality if the LP indicates equality).

Look for an input clause that is not satisfied on this candidate partial
assignment. If there is none we stop; for simplicity we don't insist on a
*total* assignment. By "satisfied" we mean some literal in the forbidden
list has been set to false.

That is, this solver is an opportunistic refutation engine, not necessarily
complete even for purely abstract problems on the input interface.
-/
private def pick (ip : Input) (atPos : Array Nat) (table : Simplex.Table) : Option Lit :=
  Id.run do
    let mut cache := Array.replicate (ip.problem.size / 2) (0:Nat)
      -- 0 unseen, 1 positive, 2 negative, 3 cannot assign
    for clause in ip.problem.clauses do
      -- shortcut clauses satisfied propositionally
      if clause.any (fun l => atPos[neg l]! != 0) then continue
      let mut choice := none
      for l in clause do
        if atPos[l]! != 0 then continue
        let i := l / 2
        let mut v := cache[i]!
        if v == 0 then
          v := if valid (2*i+1) then 2 else if valid (2*i) then 1 else 3
          cache := cache.set! i v
        if v == (if pos l then 2 else 1) then
          choice := none
          break
        if choice.isNone then choice := some (neg l)
      if choice.isSome then return choice
    return none
where
  valid (l : Lit) := ip.gated[l]!.all (fun i => holds table ip.problem.rows[i]!)

/-! ## The loop -/

private inductive Move where
  | exhausted
  | conflict (i : Idx)
  | decide (l : Lit)
  | model

private partial def repair (table : Simplex.Table) (budget : Nat) : CoreM Simplex.Table.Result := do
  match table.repairCore (min budget 64) with
  | .exhausted t =>
    if budget > 64 then
      Core.checkSystem "scale simplex"
      repair t (budget - 64)
    else return .exhausted t
  | r => return r

private def step (ip : Input) (s : State) : CoreM (Move × State) := do
  let (conflict, trail) := propagate s.clauses s.occurrence s.trail
  let s := {s with trail, stats := {s.stats with steps := s.stats.steps+1}}
  if let some i := conflict then return (.conflict i, s)
  let lp := activate ip trail.assigned s.lp
  let parentWork := s.stats.pivots - lp.table.pivots
  let k := ip.budget.pivots - s.stats.pivots
  match ← repair lp.table k with
  | .exhausted t =>
    return (.exhausted, {s with stats := {s.stats with pivots := parentWork+t.pivots}})
  | .conflict cert pv =>
    let (i,s') := add (lpConflict ip lp.added cert)
      {s with stats := {s.stats with pivots := parentWork+pv}}
    return (.conflict i, s')
  | .ok t =>
    let move := if let some l := pick ip trail.atPos t then Move.decide l else Move.model
    return (move, {s with lp := {lp with table := t},
                          stats := {s.stats with pivots := parentWork+t.pivots}})

private def analyze (i : Idx) (s : State) : Except (Result × Stats) State :=
  let (fin,s) := learn s i
  if let some j := fin then .error (.conflict s.clauses j, s.stats)
  else .ok s

def run (p : Problem) (b : Budget) : CoreM (Result × Stats) := do
  if p.vars > 4096 || p.rows.size > 50000 then return (.exhausted, {})
  let (ip, immediate, s) := init p b
  let mut s := s
  if let some i := immediate then
    match analyze i s with
    | .error r => return r
    | .ok s' => s := s'
  for _ in [:b.steps] do
    Core.checkSystem "scale inference solver"
    match ← step ip s with
    | (.exhausted,s') => return (.exhausted, s'.stats)
    | (.model,s') => return (.model s'.lp.table, s'.stats)
    | (.decide l,s') => s := decideLit s' l
    | (.conflict i,s') =>
      match analyze i s' with
      | .error r => return r
      | .ok s' => s := s'
  return (.exhausted, s.stats)

end OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra.SLP.Engine
