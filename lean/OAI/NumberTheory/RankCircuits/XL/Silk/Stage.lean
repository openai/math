module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Grid

/-!
# Silk prover: SAT interface to ternary solver
-/

public section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

meta section
open Lean

inductive Var where
  | prop (type : Expr)
  | triple (t : Triple)
deriving Inhabited, BEq, Hashable

structure Lit where
  i : Nat
  pos : Bool
deriving Inhabited, BEq, Repr

def Lit.neg (l : Lit) : Lit := ⟨l.i,!l.pos⟩

/-- nogood: given proofs for the list of literals, derive False -/
structure Clause where
  body : Array Lit
  make : Array Expr → Expr
deriving Inhabited

structure Problem extends Space where
  g : Grid
  rules : Rules
  vars : Array Var
  clauses : Array Clause
deriving Inhabited

def Problem.typeOf (p : Problem) (i : Nat) : Expr :=
  match p.vars[i]! with
  | .prop t => t
  | .triple t => p.typeM t

inductive Reason where
  | explicit (pr : Expr)
  | unit (c : Clause)
  | theory (t : Triple)
deriving Inhabited

inductive Fact where
  | undecided
  | known (pos : Bool) (why : Reason)
deriving Inhabited

inductive Conflict where
  | clause (c : Clause)
  | theory (t : Triple) (i : Nat) -- t true but its variable i false
deriving Inhabited

abbrev Facts := Array Fact
abbrev Watch := Array (Nat × Triple)

inductive Check where
  | sat
  | unit (l : Lit) -- falsify this
  | pending
  | conflict
deriving Inhabited

@[inline] def Clause.check (c : Clause) (fs : Facts) : Check := Id.run do
  let mut missing := Check.conflict
  for l in c.body do
    match fs[l.i]! with
    | .known b _ =>
      if b != l.pos then return .sat
    | .undecided =>
      match missing with
      | .unit k =>
        if l != k then return .pending
      | _ => missing := .unit l
  return missing

/-- Body true in partial solution (all undecided assigned false)? Return
first undecided index to try setting true. -/
def Clause.choice (c : Clause) (fs : Facts) : Option Nat := Id.run do
  let mut result := none
  for l in c.body do
    match fs[l.i]! with
    | .known b _ => if b != l.pos then return none
    | .undecided =>
      if l.pos then return none
      if result.isNone then result := some l.i
  return result

structure Snapshot where
  rows : Array Nat
  /-- if nonempty, these inserted (with symmetry) since previous snapshot;
  otherwise a synchronous step (or initial) -/
  inserted : Watch := #[]
deriving Inhabited

structure Stage where
  facts : Facts
  pending : Array Clause
  trace : Array Snapshot
  watch : Watch
  seen : Array Nat
  seeds : Array Triple := #[]
deriving Inhabited

def Stage.initial (p : Problem) : Stage :=
  let watch := p.vars.zipIdx.filterMap fun
    | (.triple t, i) => some (i,t)
    | _ => none
  { facts := Array.replicate p.vars.size .undecided
    pending := p.clauses
    trace := #[{ rows := p.g.initial }]
    watch
    seen := Array.replicate p.g.n 0 }

inductive UnitResult where
  | ok (facts : Facts) (pending : Array Clause)
  | conflict (facts : Facts) (c : Clause)
deriving Inhabited

partial def units (fs : Facts) (cs : Array Clause) : UnitResult := Id.run do
  let mut fs := fs
  let mut pending := #[]
  let mut grew := false
  for c in cs do
    match c.check fs with
    | .unit l =>
      fs := fs.set! l.i (.known (!l.pos) (.unit c))
      grew := true
    | .sat => pure ()
    | .pending => pending := pending.push c
    | .conflict => return .conflict fs c
  if grew then return units fs pending
  return .ok fs pending

inductive Output where
  | stable (s : Stage)
  | conflict (s : Stage) (c : Conflict)
deriving Inhabited

/-- Import ternary implications and SAT-saturate, then export to ternary. -/
def unitRound (g : Grid) (dirty : Bool) (s : Stage) : Output := Id.run do
  let rows := s.trace.back!.rows
  let mut dirty := dirty
  let mut fs := s.facts
  for (i,t) in s.watch do
    if g.has rows t.a t.b t.c then
      match fs[i]! with
      | .known b _ =>
        if !b then return .conflict { s with facts := fs } (.theory t i)
      | .undecided =>
        fs := fs.set! i (.known true (.theory t))
        dirty := true
  if !dirty then return .stable s
  match units fs s.pending with
  | .conflict facts c => return .conflict { s with facts } (.clause c)
  | .ok facts pending =>
    let mut rows := rows
    let mut inserted := #[]
    let mut watch := #[]
    let mut seeds := s.seeds
    for w in s.watch do
      let (i,t) := w
      match facts[i]! with
      | .known true _ =>
        if !(g.has rows t.a t.b t.c) then
          rows := g.add rows t
          inserted := inserted.push w
          if t.a != 1 && t.b != 1 then seeds := seeds.push t
      | _ => watch := watch.push w
    let trace := if inserted.isEmpty then s.trace else s.trace.push { rows, inserted }
    return .stable { s with facts, pending, trace, watch, seeds }

partial def propagate (p : Problem) (s : Stage) (dirty := true) : CoreM Output := do
  Core.checkSystem "silk"
  let size := s.trace.size
  match unitRound p.g dirty s with
  | .conflict s c => return .conflict s c
  | .stable s =>
    let cur := s.trace.back!.rows
    if cur == s.seen then return .stable s
    let rows := p.g.step p.rules cur s.seen s.seeds
    let trace := if rows == cur then s.trace else s.trace.push { rows }
    let s := { s with seen := cur, trace }
    if trace.size == size then return .stable s
    propagate p s false

def Stage.choice (s : Stage) : Option Nat :=
  s.pending.findSome? fun c => c.choice s.facts

def Stage.assign (s : Stage) (i : Nat) (b : Bool) (pr : Expr) : Stage :=
  { s with facts := s.facts.set! i (.known b (.explicit pr)) }

end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave
