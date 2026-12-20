module
public meta import OAI.NumberTheory.RankCircuits.Trop.Linear
public meta import OAI.NumberTheory.RankCircuits.Mist.Lower
public meta import OAI.NumberTheory.RankCircuits.Mist.Trigger

/-! DPLL(T) search; LRA kernel and CDCL from trop. -/

public meta section

namespace OAI.NumberTheory.RankCircuits.Mist.Search

open Lean OAI.NumberTheory.RankCircuits.Tropic

private structure Context where
  slacks : Array Box
  diff : Array (Nat × Nat × Nat × Nat)
  core : Array Var

private def context (s : Lower.State) (p : Problem) : Context :=
  let slacks := Array.replicate p.lin.size Box.fixed
  if Lower.withLinear s then ⟨slacks,#[],s.core⟩
  else
    let used := p.lin.foldl (init := Std.HashSet.emptyWithCapacity) fun u r =>
      r.row.foldl (init := u) fun u (i,_) => u.insert i
    ⟨slacks,s.differences.filter (fun d => !used.contains d.1),s.core⟩

private def sign (t : Table) (b : Array Box) (i : Nat) : Int :=
  let r := t.get i
  if r.isEmpty then b[i]!.origin
  else
    let val := r.foldl (init := (0:Int)) fun v (j,c) =>
      if j == i then v else v - b[j]!.origin * c
    if val == 0 then 0 else if decide (val < 0) == decide (Row.coeff i r < 0) then 1 else -1

private def cmpSign (x y l : Int) : Int :=
  if x == y then x*l else if x < y then -1 else 1

private def allows (b : Box) (v : Int) : Bool :=
  match b with
  | .free => true
  | .fixed => v == 0
  | .side m strict =>
    if v == 0 then !strict else decide (v < 0) == m

private abbrev Seed := Array (Option Bool)  -- atom neg flag

private def seed (ctx : Context) (p : Problem) (t : Table) (b : Array Box) :
    Except Lit Seed := do
  let mut signs := p.vars.map (fun x => sign t b x.idx)
  for (d,x,y,l) in ctx.diff do
    let v := cmpSign signs[x]! signs[y]! signs[l]!
    if allows b[d]! v then signs := signs.set! d v
  let mut a := p.sat.atoms.map (fun q => q.asgn.map (·.neg))
  for x in p.vars, v in signs do
    if v == 0 && p.sat.holds x.nz then throw x.nn
    a := a.set! x.zero.atom (some (v != 0))
    a := a.set! x.nn.atom (some (decide (v < 0)))
    a := a.set! x.np.atom (some (decide (v > 0)))
  return a

private def allTrue (a : Seed) (c : Cdcl.Clause) :=
  c.prem.all fun l => a[l.atom]! == some l.neg

/-- Greedy truth assignment on opaque propositions and compound formulas. -/
private def fill (s : Cdcl.State) (a : Seed) : Seed := Id.run do
  let mut b := a
  for i in [:b.size] do
    if b[i]!.isNone then
      b := b.set! i (some true)

      if s.atoms[i]!.negOcc.any (fun j => allTrue b s.clauses[j]!) then
        b := b.set! i (some false)
  return b

private def split? (ctx : Context) (p : Problem) (t : Table) (b : Array Box) : Option Lit :=
  match seed ctx p t b with
  | .error l => some l
  | .ok a =>
    let a := fill p.sat a
    (p.sat.clauses.find? (allTrue a)).map fun c =>
      (c.prem.findRev? p.sat.unassigned).get!.flip

private partial def loop (ctx : Context) (p : Problem) (t : Table) (n : Nat) :
    Meta.MetaM (Option Expr) := do
  let (bad,sat) ← p.sat.saturate
  let p := {p with sat}
  if let some i := bad then
    trace[mist] "solved in {n} steps, {p.sat.numClauses} clauses"
    return some (← p.sat.proof p.f i)
  let b := (p.vars.map (·.box p.sat)) ++ ctx.slacks
  let (cert,t) ← t.solve b
  if let some r := cert then
    let target := (r.find? (fun z => b[z.1]!.tight)).get!
    trace[mist.steps] "{n}: LRA conflict of length {r.length} (level {p.sat.level})"
    let p := (Linear.assertWitness ⟨true,target,r⟩ p).2
    loop ctx p t (n+1)
  else if let some l := split? ctx p t b then
    trace[mist.steps] "{n}: decide {p.sat.prop l} (level {p.sat.level})"
    unless p.sat.unassigned l do throwError "mist: bad decision"
    loop ctx {p with sat := p.sat.decide l} t (n+1)
  else
    trace[mist] "failed after {n} steps"
    return none

def run (s : Lower.State) : Meta.MetaM (Option Expr) :=
  let p := Lower.finish s
  do
    trace[mist] "{p.vars.size} vars, {p.lin.size} rows, {p.sat.numClauses} clauses"
    loop (context s p) p (Linear.init p) 0

end OAI.NumberTheory.RankCircuits.Mist.Search
