module

public meta import OAI.NumberTheory.RankCircuits.Trop.Linear

/-! Driver: interleave CDCL with valuation and linear arithmetic. -/

public meta section

namespace OAI.NumberTheory.RankCircuits.Tropic

open Lean

initialize registerTraceClass `trop
initialize registerTraceClass `trop.steps

private def split? (p : Problem) (v : Valuation) : Option Lit := Id.run do
  -- If a scale cost is too large (larger than both the parameter and 1).
  for c in p.costs do
    if v.cmp c.cost.idx p.one.idx == .gt then
      if !p.sat.holds c.x.nz || v.cmp c.cost.idx c.x.idx == .gt then
        if p.sat.unassigned c.low then return some c.low
  -- External logical formulas.
  for c in p.choices do
    if p.sat.holds c.guardLit && !c.options.any p.sat.holds then
      if let some l := c.options.find? p.sat.unassigned then return some l
  -- Split signs for active products.
  for (active,x) in p.signSplits do
    if p.sat.holds active && p.sat.unassigned x.nn then return some x.nn
  return none

private def model (p : Problem) (v : Valuation) : MessageData := Id.run do
  let mut msg := m!"trop abstract model (not necessarily realizable)"
  for x in p.vars do
    if p.passive[x.idx]! then continue
    let val := if p.sat.holds x.nz then
      let sign := if p.sat.holds x.nn then "+" else if p.sat.holds x.np then "-" else "?"
      sign ++ ", val " ++ toString (v.levels.map fun l => l[x.idx]!)
      else "0"
    msg := m!"{msg}\n{x.e} : {val}"
  return msg

private def propagate (p : Problem) : CoreM (Option Nat × Problem) := do
  let (id,sat) ← p.sat.saturate
  return (id, { p with sat })

private partial def loop (p : Problem) (lin mag : Table) (n : Nat) :
    Meta.MetaM (Option Expr) := do
  let (done,p) ← propagate p
  if let some id := done then
    trace[trop] "solved in {n} steps; {p.sat.numClauses} clauses"
    return some (← p.sat.proof p.f id)
  let (r,mag) ← Magnitude.solve p mag
  match r with
  | .error c =>
    trace[trop.steps] "{n}: magnitude conflict (level {p.sat.level})"
    let p := { p with sat := p.sat.addClause c }
    loop p lin mag (n+1)
  | .ok v =>
    let (w,lin) ← Linear.witness? p v lin
    if let some w := w then
      trace[trop.steps] "{n}: linear witness for {p.vars[w.target.1]!.e} (level {p.sat.level})"
      let (_,p) := (Linear.assertWitness w).run p
      loop p lin mag (n+1)
    else if let some l := split? p v then
      trace[trop.steps] "{n}: decide {p.sat.prop l}"
      let p := { p with sat := p.sat.decide l }
      loop p lin mag (n+1)
    else
      trace[trop] "{model p v}"
      return none

def refute (p : Problem) : Meta.MetaM (Option Expr) := do
  let p := Input.finalize p
  trace[trop] "{p.vars.size} variables, {p.lin.size} linear rows, {p.mag.size} magnitude rows"
  let lin := Linear.init p
  let mag := Table.init p.vars.size
  loop p lin mag 0

end OAI.NumberTheory.RankCircuits.Tropic
