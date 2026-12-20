module

public meta import OAI.NumberTheory.RankCircuits.XTrop.Reconstruct
public meta import OAI.NumberTheory.RankCircuits.XTrop.Lex
public meta import OAI.NumberTheory.RankCircuits.XTrop.Augment

/-!
Solver loop, based initially on Trop.Search.
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.Tropic.X

open Lean

initialize registerTraceClass `xtrop
initialize registerTraceClass `xtrop.steps
initialize registerTraceClass `xtrop.model

/-- For implications guarded by a nonzero test, tend to wait for
the linear solver (which will itself detect when something marked
zero shouldn't be). -/
private def earlyChoices (p : Problem) : Array Choice :=
  if p.choices.isEmpty then #[] else
  let reach := p.vars.foldl (fun (s : Std.HashSet Lit) x => s.insert x.nz) {}
  -- crude reachability via binary clauses (one pass)
  let reach := p.sat.clauses.foldl (init := reach) fun s c =>
    if c.prem.size == 2 then
      let a := c.prem[0]!
      let b := c.prem[1]!
      let s := if s.contains a then s.insert b.flip else s
      if s.contains b then s.insert a.flip else s
    else s
  p.choices.filter (fun c => !(c.options.any fun l => reach.contains l.flip))

private def choose? (p : Problem) (choices : Array Choice) : Option Lit := Id.run do
  for c in choices do
    if p.sat.holds c.guardLit && !c.options.any p.sat.holds then
      if let some l := c.options.find? p.sat.unassigned then return some l
  return none

private def split? (p : Problem) (v : Logs.Value) (early : Array Choice) : Option Lit := Id.run do
  for c in p.costs do
    if v.cmp c.cost.idx p.one.idx == .gt then
      if !p.sat.holds c.x.nz || v.cmp c.cost.idx c.x.idx == .gt then
        if p.sat.unassigned c.low then return some c.low
  return choose? p early

private def more? (p : Problem) : Option Lit := Id.run do
  if let some l := choose? p p.choices then return some l
  for (active,x) in p.signSplits do
    if p.sat.holds active && p.sat.unassigned x.nn then return some x.nn
  return none

private def model (regular : Nat) (p : Problem) (v : Logs.Value) : MessageData := Id.run do
  let mut msg := m!"xtrop abstract model (not necessarily realizable)"
  for x in p.vars do
    if x.idx ≥ regular then break
    if p.passive[x.idx]! then continue
    let val := if p.sat.holds x.nz then
      let sign := if p.sat.holds x.nn then "+" else if p.sat.holds x.np then "-" else "?"
      sign ++ ", val " ++ (if v.ws.isEmpty then "0" else reprStr v.ws[x.idx]!)
      else "0"
    msg := m!"{msg}\n{x.e} : {val}"
  return msg

private def propagate (p : Problem) : CoreM (Option Nat × Problem) := do
  let (id,sat) ← p.sat.saturate
  return (id, { p with sat })

private def learn (c : Dep.Claim) (pc : ProofCache) : Input.M Unit := do
  let cl ← c.clause pc
  let opts := cl.prem.filter (← get).sat.unassigned
  Input.clause cl
  if opts.size ≥ 2 then
    modify fun p => { p with sat := p.sat.decide opts[0]!.flip }

private def stats (p : Problem) (lp : LP.State) (logs : Logs.State) : String :=
  let pivots := logs.table.pivots
  s!"{p.sat.numClauses} clauses, {lp.pivots} lin pivots, " ++
  s!"{logs.solves} mag solves, {pivots} pivots, {logs.cuts.size} cuts"

private partial def loop (pc : ProofCache) (lin : Lex.Frame) (early : Array Choice)
    (p : Problem) (lp : LP.State) (logs : Logs.State) (n regular : Nat) :
    Work (Option Expr) := do
  let (done,p) ← propagate p
  if let some id := done then
    trace[xtrop] "solved in {n} steps; {stats p lp logs}"
    return some (← Reconstruct.run p.sat p.f id)
  let (r,logs) ← Logs.solve p logs
  match r with
  | .error c =>
    trace[xtrop.steps] "{n}: magnitude conflict (level {p.sat.level})"
    let p := { p with sat := p.sat.addClause c }
    loop pc lin early p lp logs (n+1) regular
  | .ok v =>
    let dec := split? p v early
    let (w,lp) ← Lex.solve p lin v dec.isSome lp
    if let some w := w then
      let c := Lex.claim p lin w
      trace[xtrop.steps] "{n}: linear witness for {c.t.v.e} (level {p.sat.level})"
      let (_,p) := (learn c pc).run p
      loop pc lin early p lp logs (n+1) regular
    else if let some l := dec <|> more? p then
      trace[xtrop.steps] "{n}: decide {p.sat.prop l}"
      let p := { p with sat := p.sat.decide l }
      loop pc lin early p lp logs (n+1) regular
    else
      trace[xtrop] "failed after {n} steps; {stats p lp logs}"
      trace[xtrop.model] "{model regular p v}"
      return none

private def tryTier (plan : Pairs.Plan) (n tier : Nat) (early : Array Choice) :
    Work (Option Expr) := do
  let task ← Task.init plan
  let (lin,lp) := Lex.init task
  let p := task.p
  let pc := task.cache
  trace[xtrop] "tier {tier}: {n}→{task.regular}→{p.vars.size} variables, {lin.entries.size} active, \
    {p.mag.size} mag rows"
  let logs : Logs.State := {table := .init p.vars.size}
  loop pc lin early p lp logs 0 task.regular

/-- Stage product generation. Usually start at tier 2, which tries
fairly sparse products with a top-degree hit. Tier 3 is more liberal
especially about the pool of factors; tier 1 (thin) more sparse.
Tier 4 even more liberal but only by request. -/
def refute (s : Sheet) (hints : Ks) (tier : Option Nat) (pairs effort : Nat) :
    Meta.MetaM (Option Expr) := do
  let n := s.p.vars.size
  let early := earlyChoices s.p
  let aug : Aug := ⟨s.p,← Atlas.init s⟩
  let plan t := Pairs.plan aug s.recipes hints ⟨t,pairs⟩
  let base := tier.getD (if pairs == 0 then 0 else 2)
  let first ← plan base
  let mut runs := [(base,1)]
  if tier.isNone && pairs != 0 then
    runs := [(2,2), (3,1)]
    if first.s.size > 3*n + 32 then runs := (1,4) :: runs
    if first.s.size > 3*n/2 + 24 then runs := (0,5) :: runs
  let mut left := effort
  let mut lastTimeout := false
  for (t,d) in runs do
    let p ← if t == base then pure first else plan t
    let (r,m) ← (tryTier p n t early).run.run { limit := left/d }
    trace[xtrop] "effort: {m.spent} (limit {m.limit})"
    left := left - m.spent
    match r with
    | .ok (some pr) => return some pr
    | .ok none => lastTimeout := false
    | .error _ =>
      trace[xtrop] "effort limit exceeded"
      lastTimeout := true
  if lastTimeout then
    throwError "xtrop: high effort (try 'only' or tune '(effort := ...)')"
  return none

end OAI.NumberTheory.RankCircuits.Tropic.X
