module
public import OAI.Tactic.SIMD.Backend.Encode

/-!
# Scheduling, checkpointing, and proof generation

Each group becomes an auxiliary theorem. Within the group we build a DAG
of certified-value expressions by ordinary function application. Values
are resolved by kernel reduction. Across group boundaries we record the
values explicitly; the producer theorem proves them valid; later theorems
can just start with these checkpoint values (without reducing any previous
group's proof).

-/

public meta section
namespace OAI.Tactic.SIMD.Backend

open Lean

namespace Build

def Graph.schedule (g : Graph) (cfg : Config) : Engine.Groups :=
  let nodes := g.jobs.map fun j => ⟨j.deps, j.stats.work, j.saveBits+4096⟩
  Engine.solve nodes g.roots cfg.budget cfg.factor

def Graph.report (g : Graph) (plan : Engine.Groups) : Report := Id.run do
  let mut nodes := Array.replicate g.numOrigins 0
  let mut groups := #[]
  for group in plan.groups do
    let mut total := 0
    for i in group.run do
      let j := g.jobs[i]!
      let s := j.stats
      total := total + s
      nodes := nodes.modify j.origin (· + s)
    for i in group.outs do
      let j := g.jobs[i]!
      let s := { spills := 1, spillBits := j.saveBits }
      total := total + s
      nodes := nodes.modify j.origin (· + s)
    groups := groups.push total
  return { rows := g.rows, nodes, groups }

/-- Compute values at checkpoints. Another evaluation pass, restricted to
the required subgraph, releasing values after last use. -/
private def rematerialize (jobs : Array Job) (plan : Engine.Groups) : Array Nat := Id.run do
  let mut lastUse := Array.replicate jobs.size 0
  for group in plan.groups do
    for i in group.outs do
      lastUse := lastUse.set! i jobs.size
  for k in [:jobs.size] do
    let i := jobs.size-1-k
    if lastUse[i]! != 0 then
      let job := jobs[i]!
      if job.saved?.isNone && !job.cached then
        for d in job.deps do
          if lastUse[d]! == 0 then lastUse := lastUse.set! d i

  let mut vals := Array.emptyWithCapacity jobs.size
  for i in [:jobs.size] do
    if lastUse[i]! == 0 then
      vals := vals.push 0
    else
      let job := jobs[i]!
      let deps := if job.saved?.isSome || job.cached then #[] else job.deps
      let v := job.eval (deps.map (vals[·]!))
      vals := vals.push v
      for d in deps do
        if lastUse[d]! == i then vals := vals.set! d 0
  return vals

/-- A column value with a proof of `spec encoding.term`. `cert` is the corresponding
`Cert spec` expression to pass as an argument to later computations. -/
private structure Checkpoint where
  spec : Expr
  encoding : Encoding
  proof : Expr
  cert : Expr := mkApp3 (mkConst ``Cert.mk) spec encoding.term proof
deriving Inhabited

private abbrev Bank := PersistentArray Checkpoint

/-- Group's local DAG of computations -/
private def computations (jobs : Array Job) (group : Engine.Group) (bank : Bank) :
    Array Expr := Id.run do
  let mut terms := Array.emptyWithCapacity group.run.size
  for i in group.run, deps in group.links do
    let j := jobs[i]!
    let mut e := j.step
    for d in deps do
      let arg := if d < bank.size then bank[d]!.cert else terms[d - bank.size]!
      e := mkApp e arg
    for _ in [:j.checks] do
      e := mkApp e truth
    terms := terms.push e
  return terms

private def conclusions (jobs : Array Job) (es : Array Encoding) (group : Engine.Group)
    (bank : Bank) : Array Checkpoint :=
  let terms := computations jobs group bank
  group.give.mapIdx fun i k =>
    let spec := jobs[group.run[k]!]!.spec
    let encoding := es[bank.size+i]!
    let cert := terms[k]!
    let proof := mkApp4 (mkConst ``Cert.exportValue) spec cert encoding.term truth
    { spec, encoding, proof, cert }

private partial def conjunction (cs : Array Checkpoint) (a b : Nat) : Expr × Expr :=
  if b ≤ a+1 then
    let c := cs[a]!
    (mkApp c.spec c.encoding.term, c.proof)
  else
    let mid := (a+b)/2
    let (p,x) := conjunction cs a mid
    let (q,y) := conjunction cs mid b
    (mkApp2 (mkConst ``And) p q, mkApp4 (mkConst ``And.intro) p q x y)

private partial def deposit (cs : Array Checkpoint) (a b : Nat) (pf : Expr)
    (bank : Bank) : Bank :=
  if b ≤ a+1 then
    let c := cs[a]!
    bank.push { spec := c.spec, encoding := c.encoding, proof := pf }
  else
    let mid := (a+b)/2
    let bank := deposit cs a mid (.proj ``And 0 pf) bank
    deposit cs mid b (.proj ``And 1 pf) bank

/-- Prove the conjunction of `cs`. Add the individual projections to the bank. -/
private def certifyGroup (bank : Bank) (cs : Array Checkpoint) : CoreM Bank := do
  if cs.isEmpty then return bank
  let (type, value) := conjunction cs 0 cs.size
  let thm ← auxThm type value
  return deposit cs 0 cs.size thm bank

private def results (out : Outputs) (images : Array (Array (Nat × Nat)))
    (roots : Array Checkpoint) :
    Results :=
  -- Consume root indices in the order used in Graph.roots
  (getResults.run 0).1
where
  next : StateM Nat Checkpoint := modifyGet fun i => (roots[i]!, i+1)
  getResults : StateM Nat Results := do
    let goals ← out.goals.mapM fun _ => do return (← next).proof
    let sorted ← out.sorted.mapM fun _ => do return (← next).proof
    let images ← images.mapM fun im => im.mapM fun (len,val) => do
      let c ← next
      return { len, val, term := c.encoding.term,
               proof := c.proof, cost := c.encoding.cost }
    return { goals, sorted, images }

def Graph.prove (g : Graph) (plan : Engine.Groups) (cfg : Config) (wrap : Bool) : CoreM Results := do
  let values := rematerialize g.jobs plan
  let es ← encode g values plan cfg wrap
  let images := g.out.images.map fun im => im.map fun t => (t.len,values[t.id]!)
  let mut bank := {}
  for group in plan.groups do
    let cs := conclusions g.jobs es group bank
    bank ← withoutExporting <| certifyGroup bank cs
  let mut roots := plan.roots.map (bank[·]!)
  if wrap then
    -- The image facts are the only checkpoints another module needs. Give them
    -- their own theorem so the intermediate column values can stay private.
    let n := g.out.goals.size + g.out.sorted.size
    let facts ← certifyGroup {} (roots.drop n)
    roots := roots.take n ++ facts.toArray
  return results g.out images roots

end Build

end OAI.Tactic.SIMD.Backend
