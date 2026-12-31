module
public import OAI.Tactic.RelationalAlgebra.Compiler.Catalog
public import OAI.Tactic.SIMD.Backend
public import OAI.Tactic.SIMD.Compress

/-!
# Computational jobs

Each job handles a selection of goals, using a subprogram of the column DAG
and optionally importing whole computed columns ("spills") from other jobs.

A spill is made available as a sequence of concrete packed chunks in
auxiliary definitions, with proofs of chunk validity. Thus we need not
recompute its value when checking later jobs.

The spill metadata is an image as returned by the SIMD backend, except we
drop the cached values to avoid duplicating data. The terms and proofs
are respectively constants and small expressions referring to previously
added theorems.
-/

public meta section
namespace OAI.Tactic.RelationalAlgebra.Compiler
open Lean SIMD

namespace Job

abbrev Key := Name × Nat
abbrev Bank := PersistentHashMap Key Backend.Image

initialize spills : SimplePersistentEnvExtension (Key × Backend.Image) Bank ← do
  let add := fun (s : Bank) (e : Key × Backend.Image) => s.insert e.1 e.2
  registerSimplePersistentEnvExtension {
    addEntryFn := add
    addImportedFn := mkStateFromImportedEntries add {}
  }

def save (ns : Name) (id : Nat) (image : Backend.Image) : CoreM Unit := do
  let slim := image.map fun p => { p with val := 0 }
  modifyEnv (spills.addEntry · ((ns,id), slim))

abbrev ReadM := StateT (NameMap (Nat × Nat)) CoreM

private def decode (e : Expr) : ReadM (Nat × Nat) := do
  let name := e.constName!
  if let some v := (← get).find? name then return v
  let info ← getConstInfo name
  let some v := info.value?.bind Compress.parseCost?
    | throwError "cannot decode {name}"
  modify (·.insert name v)
  return v

private def load (ns : Name) (id : Nat) : ReadM Backend.Image := do
  let some image := (spills.getState (← getEnv)).find? (ns,id)
    | throwError "missing column {id}"
  image.mapM fun p => do
    return { p with val := (← decode p.term).1 }

def config : RD Backend.Config := do
  let rows ← nat
  let budget ← nat
  let packetBits ← nat
  let factor ← nat
  let compress ← nat
  discard nat -- The file format contains a diagnostics flag. Tracing is set by Lean.
  return { rows, budget, packetBits, factor, compress, localRows := true }

/-- Restore packed data and incoming spills; remap to local indices. -/
def program (ns : Name) (c : Catalog) (ids imports save : Array Nat)
    (all sorted : Array Goal) : ReadM (Backend.Program × Backend.Extras) := do
  let idx : Std.HashMap Nat Nat := Id.run do
    let mut m := {}
    for id in ids, i in [:ids.size] do
      m := m.insert id i
    return m

  let external := imports.foldl (fun (s : Std.HashSet Nat) i => s.insert i) {}
  let mut nodes := Array.emptyWithCapacity ids.size
  let mut packedCosts := #[]
  for id in ids do
    let node := c[id]!
    if external.contains id then
      nodes := nodes.push { node with op := .index, args := #[] }
    else if let .packed _ e := node.op then
      let (v,cost) ← decode e
      if cost != 0 then packedCosts := packedCosts.push (nodes.size, cost)
      nodes := nodes.push { node with op := .packed v e }
    else
      nodes := nodes.push { node with args := node.args.map (idx[·]!) }
  let imports ← imports.mapM fun id => do return (idx[id]!, ← load ns id)

  return ({ nodes, goals := all.map (idx[·.id]!) }, {
    sorted := sorted.map (idx[·.id]!)
    save := save.map (idx[·]!)
    imports
    packedCosts
    wrapImages := true
  })

end Job

def compileBackend (ns : Name) : M Unit := do
  let c ← catalog ns
  let cfg ← parse Job.config
  let ids ← parse (array nat)
  let imports ← parse (array nat)
  let save ← parse (array nat)
  let goals ← parse (array Goal.read)
  let all := goals.filter (!·.sorted)
  let sorted := goals.filter (·.sorted)

  let (p, extra) ← (Job.program ns c ids imports save all sorted).run' {}
  let r ← p.proveMore extra cfg
  for g in all, pf in r.goals do
    discard <| addTheorem (g.backendName ns) (g.type c) pf
  for g in sorted, pf in r.sorted do
    discard <| addTheorem (g.backendName ns) (g.type c) pf
  for id in save, image in r.images do
    Job.save ns id image

end OAI.Tactic.RelationalAlgebra.Compiler
