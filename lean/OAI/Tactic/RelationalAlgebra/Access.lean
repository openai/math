module
public import OAI.Tactic.RelationalAlgebra.Op
public meta import Lean.CoreM
public meta import Lean.EnvExtension

/-!
# Access proof compiler exports

Each batch exported by the equational proof IR has a name, passed
to `getExport`. Identifiers (`Nat`) agree with the Rust IR's `.id()`.

Metadata for requested export roots:

Also included are nodes/columns reached while traversing terms.
Callers use these to build the surrounding application-specific proofs.
-/

public meta section
namespace OAI.Tactic.RelationalAlgebra
open Lean

structure TheoremRef where
  name : Name
  /-- Free variables (width, index) in binder order. -/
  vars : Array (Nat × Nat)
deriving Inhabited

structure Export where
  nodes : Std.HashMap Nat Node := {}
  cols : Std.HashMap Nat ColRef := {}
  thms : Std.HashMap Nat TheoremRef := {}
deriving Inhabited

namespace Export

def node (e : Export) (id : Nat) : Node := e.nodes[id]!

def col (e : Export) (id : Nat) : ColRef := e.cols[id]!

def theoremRef (e : Export) (id : Nat) : TheoremRef := e.thms[id]!

/-- Memoize across calls; use same `e`, `vars`. -/
partial def exprM (e : Export) (vars : Vars) (id : Nat) : StateM (Std.HashMap Nat Expr) Expr := do
  if let some x := (← get)[id]? then return x
  let n := e.node id
  let x := n.tag.emit vars e.col (← n.args.mapM (e.exprM vars))
  modify (·.insert id x)
  return x

def expr (e : Export) (vars : Vars) (id : Nat) : Expr :=
  (e.exprM vars id).run' {}

end Export

initialize exportExt :
    SimplePersistentEnvExtension (Name × Export) (NameMap Export) ← do
  let add := fun (s : NameMap Export) (p : Name × Export) => s.insert p.1 p.2
  registerSimplePersistentEnvExtension {
    addEntryFn := add
    addImportedFn := mkStateFromImportedEntries add {}
  }

def getExport (ns : Name) : CoreM Export := do
  let some e := (exportExt.getState (← getEnv)).find? ns
    | throwError "unknown RelationalAlgebra export {ns}"
  return e

def registerExport (ns : Name) (e : Export) : CoreM Unit := do
  if (exportExt.getState (← getEnv)).contains ns then
    throwError "duplicate RelationalAlgebra export {ns}"
  modifyEnv (exportExt.addEntry · (ns, e))

end OAI.Tactic.RelationalAlgebra
