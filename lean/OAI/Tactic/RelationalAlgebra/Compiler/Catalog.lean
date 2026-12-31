module
public import OAI.Tactic.RelationalAlgebra.Compiler.Input
public import OAI.Tactic.SIMD.Backend.Program
public import OAI.Tactic.SIMD.Compress

/-!
# Catalog of column semantics

Each catalog node has a closed semantics expression (`Col`, a
function on row indices). This catalog is common to the full
certificate, including both the symbolic (equational) and
computational (SIMD) proofs.
-/

public meta section
namespace OAI.Tactic.RelationalAlgebra.Compiler
open SIMD Lean

abbrev M := StateT Input CoreM

@[inline] def parse {α : Type} (r : RD α) : M α := fun s => pure (r.run s)

/-- Nodes in backend format, except packed-data literal payload
not cached here (only the expression giving it). -/
abbrev Catalog := Array Backend.Node

initialize catalogExt :
    SimplePersistentEnvExtension (Name × Catalog) (NameMap Catalog) ← do
  let add := fun (s : NameMap Catalog) (p : Name × Catalog) => s.insert p.1 p.2
  registerSimplePersistentEnvExtension {
    addEntryFn := add
    addImportedFn := mkStateFromImportedEntries add {}
  }

def catalog (ns : Name) : CoreM Catalog := do
  let some c := (catalogExt.getState (← getEnv)).find? ns
    | throwError "unknown RelationalAlgebra catalog {ns}"
  return c

private def payloadName (ns : Name) (i : Nat) : Name :=
  .str ns ("_payload" ++ toString i)

/-- Shard of literal chunk values, as named constants. Optionally
use compressed expressions (for the Lean files, not input format). -/
def compilePayload (ns : Name) : M Unit := do
  let start ← parse nat
  let stop ← parse nat
  let cap ← parse nat
  for i in [start:stop] do
    let rho ← parse nat
    let n ← parse nat
    let x ← parse bigNat
    let enc := Compress.encode rho n x
    let value := if enc.cost ≤ cap then enc.expr else mkBigNat x
    let name := payloadName ns i
    let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) value + 1)
    modifyEnv (addNoncomputable · name)
    addDecl (.defnDecl { name, levelParams := [], type := mkConst ``Nat,
                         value, hints, safety := .safe })

private def op (ns : Name) : RD Backend.Op := do
  match ← nat with
  | 0 => return .index
  | 1 => return .scalar (.lit (← bigNat))
  | 2 => return .lookup
  | 3 => return .rank
  | 4 => return .scalar (.extract (← nat))
  | 5 => return .scalar .mux
  | 6 => return .scalar .not
  | 7 => return .scalar .app
  | 8 => return .scalar .and
  | 9 => return .scalar .or
  | 10 => return .scalar .xor
  | 11 => return .scalar .eq
  | 12 => return .scalar .ult
  | 13 => return .scalar .add
  | 14 => return .scalar .sub
  | 15 => return .scalar .mul
  | 16 => return .scalar .udiv
  | 17 => return .scalar .umod
  | 18 => return .scalar .shl
  | 19 => return .scalar .lshr
  | 20 => return .cat
  | 21 => return .drop (← nat)
  | _ => return .packed 0 (mkConst (payloadName ns (← nat)))

private def readNode (ns : Name) : RD (Bool × Backend.Node) := do
  let alias := (← nat) != 0
  let n ← nat
  let w ← nat
  let args ← array nat
  return (alias, { n, w, args, op := ← op ns })

def compileCatalog (ns : Name) : M Unit := do
  let count ← parse nat
  let mut nodes := Array.emptyWithCapacity count
  for _ in [:count] do
    let (alias, node) ← parse (readNode ns)
    let node := node.withDefaultSem nodes
    let sem ← if alias then
        auxDef (mkApp (mkConst ``Col) (mkRawNatLit node.w)) node.sem
      else pure node.sem
    nodes := nodes.push { node with sem }
  let catalog := nodes
  modifyEnv (catalogExt.addEntry · (ns, catalog))

/-- Assertions. -/
structure Goal where
  id : Nat
  sorted : Bool := false
deriving Inhabited

def Goal.read : RD Goal := do
  let sorted := (← nat) != 0
  return { sorted, id := ← nat }

def Goal.type (c : Catalog) (g : Goal) : Expr :=
  let node := c[g.id]!
  let n := mkRawNatLit node.n
  if g.sorted then mkApp3 (mkConst ``Col.Sorted) (mkRawNatLit node.w) n node.sem
  else mkApp2 (mkConst ``Col.All) n node.sem

private def Goal.name (ns : Name) (g : Goal) : Name :=
  .str ns ((if g.sorted then "_sorted" else "_all") ++ toString g.id)

/-- Name used at the computational layer (backend-goal theorem). -/
def Goal.backendName (ns : Name) (g : Goal) := g.name (ns ++ `Backend)

/-- Name used at the equational layer (after transferring along rewrites). -/
def Goal.goalName (ns : Name) (g : Goal) := g.name ns

end OAI.Tactic.RelationalAlgebra.Compiler
