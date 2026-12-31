module

public import OAI.Tactic.FiniteModel.Emitter.Base
public import OAI.Tactic.FiniteModel.Emitter.Check
public import OAI.Tactic.SAT.Emit
public meta import Lean.Elab.Command

/-!
# Certifying a finite-model query

Inside a fresh namespace, use

    #verify_finite_model Rules => Query from "path/to/certificate"

to prove `valid : ∀ {s} x, Rules x → Query x`. The command derives a grounding from
the definitions of the rules and query, verifies a SAT entailment for that grounding,
and applies the resulting implication to the original problem.

A large certificate can be split across modules in the same library.

1. Run `#finite_model_setup Rules => Query from "path/to/certificate"`.
2. In modules importing that one, use `#check_grounding_jobs [0, 1, ...]` and
   `#check_sat_jobs [0, 1, ...]` to check batches of independent jobs.
3. Import the batches and run `#finish_finite_model` to prove `valid`.

All three steps use the same namespace. Job numbers are zero-based. The manifest
in the certificate directory supplies the job counts for both proof assemblies.
-/

public meta section

namespace OAI.Tactic.FiniteModel.Certificate

open Lean Meta Elab.Command System

private structure Manifest where
  groundingJobs : Nat
  satDataJobs : Nat
  satCheckJobs : Nat
  satInputs : Nat
  satOutputs : Nat
  satSteps : Nat
  deriving FromJson

private structure Problem where
  session : Emitter.Session
  dir : FilePath
  manifest : Manifest

private initialize problems : SimplePersistentEnvExtension Problem (NameMap Problem) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m p => m.insert p.session.ns p
    addImportedFn := fun mods => mods.foldl (fun m ps =>
      ps.foldl (fun m p => m.insert p.session.ns p) m) {}
  }

private def getProblem : CoreM Problem := do
  let ns ← getCurrNamespace
  if let some p := (problems.getState (← getEnv)).find? ns then return p
  throwError "no finite-model setup was imported for {ns}"

private def setup (rules query : Ident) (dir : FilePath) : MetaM Problem := do
  let rules ← resolveGlobalConstNoOverload rules
  let query ← resolveGlobalConstNoOverload query
  let path := dir / "manifest.json"
  let manifest : Manifest ← match Json.parse (← readTextInput path) >>= fromJson? with
    | .ok m => pure m
    | .error e => throwError "invalid finite-model manifest {path}: {e}"
  let ns ← getCurrNamespace
  let session := Emitter.Session.mk ns
  Tables.load ns (dir / "tables.bin").toString
  Front.emit ns rules query
  Emitter.registry session (dir / "registry.bin").toString
  for i in [:manifest.satDataJobs] do
    SAT.Emit.load ns (dir / "sat" / s!"Data{i}.bin")
  return ⟨session, dir, manifest⟩

private def Problem.checkGrounding (p : Problem) (i : Nat) : CoreM Unit := do
  unless i < p.manifest.groundingJobs do
    throwError "{p.session.ns} has no grounding job {i}"
  Emitter.checkJob p.session i (p.dir / s!"job{i}.bin").toString

private def Problem.checkSAT (p : Problem) (i : Nat) : CoreM Unit := do
  unless i < p.manifest.satCheckJobs do
    throwError "{p.session.ns} has no SAT job {i}"
  SAT.Emit.load p.session.ns (p.dir / "sat" / s!"Checks{i}.bin")

private def Problem.finish (p : Problem) : MetaM Unit := do
  let m := p.manifest
  let ns := p.session.ns
  let entailment ← SAT.Emit.finish ns m.satInputs m.satOutputs m.satSteps
  let claim ← Emitter.finish p.session m.groundingJobs entailment
  let proof := mkApp (mkConst (ns ++ `bridge)) claim
  discard <| Emitter.thm (ns ++ `valid) (← inferType proof) proof

/-- Verify all jobs and prove `valid` in the current namespace. -/
elab "#verify_finite_model " r:ident " => " q:ident " from " dir:str : command =>
  liftTermElabM do
    let p ← setup r q dir.getString
    for i in [:p.manifest.groundingJobs] do p.checkGrounding i
    for i in [:p.manifest.satCheckJobs] do p.checkSAT i
    p.finish

/-- Start a certificate to be checked in batches. -/
elab "#finite_model_setup " r:ident " => " q:ident " from " dir:str : command =>
  liftTermElabM do
    let p ← setup r q dir.getString
    modifyEnv fun env => problems.addEntry env p

/-- Check a batch of grounding jobs. -/
elab "#check_grounding_jobs " "[" jobs:num,+ "]" : command =>
  liftCoreM do
    let p ← getProblem
    for i in jobs.getElems do p.checkGrounding i.getNat

/-- Check a batch of SAT jobs. -/
elab "#check_sat_jobs " "[" jobs:num,+ "]" : command =>
  liftCoreM do
    let p ← getProblem
    for i in jobs.getElems do p.checkSAT i.getNat

/-- Compose the checked jobs and prove `valid` in the current namespace. -/
elab "#finish_finite_model" : command =>
  liftTermElabM do
    (← getProblem).finish

end OAI.Tactic.FiniteModel.Certificate
