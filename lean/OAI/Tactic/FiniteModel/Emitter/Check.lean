module

public import OAI.Tactic.FiniteModel.Emitter.Segments
public import OAI.Tactic.SIMD.Backend

/-!
# Checking and final assembly

Each binary job covers an input and an output segment (either or both
can be empty).

Generate first a proof of the segments assuming a number of
column assertions. We make a shared column DAG for all of them and
use the SIMD backend to discharge the goals. This results
in one theorem for the job. Intermediate declarations can stay private.

Finally assemble all jobs and apply SAT entailment to get `Low.Claim`,
as needed by the frontend bridge.
-/

public meta section
namespace OAI.Tactic.FiniteModel.Emitter
open Lean Meta SIMD Backend Ground

private structure Job where
  type : Expr
  proof : Expr
  holes : Std.HashMap FVarId Nat
  program : Program

private def prepare (s : Session) (path : String) : MetaM Job :=
  withTransparency .all <| withOptions (smartUnfolding.set · false) do
    let file ← Bin.open path
    file.version
    let simplify ← Reify.Optimize.mkReducer (mkConst ``Low.Var) (mkConst ``Low.Lut)
    let ctx : Emitter.Context := { session := s, file, simplify, simple := ← simple s }
    let go : M (Seg × Seg) := return (← inputs, ← outputs)
    let ((a,b),state) ← (go ctx).run {}
    file.check
    let x := a.type s.inputs
    let y := b.type s.outputs
    return {
      type := ap ``And #[x,y]
      proof := ap ``And.intro #[x,y,a.proof,b.proof]
      holes := state.holes
      program := ⟨state.nodes,state.goals⟩
    }

private def prove (name : Name) (job : Job) : CoreM Unit := do
  let p := job.program
  trace[OAI.Tactic.SIMD] s!"FiniteModel: {p.nodes.size} columns, {p.goals.size} goals"
  let proofs ← p.prove {}
  let pf := job.proof.replace fun e =>
    if !e.hasFVar then some e
    else if let .fvar id := e then some proofs[job.holes[id]!]!
    else none
  discard <| thm name job.type pf

/-- Prove that the clauses covered by this job follow from the grounding. -/
def checkJob (s : Session) (i : Nat) (path : String) : CoreM Unit :=
  let name := s.job i
  withoutExporting <| withDeclNameForAuxNaming name do
    prove name (← (prepare s path).run')

private def seg (name : Name) (type : Expr) (field : Nat) : MetaM Seg := do
  let_expr Run a n _ := type | throwError "expected run"
  return ⟨← Reify.readNat a, ← Reify.readNat n, .proj ``And field (mkConst name)⟩

/-- Combine the grounding jobs with the proof that the SAT inputs entail the outputs. -/
def finish (s : Session) (n : Nat) (entailment : Expr) : MetaM Expr := do
  let mut left := #[]
  let mut right := #[]
  for i in [:n] do
    let name := s.job i
    let_expr And x y := (← getConstInfo name).type | throwError "expected job theorem"
    let l ← seg name x 0
    let r ← seg name y 1
    if l.n != 0 then left := left.push l
    if r.n != 0 then right := right.push r
  return ap ``conclude #[s.setup,s.lots,s.input,s.output,s.goal,
    (combine s.inputs 0 left).proof,(combine s.outputs 0 right).proof, entailment]

end OAI.Tactic.FiniteModel.Emitter
