module

public import OAI.NumberTheory.Transcendence.Eff.Tactic

/-! # Nested nonuniform reasoning in algorithm proofs

Within a proof by the `eff` tactics, you may need to establish some
`Can A` goal in another proof obligation (not as part of the algorithm).
Starting a fresh algorithm proof wouldn't give easy access to the
algorithm hypotheses (`Runs` propositions) already in scope.
Use `eff_nested` to keep access for your inner algorithm.
-/

public section

namespace OAI.NumberTheory.Transcendence.Effective.Tactic

open Lean Meta Elab Tactic

meta def envDepth : Expr → Nat
  | .app (.app f s) _ => if f.isConstOf ``envMore then envDepth s + 1 else 0
  | _ => 0

meta def currentEnv : MetaM Expr := do
  let mut env := mkConst ``envNil
  let mut depth := 0
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (.runs s _ _) := claim? d.type | continue
    let n := envDepth s
    if depth ≤ n then
      env := s
      depth := n
  return env

/-- Start an inner `Can`/`Eff` proof in the environment found in local
algorithm hypotheses (the deepest such, assuming these form a chain).
Then you can use tactics like `eff` and benefit from those hypotheses. -/
elab &"eff_nested" : tactic => do
  liftMetaTactic1 fun goal => goal.withContext do
    let ty ← instantiateMVars (← goal.getType)
    let some (.can A) ← reduceClaim? ty | throwError "expected Can or Eff goal"
    let env ← currentEnv
    let slot ← mkSlot
    let h ← mkHole env slot A (← goal.getTag)
    setProof goal (mkApp4 (mkConst ``Runs.can) env (mkMVar slot) A (mkMVar h.goal))
    return h.goal

example : Can (ALL A : ETask, A ⟶ₑ ensureE (Can A) A) := by
  eff_intro A _
  eff_split
  · eff
  · eff_nested
    eff

end OAI.NumberTheory.Transcendence.Effective.Tactic
