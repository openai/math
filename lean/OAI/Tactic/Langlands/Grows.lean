module

public meta import Lean.LabelAttribute

public import OAI.Tactic.Langlands.Grows.Estimator

/-!
# Grows tactic

Purpose: estimates in `OAI.Geometry.Langlands.EF` tensor geometry. Pure mathematical proof
helper for this formalization.

Implementation:
`OAI/Tactic/Langlands/Grows`, esp. headers for overviews.
-/

public meta section
open Lean

namespace OAI.Tactic.Langlands.Grows

open Lean.Meta Lean.Elab Elab.Tactic Meta.Tactic

/-- Unfold this definition during grows. -/
register_label_attr grows_unfold

/--
Attempt an eventual growth comparison (EF size arithmetic on ℕ).
-/
syntax (name := growsTac) &"grows" (" +" &"check")?
  (" unfold" " [" ident,* "]")? (" [" term,* "]")? : tactic

/-- EF scales, by name so the tactic doesn't depend on the API file. -/
private def scales : NameSet := Id.run do
  let fields := #["t", "b", "h", "Q", "P", "H", "T", "r", "e", "tiny", "f"]
  return fields.foldl (fun s f => s.insert ((`OAI.Geometry.Langlands.EF.Scale).str f)) {}

@[tactic growsTac]
def evalGrows : Tactic := fun stx => do
  let `(tactic| grows $[+ check%$chk]? $[unfold [$ids,*]]? $[[$facts,*]]?) := stx
    | throwUnsupportedSyntax
  let goal ← getMainGoal
  goal.withContext do
    let more ← ((ids.map (·.getElems)).getD #[]).mapM fun id =>
      return ← realizeGlobalConstNoOverloadWithInfo id
    let attrs ← labelled `grows_unfold
    let unfoldSet := (attrs ++ more).foldl NameSet.insert scales
    let hs ← ((facts.map (·.getElems)).getD #[]).mapM fun f => do
      instantiateMVars (← withTheReader Term.Context (fun c => {c with errToSorry := false})
        (elabTermEnsuringType f none))
    if hs.any (·.hasExprMVar) then throwError "unresolved metavariables in hints"
    let type ← instantiateMVars (← goal.getType)
    -- Like many tactics, builds an Expr directly; we rely on the
    -- usual final Lean kernel check. Optional extra internal check
    -- for debugging (can be slower on large certificates).
    let pf ← withNewMCtxDepth <| withTransparency .all do
      let pf ← solve { unfoldSet } type hs
      if pf.hasExprMVar || pf.hasLooseBVars then throwError "grows failed to close term"
      if chk.isSome then Meta.check pf
      unless ← isDefEq (← inferType pf) type do throwError "grows: wrong type"
      return pf
    if ← goal.isAssignedOrDelayedAssigned then throwError "grows: goal already assigned"
    unless ← goal.checkedAssign pf do throwError "grows: assignment failed"
    replaceMainGoal []

end OAI.Tactic.Langlands.Grows
