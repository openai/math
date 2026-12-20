module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Search
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Congr
public import OAI.NumberTheory.EllipticRank.Oracle.Context

public meta section

namespace OAI.NumberTheory.RankCircuits.NSA.RichMeta
open Lean Meta Elab

register_option rich.diagnostics : Nat := {
  defValue := 14
  descr := "maximum number of nodes in the rich tactic's failure display"
}

/-- Summarize obstructions, emphasizing first-choice paths in the failure graph. -/
def failureReport (root : NodeId) : M MessageData := do
  let limit := rich.diagnostics.get (← getOptions)
  let mut queue : List (Nat × NodeId) := [(0,root)]
  let mut seen := #[]
  let mut report := m!"rich: unsolved; some blocked branches below\n\
    (first unmet dependency for matching rules; some failed matches)"
  repeat
    let (cost,i)::rest := queue | break
    queue := rest
    if seen.contains i then continue
    if seen.size == limit then
      report := report ++ m!"\n… (set_option rich.diagnostics {limit+20} for more)"
      break
    seen := seen.push i
    let n ← node i
    let mut msg := m!"\n[{i}] {n.goal}"
    let mut count := 0
    let mut errors := 0
    for a in n.attempts do
      if let some j := a.step.child? then
        msg := msg ++ m!"\n  {a.label} needs [{j}]"
        unless seen.contains j do
          let c := cost + 3*count + 1
          let (l,r) := queue.span fun p => p.1 ≤ c
          queue := l ++ (c,j)::r
          count := count+1
      else if let .failed why := a.step then
        if errors == 0 then
          msg := msg ++ m!"\n  × {a.label}: {why}"
          errors := 1

    report := report ++ (← inScope n.scope (addMessageContext msg))
  return report ++ "\n(set_option trace.NSA.rich true for trace)"

def baseMethods : Methods where
  transfer p := p == ``Boxed || p == ``IsPredicate
  special goal :=
    if goal.isAppOf ``Knot.Open then some (Knot.methods (Knot.opened? goal)) else none
  extra goal g :=
    if g.pred == ``Knotted then Knot.methods (Knot.closed? goal g)
    else []

/-- Run the search at fresh metavariable depth and attempt to check the
result. The generated terms, not the search or internal checks, are
what's subject to kernel verification. -/
def solve (goal : Expr) (extras : Array Expr := #[]) : MetaM Expr :=
  withDefault <| withNewMCtxDepth do
    let db := ext.getState (← getEnv)
    let scope ← Scope.root db extras
    let k : M Expr := do
      let i ← intern 0 goal
      let some h ← search i | throwError (← failureReport i)
      freeze h
    let p ← (k {
      db, methods := baseMethods,
      frames := ({} : PersistentArray Frame).push { scope } } <&> Prod.fst)
    TransferMeta.validate p
    unless ← isDefEq (← inferType p) goal do throwError "rich: wrong result type"
    return p

end OAI.NumberTheory.RankCircuits.NSA.RichMeta
namespace OAI.NumberTheory.RankCircuits.NSA
open Lean Meta Elab Tactic

scoped syntax (name := richTac) &"rich"
  (ppSpace "[" term,* "]")? : tactic

@[tactic richTac] def evalRich : Tactic := fun stx => do
  let `(tactic| rich $[[$es,*]]?) := stx | throwUnsupportedSyntax
  let mut extras := #[]
  if let some es := es then
    for e in es.getElems do
      let h ← withMainContext <| withRef e do
        let x ← instantiateMVars (← elabTerm e none (mayPostpone := false))
        unless ← isProp (← inferType x) do throwError "expected a proof"
        for m in ← getMVars x do
          if (← m.getDecl).depth ≥ (← getMCtx).depth then
            throwError "unresolved parameter in rich hint: {mkMVar m}"
        pure x
      extras := extras.push h
  liftMetaTactic fun g => g.withContext do
    g.checkNotAssigned `rich
    let p ← RichMeta.solve (← instantiateMVars (← g.getType)) extras
    unless ← occursCheck g p do throwError "rich: occurs check failed"
    g.assign p
    return []
