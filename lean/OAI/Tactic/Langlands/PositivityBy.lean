module

public meta import Mathlib.Tactic.Positivity.Core

/-!
# A shortcut to registering positivity lemmas

Example:

```
def foo (x : Nat) := x+1
lemma foo_pos (x) : 0 < foo x := Nat.zero_lt_succ _
positivity_by foo _ using foo_pos
```

For constants that are manifestly **strictly** positive (no hypotheses).
Uses `apply` at reducible + instances transparency.
-/

public meta section

open Lean Meta Qq Mathlib.Meta.Positivity

namespace OAI.Tactic.Langlands

/-- A positivity extension that does `apply thm`. -/
def positivityBy (thm : Name) : PositivityExt where
  eval _ p? e :=
    match p? with
    | none => pure .none
    | some _ =>
      withNewMCtxDepth <| withReducibleAndInstances do
        let g ← mkFreshExprMVar q(0 < $e)
        unless (← g.mvarId!.applyConst thm).isEmpty do
          throwError "positivityBy: subgoals for {e} using {thm}"
        return .positive (← instantiateMVars g)

/-- Register a positivity lemma, with the given pattern as in `@[positivity]`. -/
macro "positivity_by " e:term " using " thm:ident : command => do
  let n := Lean.mkIdentFrom thm (thm.getId.appendAfter "_positivityExt")
  `(@[positivity $e] meta def $n : PositivityExt := positivityBy ``$thm)

end OAI.Tactic.Langlands
