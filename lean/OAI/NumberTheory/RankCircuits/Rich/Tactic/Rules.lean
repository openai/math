module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Scope

public meta section

namespace OAI.NumberTheory.RankCircuits.NSA.RichMeta
open Lean Meta Elab

structure Candidate where
  priority : Nat
  label : MessageData
  /-- Return none = doesn't match (quiet); exception = diagnostic. -/
  try? : MetaM (Option Plan)

/-- Hooks filled in `Rich`: extra family candidates, special goals
(both for small-kernel congruence) and transfer-style unfolding. -/
structure Methods where
  extra : Expr → Family → List Candidate := fun _ _ => []
  special : Expr → Option (List Candidate) := fun _ => none
  transfer : Name → Bool := fun _ => false

def finish? (r : Raw) (goal : Expr) (g? : Option Family)
    (now : Bool := false) (compact := false) : MetaM (Option Plan) := do
  unless ← unify r.out goal g? r.help compact do return none
  r.instances
  let p ← r.close
  return if now && p.arity != 0 then none else some p

def lemmas (db : Database) (goal : Expr) (g? : Option Family)
    (rules : List (Pattern × Nat × Name)) : List Candidate :=
  rules.map fun (_,prio,n) => ⟨prio,m!"{n}",withReducibleAndInstances do
    unless (← getEnv).contains n do return none
    finish? (← rawConst db n) goal g?⟩

/-- Direct matches to local rules; also match facts after a pullback
(`rich_pull`; e.g., local `Penalty f` can help prove
`Penalty (fun i => f (g i))`). -/
def hypotheses (db : Database) (goal : Expr) (g? : Option Family)
    (rules : List (Pattern × Nat × Hyp)) (compact := false) : List Candidate :=
  rules.flatMap fun (_,_,h) =>
    let direct : Candidate := {
      priority := if h.extra then 50000 else if h.bare then 40000 else 20000
      label := m!"{h.term}"
      try? := withReducibleAndInstances do
        finish? (← rawLocal db h.term) goal g? (!h.extra && g?.isNone) compact
    }

    let pull? := do
      let g ← g?
      unless h.bare do none
      let (n,k) ← db.pull.find? g.pred
      return {
        priority := 30000
        label := m!"pullback of {h.term}"
        try? := withReducibleAndInstances do
          unless (← getEnv).contains n do return none
          let r ← rawConst db n
          unless ← r.set db k h.term do return none
          finish? r goal g? (compact := compact)
      : Candidate}
    direct :: pull?.toList

def familyChange (goal : Expr) (g : Family) (point : Expr) : Option Plan :=
  if g.point == point then none
  else some ⟨mkLambda `h .default (g.toGoal goal point) (.bvar 0),1⟩

/-- Head reduction (not recursive descent).
Local lets and tagged definitions are moderately high priority. -/
def reduceC (db : Database) (goal : Expr) (g : Family)
    (transfer : Bool) : List Candidate :=
  let explicit : Candidate := {
    priority := 750
    label := "zeta / [rich_unfold]"
    try? := do
      let e := g.point
      if let .fvar id := e.getAppFn then
        if let some v := (← id.getDecl).value? then
          return familyChange goal g (mkAppN v e.getAppArgs)
      if let some t ← delta? e db.unfold.contains then
        return familyChange goal g t
      return none
  }

  let weak : Candidate := {
    priority := 400
    label := if transfer then "internal / reduce" else "reducible"
    try? := withLocalDeclD `i g.idx fun i => do
      let e := g.point.instantiate1 i
      let t ← if transfer then do
          match ← TransferMeta.unfolded? e with
          | some v => pure v
          | _ => TransferMeta.weak e
        else withReducible <| whnf e
      return familyChange goal g (t.abstract #[i])
  }
  [explicit,weak]

def sideRules (db : Database) (s : Scope) (goal : Expr) : MetaM (List Candidate) := do
  let fallback : List Candidate := [
    {
      priority := 1
      label := "typeclasses"
      try? := do
        unless (← isClass? goal).isSome do return none
        if let .some x ← trySynthInstance goal then return some ⟨← freeze x,0⟩
        return none
    },
    {
      priority := 0
      label := "assumption"
      try? := withReducibleAndInstances do
        for (h,_) in s.hyps do
          if ← isDefEq (← inferType h) goal then return some ⟨← freeze h,0⟩
        return none
    }
  ]
  let some pred := goal.getAppFn.constName? | return fallback
  let p ← sidePattern pred goal
  return hypotheses db goal none (s.side.find p) ++ lemmas db goal none (db.side.find p)
    ++ fallback

def etaHyps (db : Database) (s : Scope) (goal : Expr) (g : Family) :
    MetaM (List Candidate) := do
  let new? ← compact? g.point
  let g : Family := { g with point := new?.getD g.point }
  let p := familyPattern g.pred g.point
  let shortened := hypotheses db goal g (s.compact.find p) true
  if new?.isSome then return hypotheses db goal g (s.family.find p) ++ shortened
  return shortened

/-- Prioritized candidates at this goal, after introduction steps and
legality special case (`Search`). Only generate a plan if the DFS
does get to the candidate. -/
def candidates (db : Database) (methods : Methods) (s : Scope)
    (goal : Expr) (g? : Option Family) : MetaM (List Candidate) := do
  if let some cs := methods.special goal then return cs
  let l ← if let some g := g? then
      let p := familyPattern g.pred g.point
      pure <| hypotheses db goal g? (s.family.find p) ++
        (← etaHyps db s goal g) ++
        lemmas db goal g? (db.family.find p) ++
        reduceC db goal g (methods.transfer g.pred) ++ methods.extra goal g
    else sideRules db s goal
  return l.mergeSort fun a b => a.priority ≥ b.priority
