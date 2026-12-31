module

public import Mathlib.Order.Filter.Basic

/-!
# Prove eventually, with delayed requests

```lean
-- goal: ∀ᶠ n in l, Target n
evas n =>
  ...
  have h : P n := by evuse myLemma  -- lemma holds eventually
  ...
  have : Q n := by
    evprove =>
      -- back to the context before evas, prove: ∀ᶠ n in l, Q n
      ...
```

Implementation: a fixed supply of tickets in the local context, one for each
eventual assumption to be used. When the proof is complete, transfer the
actual tickets used to the left of arrows and discharge them by the eventual
proofs provided.

Restrictions (if problems, collect requests earlier):
* Avoid operations reverting/clearing/transmuting hypotheses of the
  initial context, or changing the introduced variable, before requests.
  Avoid `clear *` etc.
* Avoid goals with metavariables when entering. The body has to fully
  solve the goal. For a request, its type abstracted over the introduced
  variable should make sense in the original context (also tries
  zeta-reducing for `let`s, but not reverting hypotheses automatically).
  Its proof also has to be completed on the spot.
* Default 16 tickets; can change: `evas 4 n => ...`.
-/

@[expose] public section

namespace OAI.Tactic.Langlands.Evas

open Filter

variable {α : Type*}

structure Bundle (l : Filter α) where
  p : α → Prop
  eventually : ∀ᶠ x in l, p x

def trivialBundle (l : Filter α) : Bundle l :=
  ⟨fun _ => True, Eventually.of_forall fun _ => trivial⟩

variable {l : Filter α}

structure Ticket (b : Bundle l) (x : α) : Prop where
  out : b.p x

def cons (b : Bundle l) (q : α → Prop) := fun x => Ticket b x → q x

theorem discharge (b : Bundle l) (q : α → Prop)
    (h : l.Eventually (cons b q)) : ∀ᶠ x in l, q x :=
  (b.eventually.and h).mono fun _ ⟨a, f⟩ => f ⟨a⟩

theorem init (l : Filter α) (q : α → Prop) (h : ∀ x, q x) :
    ∀ᶠ x in l, q x := Eventually.of_forall h

end OAI.Tactic.Langlands.Evas

end

public meta section

namespace OAI.Tactic.Langlands.Evas

open Lean Meta Elab Elab.Tactic Meta.Tactic

private def withTickets (x : Expr) (k : Array Expr → TacticM Expr) :
    List Expr → Array Expr → TacticM Expr
  | [], ts => k ts
  | b :: bs, ts => do
    let ty ← mkAppM ``Ticket #[b, x]
    withLocalDecl (← mkFreshUserName `ticket) BinderInfo.default ty (kind := .implDetail)
      fun t => withTickets x k bs (ts.push t)

private def solveAt (s : Syntax) (type : Expr) : TacticM Expr := do
  let g ← mkFreshExprSyntheticOpaqueMVar type
  let left ← evalTacticAt s g.mvarId!
  unless left.isEmpty do throwError "unsolved goals:\n{goalsToMessageData left}"
  instantiateMVars g

/-- Prove eventually; see `OAI.Tactic.Langlands.Evas`. -/
elab "evas " n:(num)? x:ident " => " body:tacticSeq : tactic =>
  closeMainGoalUsing `evas fun ty _ => do
    let ty ← instantiateMVars ty
    unless ty.isAppOfArity ``Filter.Eventually 3 do
      throwError "expected an eventual goal"
    let #[α, q, l] := ty.getAppArgs | unreachable!
    let trivialBundle ← mkAppM ``trivialBundle #[l]
    let bundles ← (Array.range ((n.map (·.getNat)).getD 16)).mapM fun _ => do
      mkFreshExprSyntheticOpaqueMVar (← inferType trivialBundle)
    withLocalDeclD x.getId α fun x => do
      let goal := (mkApp q x).headBeta
      let closeProof (tickets : Array Expr) : TacticM Expr := do
        let pf ← solveAt body goal
        for b in bundles do
          let g := b.mvarId!
          unless ← g.isAssignedOrDelayedAssigned do
            unless ← g.checkedAssign trivialBundle do throwError "cannot fill unused ticket"
        let pf ← instantiateMVars pf
        -- skip unused tickets (conservative with metavariables)
        let fvs := collectFVars {} pf
        let keep (t : Expr) := pf.hasExprMVar || fvs.fvarSet.contains t.fvarId!
        let tickets := tickets.filter keep
        let mut target := q
        let mut steps := #[]
        for t in tickets.reverse do
          let ty ← instantiateMVars (← inferType t)
          let b := ty.getAppArgs[2]!
          steps := steps.push (b, target)
          target ← mkAppM ``cons #[b,target]
        let mut h ← withTransparency .all <| mkAppM ``init
          #[l,target, ← mkLambdaFVars (#[x] ++ tickets) pf]
        for (b, p) in steps.reverse do
          h ← mkAppM ``discharge #[b, p, h]
        return h
      withTickets x closeProof bundles.toList #[]

private def findTicket : TacticM (Expr × Expr × Expr × MVarId) := do
  let mut last : Option Expr := none
  for d in (← getLCtx).getFVarIds.reverse do
    let decl ← d.getDecl
    unless decl.isImplementationDetail && decl.type.isAppOfArity ``Ticket 4 do continue
    let #[_, l, b, x] := decl.type.getAppArgs | unreachable!
    if last.any (· != x) then break
    last := some x
    let .mvar g := b | continue
    if ← g.isAssignedOrDelayedAssigned then continue
    unless x.isFVar do throwError "ticket argument changed"
    unless ← g.isAssignable do throwError "ticket read-only here"
    return (decl.toExpr, l, x, g)
  throwError "no tickets available (increase slots in evas?)"

/-- Make a request within `evas`. -/
elab "evprove " "=> " body:tacticSeq : tactic =>
  closeMainGoalUsing `evprove fun ty _ => do
    let (t, l, x, g) ← findTicket
    let lctx := (← g.getDecl).lctx
    let ok (e : Expr) := !e.hasAnyFVar fun f => !lctx.contains f
    let ty ← instantiateMVars ty
    let ok0 (e : Expr) := !e.hasAnyFVar fun f => f != x.fvarId! && !lctx.contains f
    let type ← if ok0 ty then pure ty else zetaReduce ty
    let p ← mkLambdaFVars #[x] type
    let l ← instantiateMVars l
    if !ok p || !ok l || p.hasExprMVar then
      throwError "cannot move request to initial context"
    g.withContext do
      let pf ← solveAt body (← mkAppM ``Filter.Eventually #[p, l])
      let b ← withTransparency .all <| mkAppM ``Bundle.mk #[p, pf]
      unless ← isDefEq (← g.getType) (← inferType b) do
        throwError "ticket type changed"
      if (← g.isAssignedOrDelayedAssigned) || !(← g.checkedAssign b) then
        throwError "cannot use ticket"
    let val ← mkAppM ``Ticket.out #[t]
    unless ← isDefEq (← inferType val) ty do throwError "request mismatch"
    return val

macro "evuse " h:term : tactic => `(tactic| evprove => exact $h)

end OAI.Tactic.Langlands.Evas
