module
public import Mathlib.Order.Filter.Basic
public meta import Lean.Elab.Tactic.Basic

/-!
# Working at a generic point

Shared tactic to organize asymptotic arguments in the project. Think
of it as `filter_upwards` with deferred choice of the filter sets,
or a little bit like working in a nonstandard extension (but **everything here
is just a finite intersection of filter sets**).

Use `generic_point i => ...` to prove a goal `∀ᶠ i in L, P i`. It introduces
`i`; continue proving `P i`. Later in the block, to use an eventual fact
`h : ∀ᶠ i in L, Q i` from the outer context:

* `have hi := event_here i h` gives `hi : Q i`.
* Alternatively use tactic `it_suffices_eventually i` on goal `Q i`; continue
  proving `∀ᶠ i in L, Q i` in the **outer** context.

Example (also import Mathlib.Order.Filter.AtTopBot.Basic):

```
open Filter

example : ∀ᶠ i : ℕ in atTop, ∀ᶠ j : ℕ in atTop, 1 ≤ j := by
  generic_point i =>
    generic_point j =>
      have hi := event_here i (eventually_ge_atTop 1)
      apply hi.trans
      it_suffices_eventually j
      exact eventually_ge_atTop i
```

## Usage details

* `generic_point i` focuses. Finish inside its block. Can nest.
* `event_here i (...)`: term in parentheses **elaborated back in the
  outer context**, where you started `generic_point i`. So beware
  shadowed names. Syntax like `event_here i h` for an identifier.
  Doesn't propagate expected type to the argument in general; make
  sure the event term can be elaborated.
* Use with a goal syntactically `∀ᶠ` and no unsolved metavariables;
  similarly for eventual facts. (Use `show` / `change` as necessary.)
* Calls must be in the active `generic_point` scope, with a local context
  extending the one it introduced. E.g., **avoid cases/revert/subst/clearing
  on the pre-block variables** (can break dependency/access). Prefer
  destructuring them before starting. Usually fine to do cases on variables
  introduced later. Don't rely on elaborate combinations with tactics
  that transform the local context.
* **Bind the result before passing to other tactics.** E.g.:
  `have hi := event_here i h; simp only [hi]`, **not** `simp only [event_here i h]`.
  As with anything assigning existing metavariables, don't use inside
  arguments to tactics which may postpone, use temporary metavariable state,
  discard assignments, etc. E.g. the second form with `simp` can cause kernel
  errors (`simp` elaborates lemmas in temporary state and can discard
  assignments needed to typecheck them). Likewise don't use
  `it_suffices_eventually` (or automation using this API) inside such arguments.
* Slot count: by default 64 calls for the given generic point; can set
  with e.g. `generic_point 128 i => ...`.
* If other trouble interacting with tactics, try moving calls earlier.
  Ultimately you can always use `filter_upwards` explicitly.

## Implementation

Improvement on proving many local estimates as lemmas just to thread
them through `filter_upwards` at the beginning. This tactic works by
preallocating a pool of holes (metavariables for events, i.e., sets
bundled with proofs of filter membership) and doing a `filter_upwards` with
their intersection. Inside the block, we have a local proof (marked
implementation detail) of membership of `i` in that event. To
`event_here` one of our events we assign a free slot and project.
The metavariable mechanism checks scope, plus of course kernel
checking of final proofs.

Storage: balanced binary tree of slots; left child of root is a reserved
slot used for querying the outer scope. Internal tactics inspect this tree to
find the scope and to locate free slots. See `getGenericPoints`,
`Generic.inOuterCtx`, `Generic.takeEvent`.
-/

namespace OAI.NumberTheory.Transcendence.Shared.GenericPoint

public section

open Filter

universe u

namespace Internal

@[expose] section

/-- Data in a single slot, or the combined data of a tree of slots. -/
structure Event {α : Type u} (l : Filter α) where
  predicate : α → Prop
  proof : l.Eventually predicate

variable {α : Type u} {l : Filter α}

abbrev Event.merge (left right : Event l) : Event l where
  predicate i := left.predicate i ∧ right.predicate i
  proof := left.proof.and right.proof

abbrev Event.empty : Event l where
  predicate _ := True
  proof := Eventually.of_forall (fun _ => True.intro)

/-- This one-field wrapper is the marker in the tactic's local context. -/
structure At (events : Event l) (i : α) : Prop where
  holds : events.predicate i

/-- The entry point rule. -/
theorem enter {p : α → Prop} (events : Event l)
    (proof : ∀ i, At events i → p i) : l.Eventually p :=
  events.proof.mono fun i hi => proof i ⟨hi⟩

/-- Like `id`. Keeps the event input syntactically in the returned proof term
(e.g. for metavariable collection). -/
theorem here {p : α → Prop} (_ : l.Eventually p) (i : α) (h : p i) : p i :=
  h

end

end Internal

meta section

open Lean Meta Elab Tactic
open Internal

/-- The state for one generic point.

Usable only within the body of a `generic_point` tactic, in an extension
of the context introduced by that tactic. -/
structure Generic where
  α : Expr
  filter : Expr
  i : Expr
  marker : Expr
  universeLevel : Level
  /-- A metavariable whose declaration captures the outer local context. -/
  outer : MVarId

/-- The markers in the local context, normally one for each enclosing
`generic_point` scope, innermost last. Markers that don't have the
expected shape (e.g. after changes to the outer context) are skipped. -/
def getGenericPoints : MetaM (Array Generic) := do
  let mut gs := #[]
  for decl in ← getLCtx do
    if decl.kind == .implDetail then
      let tp := decl.type.consumeMData
      if tp.isAppOfArity ``Internal.At 4 then
        let events := tp.getArg! 2
        unless events.isAppOfArity ``Event.merge 4 do continue
        let .mvar m := events.getArg! 2 | continue
        let d ← m.getDecl
        unless d.lctx.isSubPrefixOf (← getLCtx) do continue
        unless d.type.isAppOfArity ``Event 2 do continue
        let u := d.type.getAppFn.constLevels!.head!
        gs := gs.push ⟨d.type.getArg! 0, d.type.getArg! 1, tp.getArg! 3, decl.toExpr, u, m⟩
  return gs

private def asEventually (ty : Expr) : MetaM (Level × Expr × Expr × Expr) := do
  let some e ← whnfUntil ty ``Filter.Eventually
    | throwError "Expected an `∀ᶠ` proposition, got{indentExpr ty}"
  return (e.getAppFn.constLevels!.head!, e.getArg! 0, e.getArg! 2, e.getArg! 1)

private def assign (goal : MVarId) (val : Expr) : MetaM Unit := do
  unless ← isDefEqD (← goal.getType) (← inferType val) do
    throwError "Unexpected type in generic_point; did the local context change?"
  unless ← goal.isAssignable do
    throwError "Cannot assign in generic_point; in temporary metavariable context?"
  if ← goal.isAssignedOrDelayedAssigned then
    throwError "Already assigned in generic_point"
  unless ← goal.checkedAssign val do
    throwError "Failed assigning in generic_point; check scope and dependencies"

private partial def tree (merge : Expr) (slots : Array Expr) (lo hi : Nat) : Expr :=
  if hi ≤ lo + 1 then slots[lo]!
  else
    let mid := (lo + hi) / 2
    mkApp2 merge (tree merge slots lo mid) (tree merge slots mid hi)

private def allocate (u : Level) (α l : Expr) (n : Nat) :
    MetaM (MVarId × Expr × MetaM Unit) := do
  unless 1 ≤ n && n ≤ 4096 do
    throwError "Number of generic_point slots must be between 1 and 4096"
  let merge := mkApp2 (mkConst ``Event.merge [u]) α l
  let ty := mkApp2 (mkConst ``Event [u]) α l
  let empty := mkApp2 (mkConst ``Event.empty [u]) α l
  let slots ← (Array.range n).mapM fun _ => mkFreshExprSyntheticOpaqueMVar ty
  let anchor ← mkFreshExprSyntheticOpaqueMVar ty
  let root := mkApp2 merge anchor <| tree merge slots 0 slots.size
  let finalize := do
    for s in slots.push anchor do
      unless ← s.mvarId!.isAssignedOrDelayedAssigned do
        s.mvarId!.withContext do
          assign s.mvarId! empty
  return (anchor.mvarId!, root, finalize)

/-- Refine an eventually goal to the goal for a generic point.
Call the returned action after use to fill unused slots. -/
def startGeneric (goal : MVarId) (name : Name) (n : Nat := 64) :
    MetaM (Generic × MVarId × MetaM Unit) :=
  goal.withContext do
    let (u, α, l, p) ← asEventually (← goal.getType)
    let (anchor, events, finalize) ← allocate u α l n
    withLocalDeclD name α fun i => do
      let ty := mkApp4 (mkConst ``Internal.At [u]) α l events i
      withLocalDecl (← mkFreshUserName `genericMarker) .default ty (kind := .implDetail) fun marker => do
        let sub ← mkFreshExprSyntheticOpaqueMVar ((mkApp p i).headBeta) (← goal.getTag)
        let k ← mkLambdaFVars #[i, marker] sub
        assign goal <| mkApp5 (mkConst ``enter [u]) α l p events k
        return (⟨α, l, i, marker, u, anchor⟩, sub.mvarId!, finalize)

namespace Generic

-- Find an unused leaf, and the path extracting its fact.
private partial def unused? (events proof : Expr) :
    MetaM (Option (MVarId × Expr)) := do
  if events.isAppOfArity ``Event.merge 4 then
    checkSystem "generic_point"
    if let some result ← unused? (events.getArg! 2) (.proj ``And 0 proof) then
      return some result
    unused? (events.getArg! 3) (.proj ``And 1 proof)
  else
    if let .mvar m := events then
      if !(← m.isAssignedOrDelayedAssigned) then return some (m, proof)
    return none

private def slot (g : Generic) : MetaM (MVarId × Expr) := do
  -- Look at the actual local declaration rather than a normalized type.
  let decl ← g.marker.fvarId!.getDecl
  let tp := decl.type.consumeMData
  unless tp.isAppOfArity ``Internal.At 4 do throwError "Missing generic_point marker"
  let events := tp.getArg! 2
  unless events.isAppOfArity ``Event.merge 4 &&
         events.getArg! 2 == mkMVar g.outer && tp.getArg! 3 == g.i do
    throwError "Malformed generic_point marker"
  let proof := Expr.proj ``And 1 (.proj ``Internal.At 0 g.marker)
  let some result ← unused? (events.getArg! 3) proof
    | throwError "No generic_point slots available. Out of scope, altered context (e.g., cases on outer variables), or need larger explicit limit?"
  unless (← result.1.getDecl).lctx.isSubPrefixOf (← getLCtx) do
    throwError "generic_point context mismatch"
  return result

/-- Local context just outside the generic scope. -/
def outerLCtx (g : Generic) : MetaM LocalContext := do
  return (← g.outer.getDecl).lctx

/-- Run an action in the context just outside this generic scope. The action
must only use expressions valid in that context. -/
def inOuterCtx {m : Type → Type} [Monad m] [MonadControlT MetaM m]
    {α : Type}
    (g : Generic) (x : m α) : m α :=
  g.outer.withContext x

/-- Type of an eventually-claim given its predicate (in the outer context). -/
def mkEventually (g : Generic) (p : Expr) : Expr :=
  mkApp3 (mkConst ``Filter.Eventually [g.universeLevel]) g.α p g.filter

/-- From a proof of `∀ᶠ i, P i` in the outer context, deduce `P i` at the
generic point in the current context. -/
def takeEvent (g : Generic) (h : Expr) : MetaM Expr := do
  let (_, α, l, p) ← asEventually (← inferType h)
  unless (← isDefEqD g.α α) && (← isDefEqD g.filter l) do
    throwError "generic_point: filter mismatch"
  let (m, fact) ← slot g
  let us := [g.universeLevel]
  let event := mkApp4 (mkConst ``Event.mk us) α l p h
  assign m event
  return ← mkExpectedTypeHint
    (mkApp6 (mkConst ``here us) α l p h g.i fact)
    ((mkApp p g.i).headBeta)

private def freshPredicate (g : Generic) : MetaM Expr :=
  mkFreshExprMVar (mkForall `i .default g.α (mkSort .zero))

/-- Try writing the given proposition as `p i` for a predicate `p` in the
outer context. Intended for propositions with no unsolved metavariables. -/
def liftProp (g : Generic) (q : Expr) : MetaM Expr := do
  unless ← isProp q do throwError "Expected a proposition"
  let p ← g.inOuterCtx (g.freshPredicate)
  unless (← isDefEqD (mkApp p g.i) q) && (← p.mvarId!.isAssigned) do
    throwError "Could not lift proposition out of generic_point scope (local dependency?)"
  instantiateMVars p

end Generic

private def resolveGeneric (id : Syntax) : TermElabM Generic := do
  if let some x := (← getLCtx).findFromUserName? id.getId then
    if let some g := (← getGenericPoints).find? (fun g => g.i == x.toExpr) then
      return g
  throwErrorAt id "Expected generic point from enclosing generic_point (check context)"

open Lean.Parser.Tactic

/-- Like `filter_upwards`, but permits deferring the choice of
eventual facts to use. See module doc. -/
syntax (name := genericPoint) "generic_point " (num ppSpace)? ident " => " tacticSeq : tactic

@[tactic genericPoint, incremental]
def evalGenericPoint : Tactic := fun stx =>
  focusAndDone do
    let id := stx[2]
    let n := if stx[1].isNone then 64 else stx[1][0].isNatLit?.getD 64
    let (g, sub, finalize) ← startGeneric (← getMainGoal) id.getId n
    setGoals [sub]
    sub.withContext do
      Term.addLocalVarInfo id g.i
    Term.withNarrowedArgTacticReuse 4 evalTactic stx
    finalize

/-- Inside `generic_point i`, get proof at `i` from an eventually
proof (term elaborated back in the *outer* context of `generic_point i`).
Bind with `have` before passing to other tactics; see module doc for restrictions. -/
elab:max "event_here " id:ident ppSpace h:term:max : term => do
  let g ← resolveGeneric id
  let hx ← g.inOuterCtx do
    let p ← g.freshPredicate
    Term.elabTermEnsuringType h (some <| g.mkEventually p)
  g.takeEvent hx

/-- Inside `generic_point i`, reduce a goal to the corresponding eventual
statement (in the *outer* context). Intended for goals with no unsolved metavariables.
See module doc for usage restrictions. -/
elab "it_suffices_eventually " id:ident : tactic => withMainContext do
  let goal ← getMainGoal
  let g ← resolveGeneric id
  let p ← g.liftProp (← goal.getType)
  let h ← g.inOuterCtx (mkFreshExprSyntheticOpaqueMVar (g.mkEventually p))
  assign goal (← g.takeEvent h)
  replaceMainGoal [h.mvarId!]

end

end

end OAI.NumberTheory.Transcendence.Shared.GenericPoint
