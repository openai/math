module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Tactic.Attribute

/-!
# pt tactics: guide

Tactics for algorithm proofs. Adapted from OAI.NumberTheory.Transcendence.Eff.Tactic.

* `public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Tactic` for the tactic itself. No algorithm
  library yet (e.g., you won't find Nat addition). The library of effective
  operations on basic data types is in later files.
* `open OAI.NumberTheory.Transcendence.PeriodRelations.Polytime`
* Goals:
  * `CanPT (ALLP ... , A ⟶ₚ INPUTP ... , B)` means a uniform algorithm (ALLP
    parameters hidden) given prerequisites (A and inputs), achieving B.
    Often B = `Get x` (produces x) or `FINDP x, p x` (produces an x satisfying p).
* Be careful about uniformity in your *statements*. For example, to use a
  lemma on lists of elements of α in algorithms uniform in α (say you
  want to use it with `Fin n` with n variable), you'd want to put α (and
  its PRep) in an `ALLP`, not a lemma parameter. Parameters global to the
  whole algorithm, such as dependencies on assembly nodes, can just be
  lemma parameters.

## Overview

The basic automated tactic is `pt`. E.g., given a known algorithm
(`@[pt_rule]` lemma) for addition in your type, it should know how
to compute terms using addition.
The intended usage is to automate repetitive parts (e.g., producing terms
built out of known effective operations) while manually handling more
creative steps (existentials, proofs of specifications, considering cases,
or occasional manual invocation of algorithm lemmas).

You can start working manually on a pt goal by using `pt_start`, or
just start using the tactics below which will take care of this first step.
The goals while working on an algorithm look like

```
⊢ Runs ⋯ ⋯ ⋯ ⋯ B
```

(program hole and environment hidden unless `pp.explicit`). Read
as "solve B"; call this goal B for short. You can also have Runs hypotheses,
"algorithm hypotheses" carrying solutions in your current context.
`pt` uses these automatically (often you don't even need to name them!).

## Manual tactics

* `pt_intro a b c`: introduce binders, one name each (or `_`).
  * ALLP or arrow. With arrow you get an algorithm hypothesis.
  * INPUTP: also introduces an algorithm hypothesis
    for the input; if desired can name both, with `(x,h)` *instead* of
    just `x`.
* `pt_use t`: for SOMEP or FINDP. For FINDP, leaves goal to compute t
  and then goal to prove correctness. Can use explicit holes
  (further goals, at the front).
* `pt_split`: for ∧ₚ or ⋏ₚ or Ensure. For Ensure, algorithm first then correctness.
* `pt_cases h : p`: algorithmic branch. Three goals: decide p,
  original goal assuming p, original goal assuming ¬p.
* `pt_true`, `pt_false`: for a decision problem (Get on proposition),
  answer true / false and leave goal to justify.

* `pt_abort`: change algorithm goal into proof obligation of False.
  Use instead of `exfalso` on algorithm goals!
* `pt_have alg : A`: intermediate task. Leaves goal A, then continue with
  the original goal, with algorithm hypothesis alg (name optional).
  `pt_suffices` reverses the goals.
* `pt_obtain x hx : FINDP x, p x`: like `pt_have` but in the continuation
  you get x, hx : p x, and an algorithm for x.
  Can also write `pt_obtain x hx (alg) : ...` to name the algorithm hypothesis.
  More generally, use one name (or `_`) per SOMEP/ensure layer you want to extract.
* `pt_change A`: change to defeq task A; can also use `at` an algorithm hypothesis.
* You can also just rewrite, as with any Lean goal (but see caveats below).
* `pt_via v`: to produce x, instead produce v and prove v = x.
* `pt_rep`: unfold representation in goal `Get x`. Can also use `at` hypothesis.
  Generally the tactics using specific shapes of tasks also unfold through
  representations. But automation (`pt`) is on a much shorter leash,
  preferring to use a database of effective operations.

## Applying lemmas

* `pt_apply L`, where L is a proof of CanPT (can also have leading
  ordinary ∀s) or an algorithm hypothesis.
  Like `apply`, tries to match the conclusion with the task, specializing
  at ALLPs and arrows. Leaves subgoals: leftover holes/parameters,
  then algorithm goals from arrow applications, in order.
* `pt_apply L x y`: first specialize at the given arguments.
  These are *task-level arguments*, for ALLPs (or INPUTPs).
  If L itself has lemma parameters, can supply them in parentheses,
  like `pt_apply (lemmaName α) x y`.

* `pt_have h := L x y`: specialize, add as algorithm hypothesis h
  (name optional). Leaves subgoals as above, then continuation.
  **Consumes trailing arrows and instance args.**
* `pt_obtain x hx := L ...`: specialize and obtain, as above.
  E.g., if h is already an algorithm hypothesis for FINDP,
  use `pt_obtain x hx := h`.
* More on the argument sequence syntax (all three tactics):
  * Arrows are passed over automatically (subgoals). Instance binders
    (`[...]` in ALLP) are passed over. For other ALLPs give an argument
    or `_`.
  * `(α := t)` to skip to next binder named α. This is **in order**
    (after this, the next argument goes to a binder *after* α).
    Only intended for named quantifiers in lemma statements
    written with ALLP / INPUTP.
  * `(@ := t)` gives next argument even if instance.
  * `pt_fst`, `pt_snd`: skip to next ∧ₚ or ⋏ₚ, take component.
    `pt_body` similarly for Ensure (just task, no proof).
    `pt_arrow` explicitly skip up to and past an arrow.
    These can be used in the middle of argument lists as well.
  * End with `pt_stop` to prevent automatic further application.
  * Any leftover parameters of class type may be solved by instance search.

If matching fails, try more arguments, or framing an intermediate
task with `pt_have` (`:` form) before applying. Also take care that any
 *lemma parameters* like class arguments to the lemma live in the outer
context (see below).

## `pt`

Attempt to complete the algorithm goal. Best thought of as syntax-directed
typeclass-ish inference.

* Uses local algorithm hypotheses and local CanPT lemmas
  (hypotheses which after stripping leading ∀s are syntactically
  Runs / CanPT).

* Uses `@[pt_rule]` lemmas.
* Automatic introductions, ∧ₚ or ⋏ₚ splits. Can handle idle, and Nat-valued
  constants. With `Tables` imported, has table
  application/lambda fallback (disable with `(no_tables)`; `(eta)` enables
  more aggressive eta expansion).
* `pt [L, M]`: include extra lemmas (global names only).
  `pt only [L, M]` just those, no attribute lemmas (locals still used).
  `pt [-L]` disable.
* Optional config options before lemma list/`only`:
  * `(full)` match at default transparency instead of .instances (after indexing)
  * `(unfoldVal := d)` (where d a declaration name; repeatable):
    allow unfolding d at the head of *values* in Get tasks.
  * `(steps := N)`, `(depth := N)` change limits (default 1000, 100)
  * `(no_hoist)` disable floating through inputs
* Failure debugging: the error mentions some failing subgoals (look
  for the ones about your high-level operations). `set_option trace.PT true`
  for search trace; add `trace.PTMatch` for individual attempted rules
  (also useful for `pt_apply`). `pp.funBinderTypes` may help.

Attribute `@[pt_rule]`:

* Use on CanPT lemmas (possibly under ∀). Global or scoped
  attributes must be in the defining module, on public lemmas; make
  sure you have this module *publicly* imported. Can also use
  `attribute [local pt_rule] L`, e.g. on lemmas from another module
  (local attributes may be ignored in exporting contexts).
* Accepts priority (e.g. `@[pt_rule low]`); higher priority is tried first;
  also prioritizes more specific matches; locals first.
* Not designed to worry about efficiency of synthesized algorithms, or
  pin down which lemmas it relies on if multiple proofs are possible.
  E.g., if automation might use an unwanted assumption, make sure you're
  not even in a context containing it.

Good automation rules:

* The task conclusion (one of the conclusions after specializing ALLPs,
  passing through arrows and taking projections) should match goals
  you want to solve. Parameters, even ALLPs, should be inferable by matching,
  instance synthesis, or (for simple proofs) assumptions.
* Typical conclusions: `Get (operation ...)`, algorithm bundles (like
  `ringOps`), or other tasks with a head symbol.
* Make sure rules won't lead `pt` into infinite regress or lots of
  searching. Ideally just recurse on the structure of terms or types.
  Rules with a bare variable as conclusion, for example, aren't suitable.
  Consider `local` attributes or per-call lemma lists for rules with
  potential to cause problems in other contexts.
* Search is incomplete, by design. Some potential obstacles:
  * Syntactic mismatch (e.g., differences in how operations are written),
    transparency, incomplete unification.
  * Doesn't just unfold representations. For your
    types, add rules for the basic operations (including e.g. coercions).
  * If using named tasks (recommended over bare task expressions!), expect
    them to match other occurrences rather than raw expressions.
    It'll try the named task first, but can also unfold it for applying,
    projecting or introducing. For example, if you've defined
    `ops := ... ∧ₚ ...`, a lemma yielding `ops T` will be usable as such
    but also for any component. Exception, 'atoms' (not unfolded even on
    failure): Get, Little, ShortP, ShortTask, Fixed, Static, StaticHigh,
    Bits and `@[pt_atom]` task definitions. Also StaticFin and
    `@[pt_bundle]` tasks are not unfolded when compiling non-hypothesis
    lemmas to rules: get them as hypotheses first to use components.
  * For predictability, expose the definitions appearing in your
    `[pt_rule]` lemmas (`@[expose]`; not lemma proofs).
  * Generally intended for atomic or named conclusions. For an explicit
    structural conclusion like ∧ₚ or ⋏ₚ or arrow it might only use the
    specialized forms (even if the conclusion itself would match).
  * Index looks at task symbol, argument heads (even under lambdas)
    and one level of their argument heads. Designed to be tolerant with
    implicit type arguments (including reducible aliases) but may require
    e.g. using the same form of coercions as in lemmas.
  * Cycle detection, limits, memoization even of failures, floating
    subgoals that don't mention fresh inputs outside input contexts, etc.
* If needed, use the manual tactics to steer it.

## Important usage restrictions

Behind the scenes we're synthesizing an algorithm (by assigning program
metavariables), uniformly in any inputs and parameters. The outer context
is the one at the CanPT goal where this starts; only variables of that
context can be hardwired into the program. Hence:

* For lemmas you want to use, ensure their parameters (including class
  instances) can be resolved in the outer context. If not, make the
  lemma uniform in them (use ALLP).
* Avoid changing that outer context during synthesis. E.g., don't use
  cases/subst/revert/clear/etc. on variables from that context.
* When working on an algorithm goal, don't branch (e.g. cases on a sum
  type); there's a *single program hole* and you'd be trying to assign it
  twice! Use `pt_cases`. Destructuring e.g. a pair or subtype input is
  generally fine.
* Also don't leave program holes unfilled (e.g., use `pt_abort` before
  deriving a contradiction). Otherwise you can get unassigned metavariable
  errors at proof end.
* You can generally use ordinary rewriting etc. on a goal or hypothesis.
  But note it can rewrite inside a program (often not what you want),
  and beware of tactics that might close a goal unexpectedly, or unify
  metavariables. In particular, best avoid broad tactics like
  `simp_all` on algorithm goals.
* As with anything assigning existing metavariables, keep to ordinary
  tactic proofs—avoid complex interactions e.g. using in arguments to
  tactics that postpone elaboration, discard metavariable state, etc.

* Intended for goals and context without holes to solve for (other than
  the program slots themselves); similarly all universe params should be
  inferable. As usual, watch out when going outside this fragment. State
  can persist between branches of proof search, and e.g. `pt` does not
  track unsolved metavariables if a hole gets a partial assignment.
* Finally: for theorems about actual algorithms, pay attention to the
  representations and the promises in your statement. The framework
  is very flexible and can also express conditional or even vacuous
  claims. Make sure to discharge hypotheses; for endpoints prove I/O
  bridges to the actual encoding.

## Examples

```
open OAI.NumberTheory.Transcendence.PeriodRelations.Polytime

example : CanPT (INPUTP p : Prop, FINDP n : ℕ, n = 0 ↔ p) := by
  pt_intro p
  pt_cases h : p
  · pt -- decide
  · pt_use 0
    · pt
    · simp [h]
  · pt_use 1
    · pt
    · simp [h]

example :
    CanPT (ALLP Good : ℕ → ℕ → Prop,
      (INPUTP x, FINDP y, Good x y) ⟶ₚ
      INPUTP x, FINDP z, ∃ y, Good x y ∧ Good y z) := by
  pt_intro Good step x
  pt_obtain y hy := step x
  · pt
  pt_obtain z hz := step y
  · pt
  pt_use z
  · pt
  · exact ⟨y, hy, hz⟩

```

## Implementation guide, extending

* Steps.lean: synthesis steps, interface to goals, basic tactics.
* Rules.lean, Attr.lean: rule indexing and matching, attribute.
* This file: solver, application tactics.
* To use/extend the solver from other tactics, see `effTactic`,
  `Search.solveHole`, `Search.Hook`. Hooks allow extending the solver
  without changing its definition or calling out to tactic scripts
  during proof search.
-/

/-!
# pt proof search

The solver is a depth-first search. Atoms are handled by backward chaining;
if that doesn't work it may try some definitional expansions or application
decomposition. It also knows the introduction rules for arrows, uniform
quantifiers, and pairs. There is a hook for other (e.g., domain-specific)
tactics to extend it locally.

This is tuned for syntax-directed proof generation, not completeness. For
example there is cycle detection across extensions of the context, and
rule indexing and matching are deliberately conservative.
-/

public meta section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Tactic
namespace Search

open Lean Meta

structure Config extends MatchConfig where
  /-- Float closed tasks through inputs (heuristic: a rule needed for a task
  not mentioning x won't need x). -/
  hoist : Bool := true
  tables : Bool := true
  eta : Bool := false
  skip : Array Name := #[]
  maxSteps : Nat := 1000
  maxDepth : Nat := 100
  /-- Unfold these data definitions if stuck. -/
  unfoldValues : Array Name := #[]

/-- On a search for a function position in application decomposition, we
disable lambda introduction: this wouldn't help with the application we
came from, and is a loop risk. -/
structure Query where
  task : Expr
  intros : Bool
  deriving BEq, Hashable

structure Frame where
  env : Expr
  id : Nat
  localRules : RuleTree
  lctx : LocalContext
  instances : LocalInstances
  through : Bool

structure Context where
  config : Config
  globalRules : RuleTree
  frame : Frame
  parents : List Frame := []
  /-- Uniformity scope marker. -/
  slot : MVarId
  /-- Internal. May contain expressions from other local contexts! -/
  path : List Query := []

def Context.env (ctx : Context) : Expr := ctx.frame.env

def Context.localRules (ctx : Context) := ctx.frame.localRules

def newFrame (env : Expr) (id : Nat) (localRules : RuleTree) (through : Bool) :
    MetaM Frame :=
  return ⟨env, id, localRules, ← getLCtx, ← getLocalInstances, through⟩

/-- Internal (contains data across contexts). -/
structure State where
  memo : Std.HashMap (Nat × Expr) Evidence := {}
  failures : PersistentHashMap (Nat × Query) (List MessageData) := {}
  error : List MessageData := []
  nextFrame : Nat := 1
  steps : Nat := 0

abbrev SearchM := ReaderT Context (StateRefT State MetaM)
abbrev Result := Option Evidence
abbrev Solve := Expr → SearchM Result

/-- Extension hook. Called after rule search on a normalized task, before
fallbacks like unfolding or introductions.

`Solve` can be called recursively on a task (success returns evidence valid
at `Context.env`, program valid in `slot` context). Same contract for a hook.
Don't assign the slot; the top-level call will do that.

The search uses the ongoing metavariable state, even on failed branches; it
assumes this doesn't matter as the typical usage has no holes to solve for.
When recursing, keep the same context and metavariable scope: don't restore
state across a recursive call, etc. For extensions of the local context
use `inFrame`.

See also `viaRule`, `viaPlan`.
-/
abbrev Hook := Solve → Expr → SearchM Result

def noHook : Hook := fun _ _ => return none

def here : SearchM Expr :=
  return (← read).env

def uniform? (ev : Evidence) : SearchM Result := do
  ev.uniform? (← read).slot

def recordFailure (path : List MessageData) : SearchM Unit :=
  modify fun st => if st.error.isEmpty then { st with error := path } else st

def stuck (msg : MessageData) : SearchM Result := do
  trace[PT] "{msg}"
  recordFailure [← addMessageContext msg]
  return none

/-! ### Local rules -/

/-- Use hypotheses whose type syntactically ends with a pt claim. -/
partial def usable (ty : Expr) : Bool :=
  let ty := ty.consumeMData
  if ty.isForall then usable ty.bindingBody! else (claim? ty).isSome

def addHyp (rules : RuleTree) (hyp : Expr) : MetaM RuleTree := do
  let ty ← instantiateMVars (← inferType hyp)
  if usable ty then return addRules rules (← compileRules {} ty hyp)
  else return rules

def collectLocal : MetaM RuleTree := do
  let mut rules := {}
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      rules ← addHyp rules decl.toExpr
  return rules

/-- If recursing (or using the memo tables) in an extension of the local
context, enter with `inFrame`. Pass new hypotheses to be added to local
rules (if usable). Environment extends by zero or more `envMore`. -/
def inFrame {α : Type} (env : Expr) (hyps : Array Expr)
    (k : SearchM α) (through : Bool := false) : SearchM α := do
  let id := (← get).nextFrame
  modify fun st => { st with nextFrame := id + 1 }
  let mut rules := (← read).localRules
  for hyp in hyps do rules ← addHyp rules hyp
  let frame ← newFrame env id rules through
  withReader (fun ctx => { ctx with frame, parents := ctx.frame :: ctx.parents }) k

/-! ### Memoization and limits -/

private def fromMemo? (A : Expr) : SearchM Result := do
  let ctx ← read
  for frame in ctx.frame :: ctx.parents do
    if let some ev := (← get).memo[(frame.id, A)]? then
      return ← ev.weakenTo? frame.env ctx.env A
  return none

private def searching (q : Query) (go : SearchM Result) : SearchM Result := do
  if let some ev ← fromMemo? q.task then return some ev
  let ctx ← read
  if ctx.path.contains q then return ← stuck m!"cycle on {q.task}"
  if ctx.path.length >= ctx.config.maxDepth then
    return ← stuck m!"search depth exceeded on {q.task}"

  let key := (ctx.frame.id, q)
  let failures := (← get).failures
  if let some err := failures.find? key then
    recordFailure err
    return none
  if (← get).steps >= ctx.config.maxSteps then
    throwError "pt: exceeded {ctx.config.maxSteps} steps at{indentExpr q.task}"
  let parentErr := (← get).error
  modify fun st => { st with steps := st.steps + 1, error := [] }
  let r ← withReader (fun ctx => { ctx with path := q :: ctx.path }) go
  match r with
  | some ev =>
    -- Invalidate failures inside this successful search; they may have
    -- resulted from cycle detection, and now this node is known.
    modify fun st => { st with
      memo := st.memo.insert (ctx.frame.id, q.task) ev, failures, error := parentErr }
  | none =>
    let elt ← addMessageContext (.ofExpr q.task)
    modify fun st =>
      let err := elt :: st.error
      { st with failures := st.failures.insert key err,
                error := if parentErr.isEmpty then err else parentErr }
  return r

/-! ### Rule search -/

/-- Try a plan in the current context (passes subgoals through solve). -/
def viaPlan (solve : Solve) (p : Plan) : SearchM Result := do
  let env ← here
  let some src ← p.source? env | return none
  let some src ← uniform? src | return ← stuck "non-uniform rule use"
  let mut args := #[]
  for task in p.subgoals do
    let some ev ← solve task | return none
    args := args.push ev
  return some (← p.build env src args)

def viaRule (solve : Solve) (rule : Rule) (target : Expr) : SearchM Result := do
  if let .attributeRule name _ := rule.origin then
    if (← read).config.skip.contains name then return none
  let cfg := (← read).config.toMatchConfig
  let some p ← rule.plan? cfg target | return none
  trace[PT] "match: {rule.label}"
  viaPlan solve p

/-- Query rules matching a (normalized) expression's keys, in solver
priority order. Local rules come first. -/
def lookup (A : Expr) : SearchM (Array Rule) := do
  let ctx ← read
  let path ← Index.encode { locals := ← getLCtx, pattern := false } A
  let l := (Index.lookup ctx.localRules path).mergeSort Rule.before
  let g := (Index.lookup ctx.globalRules path).mergeSort Rule.before
  return l ++ g

def viaRules (solve : Solve) (A : Expr) : SearchM Result := do
  for rule in ← lookup A do
    if let some ev ← viaRule solve rule A then return some ev
  return none

/-! ### Introductions -/

/-- Try built-in introduction. -/
def viaIntro (solve : Solve) (intros : Bool) (shape : Form) : SearchM Result := do
  let env ← here
  match shape with
  | .idle => return some (← Evidence.idle env)
  | .all scope true =>
    unless intros do return none
    let through ← if (← read).config.hoist then
        do pure (!(← isProp scope.α) && (← isClass? scope.α).isNone)
      else pure false
    withLocalDecl scope.name scope.bi scope.α fun x => do
      let .arrow A B ← form (scope.atArg x) | throwError "expected input arrow"
      withArrow env A `algorithm fun env' t h => inFrame env' #[x, h] (through := through) do
        let some ev ← solve B | return none
        return some (← (← ev.arrowIntro env A B t h).allIntro x)
  | .all scope false =>
    unless intros do return none
    withLocalDecl scope.name scope.bi scope.α fun x => inFrame env #[x] do
      let some ev ← solve (scope.atArg x) | return none
      return some (← ev.allIntro x)
  | .arrow A B =>
    withArrow env A `algorithm fun env' t h => inFrame env' #[h] do
      let some ev ← solve B | return none
      return some (← ev.arrowIntro env A B t h)
  | .both A B =>
    let some a ← solve A | return none
    let some b ← solve B | return none
    return some (← Evidence.pair env A B a b)
  | .pack A B =>
    let some a ← solve A | return none
    let some b ← solve B | return none
    return some (← Evidence.pack env A B a b)
  | .ensure p A =>
    let some h ← (← read).config.discharge p | return none
    let some ev ← solve A | return none
    return some (← ev.ensure env p A h)
  | .some .. | .atom => return none

/-! ### Application decomposition -/

/-- Build a plan from a CanPT theorem, specializing ALLP binders.
Only traverses syntactic ALLP, INPUTP and arrows. -/
partial def specialize (args : List Expr) (lemmaProof : Expr) : MetaM Plan := do
  let some c ← reduceClaim? (← inferType lemmaProof) | throwError "expected CanPT"
  loop args { claim := c, proof := lemmaProof, result := c.task }
where
  loop (args : List Expr) (p : Plan) : MetaM Plan := do
    match ← form p.result.headBeta with
    | .arrow a b => loop args (p.more (.arg a b) b)
    | .all scope _ =>
      let arg :: args := args | return p
      loop args (p.more (.spec arg) (scope.atArg arg))
    | _ =>
      if !args.isEmpty then throwError "not enough ALLP binders" else return p

structure TableInfo where
  u : Level
  v : Level
  args : List Expr -- α β [rep α] [rep β]

/-- Synthesizes reps for the domain & codomain if available. -/
private def tableInfo (ty : Expr) : MetaM (Option TableInfo) := withDefault do
  -- allow e.g. Matrix
  let .forallE n α β _ ← whnf ty | return none
  let some u := (← getLevel α).dec | return none
  let .some i ← trySynthInstance (mkApp (mkConst ``PRep [u.succ]) α) | return none
  withLocalDeclD n α fun x => do
    let B := β.instantiate1 x
    let some v := (← getLevel B).dec | return none
    let .some j ← trySynthInstance (mkApp (mkConst ``PRep [v.succ]) B) | return none
    return some ⟨u,v,[α,mkLambda n .default α β, i, ← mkLambdaFVars #[x] j]⟩

/-- Special fallback with `Tables` imported. If progress stopped at
`Get (f x)`, it might be that we know how to compute f. Try function
position first, without eta introduction there.

Uses
`tableEvalPT.{u,v} : CanPT (ALLP α β [..], INPUTP f x, EqP α ⟶ₚ Get (f x))`.
-/
private def viaApp (solve solveFn : Solve) (target value : Expr) :
    SearchM Result := do
  let .app f x := value | return none
  let name := `OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.tableEvalPT
  if !(← read).config.tables || !(← getEnv).contains name then return none
  let ty ← inferType f
  let u ← getLevel ty
  let .some inst ← trySynthInstance (mkApp (mkConst ``PRep [u]) ty) | return none
  let some info ← tableInfo ty | return none
  let p ← specialize (info.args ++ [f,x]) (mkConst name [info.u,info.v])
  unless ← isDefEqD p.result target do return none
  let fnTask := mkGetE u ty inst f
  unless ← isDefEqD p.subgoals[0]! fnTask do return none
  let some ev ← solveFn fnTask | return none
  let mut args := #[ev]
  for task in p.subgoals[1:] do
    let some arg ← solve task | return none
    args := args.push arg
  let env ← here
  let some src ← p.source? env | return none
  return some (← p.build env src args)

/-- Special fallback with `Tables` imported:
`tabulatePT.{u,v} : CanPT (ALLP α β [..] f, EnumP α ⟶ₚ (INPUTP x, Get (f x)) ⟶ₚ Get f)`.
-/
private def viaLambda (solve : Solve) (target value : Expr) : SearchM Result := do
  if !value.isLambda && !(← read).config.eta then return none
  let name := `OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.tabulatePT
  if !(← read).config.tables || !(← getEnv).contains name then return none
  let some info ← tableInfo (target.getArg! 0) | return none
  let p ← specialize (info.args ++ [value]) (mkConst name [info.u,info.v])
  unless ← isDefEqD p.result target do return none
  viaPlan solve p

/-! ### Search order -/

private def viaNum (A : Expr) : SearchM Result := do
  unless A.isAppOfArity ``Get 3 do return none
  unless (← builtinRep? (A.getArg! 1)).any (·.isConstOf ``repNat) do return none
  uniform? (← Evidence.num (← here) A.appArg!)

/-- Fallback head reduction for values. -/
private def reduceValue (cfg : Config) (e : Expr) : MetaM Expr := withReducible do
  let v ← whnfCore e
  if v != e then return v
  let user := v.getAppFn.constName?.any (cfg.unfoldValues.contains ·)
  let v? ← if user then withDefault (unfoldDefinition? v) else unfoldDefinition? v
  if let some v := v? then whnfCore v
  else return e

/-- If the task doesn't depend on freshly introduced inputs, just solve
outside the binder. Improves memoization in common cases (in particular,
failing searches under fallback eta-expansion). -/
private def hoisting (A : Expr) (k : SearchM Result) : SearchM Result := do
  let ctx ← read
  if !ctx.frame.through || A.hasExprMVar then return ← k
  let fvars := (collectFVars {} A).fvarIds
  let mut frame := ctx.frame
  let mut parents := ctx.parents
  for parent in ctx.parents do
    unless fvars.all parent.lctx.contains do break
    frame := parent
    parents := parents.tail
    unless parent.through do break
  if frame.id == ctx.frame.id then return ← k
  let some ev ← withReader (fun _ => { ctx with frame, parents }) <|
      withLCtx frame.lctx frame.instances k | return none
  return ← ev.weakenTo? frame.env ctx.env A

private def step (hook : Hook) (intros : Bool) (solve solveFn : Solve)
    (A : Expr) : SearchM Result := do
  let solveSame := if intros then solve else solveFn
  let shape ← form A
  if let .idle := shape then return some (← Evidence.idle (← here))
  if let some ev ← viaNum A then return some ev
  if let some ev ← viaRules solve A then return some ev
  if let some ev ← hook solve A then
    if let some ev ← uniform? ev then return some ev
    trace[PT] "hook failed to produce uniform program"
  if A.isAppOfArity ``Get 3 then
    let v := A.appArg!
    if let some ev ← viaApp solve solveFn A v then return some ev
    if intros then
      if let some ev ← viaLambda solve A v then return some ev
    let w ← reduceValue (← read).config v
    if w != v then solveSame (mkApp A.appFn! w)
    else return none
  else if let .atom := shape then
    if let some B ← expand? A then
      if let some ev ← solveSame B then return some ev
    return none
  else viaIntro solve intros shape

private partial def loop (hook : Hook) (intros : Bool) (target : Expr) : SearchM Result :=
  Meta.withIncRecDepth do
    let A ← normalize (← instantiateMVars target)
    hoisting A do
      withTraceNode `PT (fun r => do
          match r with
          | .ok (some _) => return m!"success: {A}"
          | _ => return m!"failure: {A}") do
        searching ⟨A, intros⟩ (step hook intros (loop hook true) (loop hook false) A)

def solve (hook : Hook := noHook) : Solve := loop hook true

/-! ### Entry points -/

def newContext (config : Config) (globalRules : RuleTree) (hole : Hole) : MetaM Context := do
  return {
    config
    globalRules
    frame := ← newFrame hole.env 0 (← collectLocal) false
    slot := hole.slot
  }

/-- Solve the hole with given settings. -/
def solveHole (hole : Hole) (config : Config) (globalRules : RuleTree)
    (hook : Hook := noHook) : MetaM Unit := hole.goal.withContext do
  let ctx ← newContext config globalRules hole
  let (result, st) ← (solve hook hole.task ctx).run {}
  let some ev := result
    | let path := st.error
      let cut := path.length - 8
      let suffix := (if cut > 0 then [m!"…"] else []) ++ path.drop cut
      throwError "pt failed after {st.steps} steps; one failure path (see trace.PT, \
        trace.PTMatch for more):{indentD (MessageData.joinSep suffix "\n")}"
  hole.assign ev

end Search

open Lean Meta Elab Lean.Elab.Tactic

syntax effOption := "(" ident (" := " term)? ")"
syntax effLemma := ("-")? ident
syntax effOpts :=
  (ppSpace colGt effOption)* (ppSpace colGt &"only")? (ppSpace colGt "[" effLemma,* "]")?

/-- Extra global lemma (by name only). -/
def addNamedLemma (tree : RuleTree) (name : Name) : MetaM RuleTree :=
  withLCtx {} #[] do
    let sig := (← getAsyncConstInfo name).sig.get
    let info : RuleInfo := {
      origin := .attributeRule name false
      priority := eval_prio high
      levels := sig.levelParams
    }
    return addRules tree (← compileRules info sig.type
      (mkConst name (sig.levelParams.map Level.param)))

def parseEffOpts (opts : TSyntax ``effOpts) (init : Search.Config := {}) :
    TacticM (Search.Config × RuleTree) := do
  let stx := opts.raw
  let mut cfg := init
  for opt in stx[0].getArgs do
    let key := opt[1].getId.eraseMacroScopes
    if opt[2].isNone then
      if key == `full then cfg := { cfg with transparency := .default }
      else if key == `no_hoist then cfg := { cfg with hoist := false }
      else if key == `no_tables then cfg := { cfg with tables := false }
      else if key == `eta then cfg := { cfg with eta := true }
      else throwErrorAt opt "unknown pt flag"
    else
      let val := opt[2][1]
      if key == `unfoldVal then
        cfg := { cfg with unfoldValues := cfg.unfoldValues.push (← realizeGlobalConstNoOverloadWithInfo val) }

      else
        let some n := val.isNatLit? | throwErrorAt opt "expected number"
        if key == `steps then cfg := { cfg with maxSteps := n }
        else if key == `depth then cfg := { cfg with maxDepth := n }
        else throwErrorAt opt "unknown pt option"
  let mut tree ← if stx[1].isNone then getRules else pure {}
  unless stx[2].isNone do
    for arg in stx[2][1].getSepArgs do
      let name ← realizeGlobalConstNoOverloadWithInfo arg[1]
      if arg[0].isNone then
        tree ← addNamedLemma tree name
      else cfg := { cfg with skip := cfg.skip.push name }
  return (cfg, tree)

/-- Run `pt`, possibly with a solver hook. -/
def effTactic (opts : TSyntax ``effOpts)
    (hook : Search.Hook := Search.noHook) (init : Search.Config := {}) :
    TacticM Unit :=
  holeTactic fun hole => do
    let (cfg, tree) ← parseEffOpts opts init
    Search.solveHole hole cfg tree hook
    return []

/-- Try to close the algorithm goal automatically, using `[pt_rule]`
lemmas and local hypotheses. See the pt tactic guide for details,
options and limitations. -/
elab &"pt" opts:effOpts : tactic => effTactic opts

end OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Tactic

/-!
# Manual application tactics

Apply a pt lemma or hypothesis with optional arguments / projections
to specialize or hint to the matcher. Also forward reasoning.
-/

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Tactic

open Lean Meta Elab Lean.Elab.Tactic

namespace Apply

syntax specialArg := &"pt_arrow" <|> &"pt_fst" <|> &"pt_snd" <|> &"pt_body" <|> &"pt_stop"
syntax binderTarget := ident <|> "@"
syntax targetArg := atomic("(" binderTarget " := ") term ")"
syntax spineArg := targetArg <|> specialArg <|> term:max
syntax appSrc := term:max (ppSpace colGt spineArg)*

inductive Arg where
  | value (val : Syntax)
  | named (name : Name) (val : Syntax)
  | explicit (val : Syntax)
  | arrow
  | fst
  | snd
  | body
  | stop

private def readArg (stx : Syntax) : Arg :=
  let arg := stx[0]
  if arg.getKind == ``targetArg then
    if arg[1][0].isIdent then .named arg[1][0].getId.eraseMacroScopes arg[3]
    else .explicit arg[3]
  else if arg.getKind == ``specialArg then
    match arg[0][0].getAtomVal with
    | "pt_arrow" => .arrow
    | "pt_fst" => .fst
    | "pt_snd" => .snd
    | "pt_body" => .body
    | _ => .stop
  else .value arg

/-! ### Specialization -/

structure App extends Plan where
  params : Array MVarId := #[]
  stopped : Bool := false
  deriving Inhabited

partial def ofProof (proof : Expr) : MetaM App :=
  return ← go (← inferType proof) proof #[]
where
  go (ty proof : Expr) (params : Array MVarId) : MetaM App := withIncRecDepth do
    let ty ← withDefault <| whnfCore ty
    if let some claim := claim? ty then
      return { claim, proof, result := claim.task, params }
    else if let .forallE _ t b _ := ty then
      let x ← mkFreshExprMVar t
      go (b.instantiate1 x) (mkApp proof x) (params.push x.mvarId!)
    else if let some ty ← withDefault (unfoldDefinition? ty) then
      go ty proof params
    else throwError "expected CanPT or Runs lemma"

def App.step (p : App) (elim : Elim) (result : Expr) : App :=
  { p with steps := p.steps.push elim, result }

def App.spec (p : App) (scope : Scope) (x : Expr) : App :=
  p.step (.spec x) (scope.atArg x)

def App.implicitArg (p : App) (scope : Scope) : MetaM App := do
  let x ← mkFreshExprMVar scope.α
  return { p.spec scope x with params := p.params.push x.mvarId! }

def App.specTerm (p : App) (scope : Scope) (stx : Syntax) : TacticM App := do
  if stx.isOfKind ``Lean.Parser.Term.hole then return ← p.implicitArg scope
  let x ← withRef stx <| runTermElab (Term.elabTermEnsuringType stx scope.α)
    (mayPostpone := true)
  return p.spec scope x

/-- Consume one user-specified argument. May insert implicit applications. -/
partial def applyArg (p : App) (arg : Arg) : TacticM App :=
  Meta.withIncRecDepth do
    if p.stopped then throwError "pt_stop must be last"
    if let .stop := arg then return { p with stopped := true }
    let A ← instantiateMVars p.result
    let shape ← view A
    match shape, arg with
    | .arrow a b, .arrow => return p.step (.arg a b) b
    | .arrow a b, _ => applyArg (p.step (.arg a b) b) arg
    | .all scope _, .value v =>
      if scope.bi.isExplicit then p.specTerm scope v
      else applyArg (← p.implicitArg scope) arg
    | .all scope _, .explicit v => p.specTerm scope v
    | .all scope _, .named n v =>
      if scope.name.eraseMacroScopes == n then p.specTerm scope v
      else applyArg (← p.implicitArg scope) arg
    | .all scope _, _ => applyArg (← p.implicitArg scope) arg
    | .both a b, .fst => return p.step (.fst a b) a
    | .both a b, .snd => return p.step (.snd a b) b
    | .pack a b, .fst => return p.step (.pleft a b) a
    | .pack a b, .snd => return p.step (.pright a b) b
    | .ensure _ b, .body => return p.step .unensure b
    | _, _ => throwError "argument doesn't apply to{indentExpr A}"

def specialize (src : TSyntax ``appSrc) : TacticM App := do
  let p ← ofProof (← elabTermForApply src.raw[0])
  src.raw[1].getArgs.foldlM (fun p stx => withRef stx <| applyArg p (readArg stx)) p

partial def finishForward (p : App) : MetaM App := withIncRecDepth do
  if p.stopped then return p
  match ← view (← instantiateMVars p.result) with
  | .arrow a b => finishForward (p.step (.arg a b) b)
  | .all scope _ =>
    if scope.bi.isExplicit then return p
    else finishForward (← p.implicitArg scope)
  | _ => return p

/-- Apply until matching target. -/
partial def finishBackward (p : App) (target : Expr) : MetaM App := do
  let target ← normalize (← instantiateMVars target)
  let checkpoint ← saveState
  let (p₁, matched) ← withTransparency .instances <| go p target
  if matched then return p₁
  checkpoint.restore
  let (p₂, true) ← withDefault (go p target)
    | throwError "failed matching pt application with{indentExpr target}"
  return p₂
where
  go (p : App) (target : Expr) : MetaM (App × Bool) := withIncRecDepth do
    let pat ← normalize (← instantiateMVars p.result)
    let checkpoint ← saveState
    if !p.params.isEmpty then
      seedMatch p.params pat target
      if ← isDefEq (← instantiateMVars pat) target then return (p, true)
      checkpoint.restore
    if ← isDefEq pat target then return (p, true)
    checkpoint.restore
    trace[PTMatch] "pt_apply tried {pat}"
    if p.stopped then return (p, false)
    match ← view pat with
    | .arrow a b => go (p.step (.arg a b) b) target
    | .all scope _ => go (← p.implicitArg scope) target
    | _ => return (p, false)

/-- Try to fill any remaining class-valued parameters. -/
def synthParams (p : App) : MetaM Unit :=
  p.params.forM fun m => discard <| fillTC m

/-- Collect any holes left in the application, for exposure as goals. -/
def appGoals (minIndex : Nat) (p : Plan) : TacticM (List MVarId) := do
  let (_, st) ← (p.mapExprM fun e => do Meta.collectMVars e; return e).run {}
  let gs ← st.result.filterM fun m => do
    if (← m.getDecl).index < minIndex then return false
    if (← m.isDelayedAssigned) || (← Term.isLetRecAuxMVar m) then return false
    unless ← m.isAssignable do throwError "cannot return goal for out-of-scope metavariable"
    m.setKind .syntheticOpaque
    return true
  return (← sortMVarIdsByIndex gs).toList

def derive (hole : Hole) (src : TSyntax ``appSrc) (backward : Bool) :
    TacticM (Expr × Evidence × List MVarId) := do
  let minIndex := (← getMCtx).mvarCounter
  let p ← specialize src
  let p ← if backward then finishBackward p hole.task else finishForward p
  synthParams p
  runTermElab (pure ())
  synthParams p
  let p : Plan ← p.toPlan.mapExprM instantiateMVars
  let some source ← p.source? hole.env | throwError "pt environment mismatch"
  let mut gs := (← appGoals minIndex p).toArray
  let mut args := #[]
  for task in p.subgoals do
    let g ← hole.new (← normalize task)
    gs := gs.push g.goal
    args := args.push (← g.evidence)
  return (p.result, ← p.build hole.env source args, gs.toList)

def applyBackward (hole : Hole) (src : TSyntax ``appSrc) : TacticM (List MVarId) := do
  let (_, ev, gs) ← derive hole src true
  hole.assign ev
  return gs

def applyForward (hole : Hole) (extract : List Binder) (final : Binder)
    (src : TSyntax ``appSrc) : TacticM (List MVarId) := do
  let (task, ev, gs) ← derive hole src false
  let g ← obtainFrom hole task ev extract final
  return gs ++ [g]

/-- Apply a pt lemma, including task-level arguments. -/
elab &"pt_apply " src:appSrc : tactic =>
  holeTactic fun hole => applyBackward hole src

/-- Add an algorithm hypothesis by specializing a lemma. -/
elab pre:havePrefix " := " src:appSrc : tactic =>
  holeTactic fun hole => applyForward hole [] (readHave pre) src

/-- Specialize a lemma and destruct the result. -/
elab pre:obtainPrefix " := " src:appSrc : tactic =>
  let (extract, final) := readObtain pre
  holeTactic fun hole => applyForward hole extract final src

end Apply

end OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Tactic

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Tactic
open Lean PrettyPrinter.Delaborator SubExpr

@[delab app.Transcendence.PeriodRelations.Polytime.Runs]
def delabRuns : Delab := do
  if ← getPPOption getPPExplicit then failure
  guard ((← getExpr).getAppNumArgs == 5)
  let skip := omission (.string "pt bookkeeping (pp.explicit true to show).")
  let op ← withAppFn <| withAppFn <| withAppFn <| withAppFn <| withAppFn delab
  let e ← withAppFn <| withAppFn <| withAppFn <| withAppFn <| withAppArg skip
  let s ← withAppFn <| withAppFn <| withAppFn <| withAppArg skip
  let env ← withAppFn <| withAppFn <| withAppArg skip
  let prog ← withAppFn <| withAppArg skip
  let task ← withAppArg delab
  `($op $e $s $env $prog $task)

end OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Tactic
