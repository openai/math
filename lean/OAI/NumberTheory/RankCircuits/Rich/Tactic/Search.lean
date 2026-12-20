module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Rules

public meta section

namespace OAI.NumberTheory.RankCircuits.NSA.RichMeta
open Lean Meta Elab

/-!
Each claim has lazily generated alternatives, each alternative watching
(at most) one premise claim for success. We try to solve a claim by DFS,
up to first cycle on a path; failed claims get marked stale whenever a
watched descendant succeeds. Stale claims can be retried, from the
previous frontier (and get cleaned up in a pass if there are no further
solutions). Important for mutually recursive rules, e.g. between closely
related predicates.

Rules that keep generating new goals can of course cause divergence
(up to resource limits).
-/

abbrev NodeId := Nat
abbrev ScopeId := Nat

inductive Step where
  | failed (reason : MessageData)
  | intro (x : Expr) (child : NodeId)
  | needs (p : Plan) (child : NodeId)
  | done (proof : Expr)
  deriving Inhabited

def Step.child? : Step → Option NodeId
  | .intro _ c | .needs _ c => some c
  | _ => none

structure Attempt where
  label : MessageData
  step : Step
  deriving Inhabited

/-- Claim under consideration. Start dirty, `todo := none` (candidates
not yet set up). The watcher set is reverse dependencies (possibly
including stale ones). -/
structure Node where
  scope : ScopeId
  goal : Expr
  family : Option Family

  todo : Option (List Candidate) := none
  attempts : Array Attempt := #[]

  busy : Bool := false
  dirty : Bool := true
  proof : Option Expr := none
  watchers : Std.HashSet NodeId := {}
  deriving Inhabited

inductive CacheKey where
  | raw (goal : Expr)
  | fiber (pred : Name) (point : Expr)
  deriving BEq, Hashable

/-- Search caches per scope. -/
structure Frame where
  scope : Scope
  claims : PersistentHashMap CacheKey (List NodeId) := {}
  /-- Share scopes across branches. Key binder type. -/
  children : Std.HashMap Expr (ScopeId × Expr) := {}
  legal : Option LegalMeta.Frame := none
  deriving Inhabited

structure SearchState where
  db : Database
  methods : Methods
  nodes : PersistentArray Node := {}
  frames : PersistentArray Frame

abbrev M := StateT SearchState MetaM

def node (i : NodeId) : M Node := do return (← get).nodes[i]!
def frame (f : ScopeId) : M Frame := do return (← get).frames[f]!

def editNode (i : NodeId) (k : Node → Node) : M Unit :=
  modify fun s => { s with nodes := s.nodes.modify i k }

def editFrame (f : ScopeId) (k : Frame → Frame) : M Unit :=
  modify fun s => { s with frames := s.frames.modify f k }

@[inline] def inScope {α : Type} (f : ScopeId) (k : M α) : M α := do
  let s := (← frame f).scope
  withLCtx s.lctx s.insts k

/-- Find or create a node for a goal. Assumes frame context.
Family cache: bucketed on point syntax; share if the whole goal is
equal (`==`) or defeq. This can *exclude* some successful search
paths if a different goal spelling would match better. -/
def intern (f : ScopeId) (type : Expr) : M NodeId := do
  let db := (← get).db
  let t ← predHead db type
  let g? ← family? db t
  let goal := (g?.map (fun g => g.toGoal t)).getD t
  let key := if let some g := g? then .fiber g.pred g.point else CacheKey.raw goal
  let bucket := ((← frame f).claims.find? key).getD []
  for i in bucket do
    let old := (← node i).goal
    if old == goal || (← isDefEqI old goal) then
      trace[NSA.rich.search] "shared claim {i}: {goal}"
      return i

  let i := (← get).nodes.size
  modify fun s => { s with nodes := s.nodes.push { scope := f, goal, family := g? } }
  editFrame f fun fr => { fr with claims := fr.claims.insert key (i::bucket) }
  trace[NSA.rich] "claim {i}: {goal}"
  return i

def childFrame (f : ScopeId) (name : Name) (bi : BinderInfo) (d : Expr) :
    M (ScopeId × Expr) := do
  let fr ← frame f
  if let some child := fr.children[d]? then return child
  withLocalDecl name bi d fun x => do
    let scope ← fr.scope.push (← get).db x
    let child := ((← get).frames.size,x)
    modify fun s => { s with frames := s.frames.push { scope } }
    editFrame f fun fr => { fr with children := fr.children.insert d child }
    return child

def consume (f : ScopeId) (p : Plan) : M Step :=
  if p.arity == 0 then return .done p.term
  else do
    let .lam _ d .. := p.term | throwError "malformed rich rule application"
    return .needs p (← intern f d)

def next (f : ScopeId) (step : Step) (h : Expr) : M Step := do
  match step with
  | .intro x j =>
    inScope (← node j).scope do
      return .done (← mkLambdaFVars #[x] h)
  | .needs p _ =>
    consume f ⟨p.term.bindingBody!.instantiate1 h,p.arity-1⟩
  | _ => throwError "not waiting for premise"

/-- Legality sink with frame-local cache. -/
def legalAttempt (f : ScopeId) (goal : Expr) : M Step := do
  let fr ← frame f
  let init ← if let some x := fr.legal then pure x else do
    let x ← fr.scope.initLegal (← get).db
    editFrame f fun fr => { fr with legal := some x }
    pure x
  try
    let (p,cache) ← LegalMeta.run goal init
    let p ← freeze p
    editFrame f fun fr => { fr with legal := some cache }
    return .done p
  catch ex => return .failed ex.toMessageData

def setup (i : NodeId) : M Unit := do
  let n ← node i
  if n.todo.isSome then return
  let f := n.scope
  if let .forallE name d b bi := n.goal then
    let (f',x) ← childFrame f name bi d
    let j ← inScope f' do intern f' (b.instantiate1 x)
    editNode i fun n => { n with attempts := #[⟨"intro", .intro x j⟩], todo := some [] }
  else if LegalMeta.isLegal n.goal || LegalMeta.isPlot n.goal then
    let step ← legalAttempt f n.goal
    editNode i fun n => { n with attempts := #[⟨"legal",step⟩], todo := some [] }
  else
    let cs ← candidates (← get).db (← get).methods (← frame f).scope n.goal n.family
    editNode i fun n => { n with todo := some cs }

/-- Generate candidates on demand, skipping quiet failures. -/
def attempt? (i : NodeId) (k : Nat) : M (Option Attempt) := do
  repeat
    let n ← node i
    if let some a := n.attempts[k]? then return some a
    let some (c::cs) := n.todo | return none
    editNode i fun n => { n with todo := some cs }
    Core.checkSystem "rich candidate"
    let r ← try pure <| Except.ok (← c.try?)
      catch ex => pure <| Except.error ex.toMessageData
    let step ← match r with
      | .ok none =>
        trace[NSA.rich.match] "{i} × {c.label}"
        continue
      | .error msg =>
        trace[NSA.rich.match] "{i} × {c.label}: {msg}"
        pure <| Step.failed msg
      | .ok (some p) =>
        trace[NSA.rich] "{i}: try {c.label}"
        consume n.scope p
    let a := ⟨c.label,step⟩
    editNode i fun n => { n with attempts := n.attempts.push a }
    return some a
  return none

def wake (is : List NodeId) : M Unit := do
  let mut todo := is
  repeat
    let i::rest := todo | break
    todo := rest
    let n ← node i
    unless n.dirty || n.proof.isSome do
      trace[NSA.rich.search] "stale {i}"
      editNode i fun n => { n with dirty := true }
      for j in n.watchers do todo := j::todo

def incr (k : M Unit) : M Unit := fun s => withIncRecDepth (k s)

partial def dfs (i : NodeId) : M Unit := incr do
  let n ← node i
  if !n.dirty || n.busy then return
  Core.checkSystem "rich search"
  trace[NSA.rich.search] "visit {i}"
  editNode i fun n => { n with dirty := false, busy := true }
  let f := n.scope
  inScope f do
    setup i
    let mut k := 0
    repeat
      let some a ← attempt? i k | break
      if let some j := a.step.child? then
        trace[NSA.rich] "{i}: {a.label} requires {j}"
        dfs j
        if let some p := (← node j).proof then
          let t ← next f a.step p
          editNode i fun n => { n with attempts := n.attempts.set! k { a with step := t } }
          continue
        editNode j fun n => { n with watchers := n.watchers.insert i }
        if (← node j).dirty then wake [i]
      else if let .done p := a.step then
        trace[NSA.rich] "solved {i} by {a.label}"
        editNode i fun n => { n with dirty := false, proof := some p }
        wake (← node i).watchers.toList
        break
      k := k+1
  editNode i fun n => { n with busy := false }

def search (root : NodeId) : M (Option Expr) := do
  repeat
    dfs root
    if !(← node root).dirty then break
  return (← node root).proof
