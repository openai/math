module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Logic
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Elab.Tactic.Change
public meta import Lean.Meta.ExprDefEq

/-!
# The pt tactics: synthesis steps

Expression builders for basic steps, shared between automatic search and
manual tactics.

An Evidence consists of a program e and a proof that it solves the task A
at environment s, i.e. `A.solves (e.run s)`. We can manipulate this pair as
a unit.

For manual tactics we also have an interface to Lean goals: these are of
type `Runs _ _ s e A` (a wrapper), with e a metavariable in the uniformity
context. That is, all program holes are created in a common outer context;
later when a tactic produces a program to assign to a hole, it must make
sense in that outer context.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Tactic

/-! Adapted from OAI.NumberTheory.Transcendence.Eff.Steps. -/

open Lean Meta

meta section

def mkGetE (u : Level) (α inst x : Expr) : Expr :=
  mkApp3 (mkConst ``Get [u]) α inst x

def mkGetProp (p : Expr) : Expr :=
  mkGetE (.succ .zero) (mkSort 0) (mkConst ``repProp) p

def shape (A : Expr) : MetaM Expr := withDefault do
  let some ty ← whnfUntil (← inferType A) ``PTask | throwError "expected task"
  return ty.appArg!

def wshape := mkConst ``Shape.word

def dom (env : Expr) : MetaM Expr := do
  let ty ← instantiateMVars (← inferType env)
  let .app (.const ``R _) d := ty.consumeMData | throwError "unexpected env type {ty}"
  return d

def mkRuns (s p A : Expr) : MetaM Expr := do
  return mkApp5 (mkConst ``Runs) (← dom s) (← shape A) s p A

structure Evidence where
  prog : Expr
  proof : Expr
  deriving Inhabited

namespace Evidence

def ofRuns (s p A h : Expr) : MetaM Evidence := do
  return ⟨p, mkApp6 (mkConst ``Runs.proof) (← dom s) (← shape A) s p A h⟩

def ofCan (s A h : Expr) : MetaM Evidence := do
  return ⟨mkApp4 (mkConst ``Ev.obtainCan) (← dom s) (← shape A) A h,
    mkApp5 (mkConst ``Ev.can) (← dom s) (← shape A) s A h⟩

def toRuns (ev : Evidence) (s A : Expr) : MetaM Expr := do
  return mkApp6 (mkConst ``Runs.mk) (← dom s) (← shape A) s ev.prog A ev.proof
def weaken (ev : Evidence) (s t A : Expr) : MetaM Evidence := do
  return ⟨mkApp4 (mkConst ``Prog.lift) (← dom s) (← shape A) (← dom t) ev.prog,
    mkAppN (mkConst ``Ev.lift) #[(← dom s), (← shape A), (← dom t), s, t, ev.prog, A, ev.proof]⟩

partial def weakenTo? (ev : Evidence) (s s' A : Expr) : MetaM (Option Evidence) := do
  if s == s' then return some ev
  else if s'.isAppOfArity ``envMore 4 then
    let s'' := s'.appFn!.appArg!
    let some w ← weakenTo? ev s s'' A | return none
    return some (← w.weaken s'' s'.appArg! A)
  else return none

def spec (ev : Evidence) (x : Expr) : Evidence :=
  ⟨ev.prog, mkApp ev.proof x⟩

def allIntro (ev : Evidence) (x : Expr) : MetaM Evidence := do
  return ⟨ev.prog, ← mkLambdaFVars #[x] ev.proof⟩

def apply (ev : Evidence) (s A B : Expr) (arg : Evidence) : MetaM Evidence := do
  return ⟨mkApp5 (mkConst ``Prog.app) (← dom s) (← shape A) (← shape B) ev.prog arg.prog,
    mkAppN (mkConst ``Ev.apply) #[(← dom s), (← shape A), (← shape B), s, ev.prog, arg.prog, A, B, ev.proof, arg.proof]⟩

def arrowIntro (ev : Evidence) (s A B t h : Expr) : MetaM Evidence := do
  let body ← mkLambdaFVars #[t,h] ev.proof
  return ⟨mkApp4 (mkConst ``Prog.lam) (← dom s) (← shape A) (← shape B) ev.prog,
    mkApp8 (mkConst ``Ev.lam) (← dom s) (← shape A) (← shape B) s ev.prog A B body⟩

def pair (s A B : Expr) (a b : Evidence) : MetaM Evidence := do
  return ⟨mkApp5 (mkConst ``Prog.pair) (← dom s) (← shape A) (← shape B) a.prog b.prog,
    mkAppN (mkConst ``Ev.pair) #[(← dom s), (← shape A), (← shape B), s, a.prog, b.prog, A, B, a.proof, b.proof]⟩

def pack (s A B : Expr) (a b : Evidence) : MetaM Evidence := do
  return ⟨mkApp3 (mkConst ``Prog.pack) (← dom s) a.prog b.prog,
    mkAppN (mkConst ``Ev.pack) #[(← dom s), s, a.prog, b.prog, A, B, a.proof, b.proof]⟩

def fst (ev : Evidence) (s A B : Expr) : MetaM Evidence := do
  return ⟨mkApp4 (mkConst ``Prog.fst) (← dom s) (← shape A) (← shape B) ev.prog,
    mkAppN (mkConst ``Ev.fst) #[(← dom s), (← shape A), (← shape B), s, ev.prog, A, B, ev.proof]⟩

def snd (ev : Evidence) (s A B : Expr) : MetaM Evidence := do
  return ⟨mkApp4 (mkConst ``Prog.snd) (← dom s) (← shape A) (← shape B) ev.prog,
    mkAppN (mkConst ``Ev.snd) #[(← dom s), (← shape A), (← shape B), s, ev.prog, A, B, ev.proof]⟩

def pleft (ev : Evidence) (s A B : Expr) : MetaM Evidence := do
  return ⟨mkApp2 (mkConst ``Prog.pleft) (← dom s) ev.prog,
    mkApp6 (mkConst ``Ev.pleft) (← dom s) s ev.prog A B ev.proof⟩

def pright (ev : Evidence) (s A B : Expr) : MetaM Evidence := do
  return ⟨mkApp2 (mkConst ``Prog.pright) (← dom s) ev.prog,
    mkApp6 (mkConst ``Ev.pright) (← dom s) s ev.prog A B ev.proof⟩

def abort (s A h : Expr) : MetaM Evidence := do
  return ⟨mkApp2 (mkConst ``Prog.abort) (← dom s) (← shape A),
    mkApp5 (mkConst ``Ev.abort) (← dom s) (← shape A) s A h⟩

def num (s n : Expr) : MetaM Evidence := do
  return ⟨mkApp2 (mkConst ``Prog.num) (← dom s) n,
    mkApp3 (mkConst ``Ev.num) (← dom s) s n⟩

def branch (s p A : Expr) (test pos neg : Evidence) : MetaM Evidence := do
  return ⟨mkApp5 (mkConst ``Prog.cases) (← dom s) (← shape A) test.prog pos.prog neg.prog,
    mkAppN (mkConst ``Ev.cases) #[(← dom s), (← shape A), s, test.prog, pos.prog, neg.prog, p, A, test.proof, pos.proof, neg.proof]⟩

def ensure (ev : Evidence) (s p A hp : Expr) : MetaM Evidence := do
  return ⟨ev.prog, mkApp8 (mkConst ``Ev.ensure) (← dom s) (← shape A) s ev.prog p A ev.proof hp⟩

def unensure (ev : Evidence) : Evidence := ⟨ev.prog, .proj ``And 1 ev.proof⟩

def someIntro (ev : Evidence) (s : Expr) (u : Level) (α A x : Expr) : MetaM Evidence := do
  return ⟨ev.prog, mkApp8 (mkConst ``Ev.someEv [u]) (← dom s) (← shape (mkApp A x)) s ev.prog α A x ev.proof⟩

def ofTrue (s p h : Expr) : MetaM Evidence := do
  return ⟨mkApp2 (mkConst ``Prog.num) (← dom s) (mkNatLit 1), mkApp4 (mkConst ``Ev.yes) (← dom s) s p h⟩

def ofFalse (s p h : Expr) : MetaM Evidence := do
  return ⟨mkApp2 (mkConst ``Prog.num) (← dom s) (mkNatLit 0), mkApp4 (mkConst ``Ev.no) (← dom s) s p h⟩

def idle (s : Expr) : MetaM Evidence := do
  return ⟨mkApp2 (mkConst ``Prog.abort) (← dom s) wshape, mkConst ``True.intro⟩

/-- Can the program expression pass through the uniformity boundary `slot`?
If yes, replace it by (e.g.) a let-expanded version valid in that context. -/
def uniform? (ev : Evidence) (slot : MVarId) : MetaM (Option Evidence) :=
  withConfig (fun cfg => {cfg with ctxApprox := false}) do
    let some prog ← checkAssignment slot #[] (← instantiateMVars ev.prog) | return none
    return some {ev with prog}

end Evidence

/-! ### Viewing tasks -/

/-- A binder task, displayed as a type `α` and a body family `k`. -/
structure Scope where
  u : Level
  α : Expr
  k : Expr
  deriving Inhabited

def Scope.name (s : Scope) : Name :=
  if s.k.isLambda then s.k.bindingName! else `x

def Scope.bi (s : Scope) : BinderInfo :=
  if s.k.isLambda then s.k.binderInfo else .default

def Scope.atArg (s : Scope) (x : Expr) : Expr := (mkApp s.k x).headBeta

inductive Form where
  | all (body : Scope) (input : Bool) -- Scope always includes the arrow
  | arrow (A B : Expr)
  | pack (A B : Expr)
  | both (A B : Expr)
  | some (body : Scope) (find : Bool) -- Scope always includes the ensure
  | ensure (p A : Expr)
  | idle
  | atom
  deriving Inhabited

/-- Builtin representation, if any, recognized without delta
beyond reducible. -/
partial def builtinRep? (inst : Expr) : MetaM (Option Expr) := withReducible do
  let inst ← whnfCore inst
  let .const n _ := inst.getAppFn | return none
  if n == ``repProof ||
      n == ``repNat || n == ``repProp then
    return some inst
  else if let some t ← unfoldDefinition? inst then
    withIncRecDepth <| builtinRep? t
  else return none

def normalize (A : Expr) : MetaM Expr := withDefault do
  let A ← whnfCore A
  if A.isAppOfArity ``Get 3 then
    let inst := A.appFn!.appArg!.headBeta
    return mkApp3 A.getAppFn (A.getArg! 0).headBeta inst A.appArg!.headBeta
  else return A

def inputScope (u : Level) (sOut : Expr) (α inst k : Expr) : Scope :=
  let x := mkBVar 0
  let s := { u, α, k := k.consumeMData : Scope }
  let b := mkApp4 (mkConst ``PTask.arr) wshape sOut (mkGetE u α inst x) (s.atArg x)
  { s with k := mkLambda s.name s.bi α b }

def findScope (u : Level) (α inst k : Expr) : Scope :=
  let x := mkBVar 0
  let s := { u, α, k := k.consumeMData : Scope }
  let b := mkApp3 (mkConst ``Ensure) wshape (s.atArg x) (mkGetE u α inst x)
  { s with k := mkLambda s.name s.bi α b }

def form (A : Expr) : MetaM Form := do
  if A.isAppOfArity ``AllP 3 then
    return .all ⟨A.getAppFn.constLevels!.head!, A.getArg! 1, A.appArg!.consumeMData⟩ false
  else if A.isAppOfArity ``PTask.arr 4 then
    return .arrow (A.getArg! 2) A.appArg!
  else if A.isAppOfArity ``InputP 4 then
    return .all (inputScope A.getAppFn.constLevels!.head! (A.getArg! 0) (A.getArg! 1)
      (A.getArg! 2) A.appArg!) true
  else if A.isAppOfArity ``PTask.both 4 then
    return .both (A.getArg! 2) A.appArg!
  else if A.isAppOfArity ``PackP 2 then
    return .pack (A.getArg! 0) A.appArg!
  else if A.isAppOfArity ``SomeP 3 then
    return .some ⟨A.getAppFn.constLevels!.head!, A.getArg! 1, A.appArg!.consumeMData⟩ false
  else if A.isAppOfArity ``Ensure 3 then
    return .ensure (A.getArg! 1) A.appArg!
  else if A.isAppOfArity ``FindP 3 then
    return .some (findScope A.getAppFn.constLevels!.head! (A.getArg! 0)
      (A.getArg! 1) A.appArg!) true
  else if A.isConstOf ``IdleP then return .idle
  else return .atom

initialize ptAtomAttr : TagAttribute ←
  registerTagAttribute `pt_atom "Task definition not to be unfolded by pt automation."

initialize ptBundleAttr : TagAttribute ←
  registerTagAttribute `pt_bundle "Task not unfolded while compiling pt_rule hints."

/-- Unfold an atom one step (result not normalized). Optionally allow
going through representation instances etc. -/
def expand? (A : Expr) (reps : Bool := false) : MetaM (Option Expr) := withDefault do
  if !reps then
    if let .const n _ := A.getAppFn then
      if n == ``Get || n == ``Little || n == ``ShortP || n == ``ShortTask ||
          n == ``Static || n == ``StaticHigh || n == ``Fixed || n == ``Bits ||
          ptAtomAttr.hasTag (← getEnv) n then return none
  unfoldDefinition? A

/-- Head form, unfolding aliases as needed to see constructors. For
explicit construction/destructuring tactics. -/
partial def view (A : Expr) : MetaM Form := do
  let A ← normalize A
  let f ← form A
  if let .atom := f then
    if let some B ← expand? A true then withIncRecDepth <| view B
    else return .atom
  else return f
/-! ### Interface to goals and hypotheses -/

inductive Claim where
  | can (task : Expr)
  | runs (env prog task : Expr)
  deriving Inhabited

def Claim.task : Claim → Expr
  | .can a | .runs _ _ a => a

def Claim.evidence? (c : Claim) (s proof : Expr) : MetaM (Option Evidence) := do
  match c with
  | .can a => return some (← Evidence.ofCan s a proof)
  | .runs t e a => (← Evidence.ofRuns t e a proof).weakenTo? t s a

def claim? (ty : Expr) : Option Claim :=
  let ty := ty.consumeMData
  if ty.isAppOfArity ``Runs 5 then
    some (.runs (ty.getArg! 2) (ty.getArg! 3) ty.appArg!)
  else if ty.isAppOfArity ``CanPT 2 then
    some (.can ty.appArg!)
  else none

partial def reduceClaim? (ty : Expr) : MetaM (Option Claim) := withDefault do
  let ty ← whnfCore ty
  if let some c := claim? ty then return some c
  if let some ty ← unfoldDefinition? ty then withIncRecDepth <| reduceClaim? ty
  else return none

/-- A `Runs` goal. -/
structure Hole where
  goal : MVarId
  env : Expr
  slot : MVarId
  task : Expr
  deriving Inhabited

def mkSlot (ty : Expr) : MetaM MVarId := do
  return (← mkFreshExprSyntheticOpaqueMVar ty).mvarId!

def mkHole (env : Expr) (slot : MVarId) (task : Expr) (tag : Name) : MetaM Hole := do
  let g ← mkFreshExprSyntheticOpaqueMVar (← mkRuns env (mkMVar slot) task) tag
  return ⟨g.mvarId!, env, slot, task⟩

def checkOpen (m : MVarId) : MetaM Unit := do
  if ← m.isAssignedOrDelayedAssigned then
    throwError "already assigned (each pt goal needs a unique program slot; \
      to branch use pt_cases)"
  unless ← m.isAssignable do
    throwError "cannot assign (temporary metavariable context?)"

def setProof (g : MVarId) (pf : Expr) : MetaM Unit := g.withContext do
  checkOpen g
  -- Check even though it should be type-correct by construction.
  unless ← isDefEqD (← inferType pf) (← g.getType) do
    throwError "unexpected pt tactic proof type"
  checkOpen g
  unless ← g.checkedAssign pf do
    throwError "scope/dependency error assigning pt proof"

def asHole (goal : MVarId) : MetaM Hole := goal.withContext do
  checkOpen goal
  let ty ← instantiateMVars (← goal.getType)
  let some c ← reduceClaim? ty | throwError "expected CanPT or Runs goal"
  match c with
  | .can A =>
    let env := mkConst ``envNil
    let slot ← mkSlot (mkApp2 (mkConst ``Prog) wshape (← shape A))
    let hole ← mkHole env slot A (← goal.getTag)
    setProof goal (mkApp4 (mkConst ``runs_can) (← shape A) A (mkMVar slot) (mkMVar hole.goal))
    return hole

  | .runs env prog A =>
    let .mvar slot := prog.headBeta.consumeMData
      | throwError "expected fresh program hole; did you modify the outer \
          context or branch without pt_cases?"
    checkOpen slot
    unless (← slot.getDecl).lctx.isSubPrefixOf (← getLCtx) do
      throwError "pt outer context changed"
    unless ← isDefEqD (← slot.getType) (mkApp2 (mkConst ``Prog) (← dom env) (← shape A)) do
      throwError "expected Prog hole"
    return ⟨goal, env, slot, A⟩

namespace Hole

def evidence (hole : Hole) : MetaM Evidence :=
  Evidence.ofRuns hole.env (mkMVar hole.slot) hole.task (mkMVar hole.goal)

/-- Fill a goal with the evidence, in its context. -/
def assign (hole : Hole) (ev : Evidence) : MetaM Unit := hole.goal.withContext do
  unless ← isDefEqD (← inferType ev.prog) (← hole.slot.getType) do
    throwError "unexpected program type"
  checkOpen hole.slot
  let prog ← instantiateMVars ev.prog
  unless ← withConfig (fun cfg => {cfg with ctxApprox := false}) (hole.slot.checkedAssign prog) do
    throwError "scope/dependency error assigning program (check uniformity! \
      E.g. if using CanPT lemma, make sure lemma arguments depend only \
      on outer context; itself should be stated using ALLP)"
  setProof hole.goal (← ev.toRuns hole.env hole.task)

def new (hole : Hole) (task : Expr) (env : Expr := hole.env) : MetaM Hole := do
  let ty ← instantiateMVars (mkApp2 (mkConst ``Prog) (← dom env) (← shape task))
  let some ty ← withConfig (fun cfg => {cfg with ctxApprox := false}) <|
    checkAssignment hole.slot #[] ty | throwError "pt task shape must be uniform"
  return ← mkHole env (← hole.slot.withContext (mkSlot ty)) task (← hole.goal.getTag)

def newProof (hole : Hole) (prop : Expr) : MetaM Expr :=
  return ← mkFreshExprSyntheticOpaqueMVar prop (← hole.goal.getTag)

end Hole

/-- Extend by arrow hypothesis (token and Runs). -/
def withArrow {m : Type → Type} [Monad m] [MonadControlT MetaM m] [MonadLiftT MetaM m]
    {α : Type} (s A : Expr) (name : Name)
    (k : (env token hyp : Expr) → m α) : m α := do
  let d ← dom s
  let sh ← shape A
  withLocalDeclD (← (mkFreshUserName `token : MetaM Name)) (mkApp (mkConst ``R) sh) fun token => do
    let env := mkApp4 (mkConst ``envMore) d sh s token
    withLocalDeclD name (← mkRuns env (mkApp2 (mkConst ``Prog.here) d sh) A) (k env token)

end

end OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Tactic

/-! # Individual steps for pt manual proofs -/

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Tactic

open Lean Meta Elab Lean.Elab.Tactic

meta section

def holeTactic (f : Hole → TacticM (List MVarId)) : TacticM Unit := do
  let hole ← asHole (← getMainGoal)
  replaceMainGoal [hole.goal]
  let gs ← hole.goal.withContext (f hole)
  replaceMainGoal gs

structure Binder where
  id? : Option Syntax := none
  hint : Name := `h

def Binder.name (b : Binder) : TacticM Name := do
  if let some id := b.id? then return id.getId
  mkFreshUserName b.hint

def Binder.fvar (b : Binder) (x : Expr) : TacticM Unit := do
  if let some id := b.id? then Term.addLocalVarInfo id x

def Binder.withVar {α : Type} (b : Binder) (type : Expr) (k : Expr → TacticM α)
    (bi : BinderInfo := .default) : TacticM α := do
  withLocalDecl (← b.name) bi type fun x => do
    b.fvar x
    k x

def readBinder (id : TSyntax ``binderIdent) : Binder :=
  if id.raw[0].isIdent then { id? := some id.raw[0] } else {}

def optBinder (id? : Option (TSyntax ``binderIdent)) : Binder :=
  (id?.map readBinder).getD {}

/-- Elaborate a term with expected type allowing coercions; return new goals. -/
def elabWithHoles (t : Syntax) (type : Expr) : TacticM (Expr × List MVarId) := withRef t do
  let k := runTermElab (Term.elabTermEnsuringType t (some type))
  let (x, gs) ← withCollectingNewGoalsFrom k (← getMainTag) `pt
  return (← instantiateMVars x, gs)

/-! ### Introductions -/

/-- Start algorithm goal; automatic in most pt tactics. -/
elab &"pt_start" : tactic => holeTactic fun hole => return [hole.goal]

structure IntroArg where
  binder : Binder
  second? : Option Binder := none

partial def intros (hole : Hole) (args : List IntroArg) (expandInput : Bool := true) :
    TacticM Hole := do
  let (result, ev) ← go hole.env hole.task args
  hole.assign ev
  return result
where
  go (env A : Expr) (xs : List IntroArg) : TacticM (Hole × Evidence) := do
    let x :: xs := xs | do
      let g ← hole.new (← normalize A) env
      return (g, (← g.evidence))
    match ← view A with
    | .all scope input =>
      if x.second?.isSome && !input then throwError "expected INPUTP, found ALLP"
      let xs :=
        if x.second?.isSome || (expandInput && input) then
          { binder := x.second?.getD { hint := `algorithm } } :: xs
        else xs
      x.binder.withVar scope.α (bi := scope.bi) fun arg => do
        let (g, ev) ← Meta.withIncRecDepth <| go env (scope.atArg arg) xs
        return (g, ← ev.allIntro arg)
    | .arrow B C =>
      if x.second?.isSome then throwError "expected input binder, found arrow"
      let B ← normalize B
      withArrow env B (← x.binder.name) fun env' t h => do
        x.binder.fvar h
        let (g, ev) ← Meta.withIncRecDepth <| go env' C xs
        return (g, ← ev.arrowIntro env B C t h)
    | _ => throwError "expected ALLP, INPUTP or arrow; got{indentExpr A}"

syntax inputPair := "(" binderIdent ", " binderIdent ")"
syntax introName := binderIdent <|> inputPair

def readIntro (x : TSyntax ``introName) : IntroArg :=
  if x.raw[0].getKind == ``binderIdent then { binder := readBinder ⟨x.raw[0]⟩ }
  else ⟨readBinder ⟨x.raw[0][1]⟩, some (readBinder ⟨x.raw[0][3]⟩)⟩

/-- Introduce binders. One name for each INPUTP, ALLP, or arrow.
For INPUTP you can use `(x,h)` to also name the algorithm hypothesis. -/
elab &"pt_intro" xs:(ppSpace colGt introName)+ : tactic =>
  holeTactic fun hole => return [(← intros hole (xs.toList.map readIntro)).goal]

/-! ### Both, ensure, some -/

/-- Split a Both or ensure goal. For ensure, produces algorithm goal
then proof goal. -/
elab &"pt_split" : tactic => holeTactic fun hole => do
  let s := hole.env
  match ← view hole.task with
  | .both A B =>
    let g ← hole.new (← normalize A)
    let h ← hole.new (← normalize B)
    hole.assign (← Evidence.pair s A B (← g.evidence) (← h.evidence))
    return [g.goal, h.goal]
  | .pack A B =>
    let g ← hole.new (← normalize A)
    let h ← hole.new (← normalize B)
    hole.assign (← Evidence.pack s A B (← g.evidence) (← h.evidence))
    return [g.goal, h.goal]
  | .ensure p A =>
    let g ← hole.new (← normalize A)
    let hp ← hole.newProof p
    hole.assign (← (← g.evidence).ensure s p A hp)
    return [g.goal, hp.mvarId!]
  | _ => throwError "expected Both or ensure"

/-- Provide witness to SOMEP or FINDP. For FINDP, produces goal to compute
it then goal to prove correctness. Any explicit holes in witness go first. -/
elab &"pt_use " t:term : tactic => holeTactic fun hole => do
  let .some scope find ← view hole.task | throwError "expected SOMEP or FINDP"
  let (x, gs) ← elabWithHoles t scope.α
  let s := hole.env
  let B := scope.atArg x

  if find then
    let .ensure p A ← form B | throwError "expected ensure"
    let g ← hole.new (← normalize A)
    let hp ← hole.newProof p
    hole.assign (← (← (← g.evidence).ensure s p A hp).someIntro s scope.u scope.α scope.k x)
    return gs ++ [g.goal, hp.mvarId!]
  else
    let g ← hole.new (← normalize B)
    hole.assign (← (← g.evidence).someIntro s scope.u scope.α scope.k x)
    return gs ++ [g.goal]

/-! ### Intermediate results -/

/-- The continuation step for `pt_have` and `pt_obtain`. -/
def obtainFrom (hole : Hole) (task : Expr) (ev : Evidence)
    (binders : List Binder) (final : Binder) : TacticM MVarId := do
  let goalTy ← instantiateMVars (← hole.goal.getType)
  let (k, g) ← loop goalTy task binders
  setProof hole.goal (mkApp k (← ev.toRuns hole.env task))
  return g
where
  loop (goalTy A : Expr) : List Binder → TacticM (Expr × MVarId)
    | [] => do
      final.withVar (← mkRuns hole.env ev.prog (← normalize A)) fun h => do
        let g ← mkFreshExprSyntheticOpaqueMVar goalTy (← hole.goal.getTag)
        return (← mkLambdaFVars #[h] g, g.mvarId!)
    | x :: xs => do
      match ← view A with
      | .some scope _ =>
        x.withVar scope.α (bi := scope.bi) fun arg => do
          let (k, g) ← loop goalTy (scope.atArg arg) xs
          let k ← mkLambdaFVars #[arg] k
          return (mkApp8 (mkConst ``Ev.unpackSome [scope.u]) (← dom hole.env) (← shape A) hole.env ev.prog goalTy scope.α scope.k k, g)

      | .ensure p B =>
        x.withVar p fun arg => do
          let (k, g) ← loop goalTy B xs
          let k ← mkLambdaFVars #[arg] k
          return (mkApp8 (mkConst ``Ev.unpackEnsure) (← dom hole.env) (← shape A) hole.env ev.prog goalTy p B k, g)
      | _ => throwError "expected SOMEP or ensure to destruct, got{indentExpr A}"

/-- Add intermediate goal, optionally extracting witnesses on subsequent
goal. `suffices` reverses the order. -/
def haveTask (hole : Hole) (t : Syntax)
    (extract : List Binder) (final : Binder) (reverse : Bool := false) :
    TacticM (List MVarId) := do
  let (A, gs) ← elabWithHoles t (mkApp (mkConst ``PTask) (← mkFreshExprMVar (mkConst ``Shape)))
  let src ← hole.new A
  let k ← obtainFrom hole A (← src.evidence) extract final
  return gs ++ if reverse then [k, src.goal] else [src.goal, k]

syntax havePrefix :=
  &"pt_have" (ppSpace binderIdent)?

syntax obtainPrefix :=
  &"pt_obtain" (ppSpace binderIdent)+ (" (" binderIdent ")")?

def readHave (stx : TSyntax ``havePrefix) : Binder :=
  if stx.raw[1].isNone then {} else readBinder ⟨stx.raw[1][0]⟩

def readObtain (stx : TSyntax ``obtainPrefix) : List Binder × Binder :=
  (stx.raw[1].getArgs.toList.map fun arg => readBinder ⟨arg⟩,
   if stx.raw[2].isNone then {} else readBinder ⟨stx.raw[2][1]⟩)

/-- Intermediate task. E.g. `pt_have h : Get x` leaves task then
original goal with addition of algorithm hypothesis h. -/
elab pre:havePrefix " : " t:term : tactic =>
  holeTactic fun hole => haveTask hole t [] (readHave pre)

/-- Like `pt_have` with goals reversed. -/
elab &"pt_suffices" id:(ppSpace binderIdent)? " : " t:term : tactic =>
  holeTactic fun hole => haveTask hole t [] (optBinder id) true

/-- Intermediate task and destruct its result.
E.g. `pt_obtain x hx : FINDP y, p y` for x with hx : p x.
Each name extracts one SOMEP or ensure binder, and you can include
a final name in parentheses to name the residual algorithm hypothesis,
as in `pt_obtain x hx (alg) : ...`. -/
elab pre:obtainPrefix " : " t:term : tactic =>
  let (extract, final) := readObtain pre
  holeTactic fun hole => haveTask hole t extract final

/-! ### Cases and abort -/

def branchGoal (hole : Hole) (binder : Binder) (p : Expr) :
    TacticM (MVarId × Evidence) :=
  binder.withVar p fun h => do
    let g ← hole.new hole.task
    let ev ← g.evidence
    return (g.goal, { ev with proof := ← mkLambdaFVars #[h] ev.proof })

/-- Branch algorithmically. Leaves goal to decide proposition, positive
goal and negative goal. -/
elab &"pt_cases " id:binderIdent " : " p:term : tactic =>
  holeTactic fun hole => do
    let (p, gs) ← elabWithHoles p (mkSort 0)
    let test ← hole.new (mkGetProp p)
    let binder := readBinder id
    let (g, pos) ← branchGoal hole binder p
    -- Don't associate same syntax with a second variable? We want the same
    -- name on both branches, as with `by_cases`.
    let (h, neg) ← branchGoal hole binder (mkNot p)
    hole.assign (← Evidence.branch hole.env p hole.task (← test.evidence) pos neg)
    return gs ++ [test.goal, g, h]

/-- Fill program with dummy; leave False goal. -/
elab &"pt_abort" : tactic => holeTactic fun hole => do
  let pf ← hole.newProof (mkConst ``False)
  hole.assign (← Evidence.abort hole.env hole.task pf)
  return [pf.mvarId!]

/-! ### True / False -/

def asDecide? (A : Expr) : MetaM (Option Expr) := do
  let p ← mkFreshExprMVar (mkSort 0)
  unless ← isDefEqD (mkGetProp p) A do return none
  let p ← instantiateMVars p
  if p.hasExprMVar then return none
  return some p

def decideConst (hole : Hole) (pos : Bool) : TacticM (List MVarId) := do
  let some p ← asDecide? hole.task | throwError "expected proposition decision task"
  let pf ← hole.newProof (if pos then p else mkNot p)
  hole.assign (← (if pos then Evidence.ofTrue else Evidence.ofFalse) hole.env p pf)
  return [pf.mvarId!]

/-- For decision problem, answer true and leave proposition to prove. -/
elab &"pt_true" : tactic => holeTactic fun hole => decideConst hole true

/-- For decision problem, answer false and leave negation to prove. -/
elab &"pt_false" : tactic => holeTactic fun hole => decideConst hole false

/-! ### Change task -/

def changeTask (hole : Hole) (f : Expr → TacticM Expr) (at_ : Option Ident) :
    TacticM (List MVarId) := do
  let tag ← getMainTag
  if let some id := at_ then
    let h ← getFVarId id
    let some (.runs s e A) ← reduceClaim? (← h.getType)
      | throwError "expected Runs hypothesis"
    let (B, gs) ← withCollectingNewGoalsFrom (f A) tag `pt
    return (← hole.goal.changeLocalDecl h (← mkRuns s e B)) :: gs
  else
    let (B, gs) ← withCollectingNewGoalsFrom (f hole.task) tag `pt
    return (← hole.goal.change (← mkRuns hole.env (mkMVar hole.slot) B)) :: gs

syntax effLoc := " at " ident

def readLoc (h : Option (TSyntax ``effLoc)) : Option Ident :=
  h.map fun loc => ⟨loc.raw[1]⟩

/-- Change to defeq task (or with `at h`, change a Runs hypothesis). -/
elab &"pt_change " t:term h:(effLoc)? : tactic =>
  holeTactic fun hole => changeTask hole (fun e => elabChange e t) (readLoc h)

def asGet (A : Expr) : MetaM (Level × Expr × Expr × Expr) := do
  let some e ← withDefault <| whnfUntil A ``Get
    | throwError "expected Get"
  return (e.getAppFn.constLevels!.head!, e.getArg! 0, e.getArg! 1, e.appArg!)

def unfoldRep (A : Expr) : MetaM Expr := withDefault do
  let (_, _, inst, x) ← asGet A
  let i ← whnf inst
  unless i.isAppOfArity ``PRep.mk 2 do throwError "could not unfold PRep instance"
  normalize (mkApp i.appArg! x)

/-- Unfold through Get to instance's task. -/
elab &"pt_rep" h:(effLoc)? : tactic =>
  holeTactic fun hole => changeTask hole (fun e => unfoldRep e) (readLoc h)

/-- Compute via equal value. On `Get x`, `pt_via y` yields tasks to
compute y and prove y = x. -/
elab &"pt_via " t:term : tactic => holeTactic fun hole => do
  let (u, α, inst, x) ← asGet hole.task
  let (y, gs) ← elabWithHoles t α
  let g ← mkHole hole.env hole.slot (mkGetE u α inst y) (← hole.goal.getTag)
  let h ← hole.newProof (← mkEq y x)
  setProof hole.goal <| mkApp9 (mkConst ``Ev.viaVal [u]) (← dom hole.env) hole.env (mkMVar hole.slot)
    α inst x y (mkMVar g.goal) h
  return gs ++ [g.goal, h.mvarId!]

end

end OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Tactic
