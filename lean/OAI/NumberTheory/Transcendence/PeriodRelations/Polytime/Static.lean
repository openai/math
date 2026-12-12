module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Iteration

/-!
# Static parameters

* `pt_freeze x y => ...` when you have algorithm(s) for Static x, Static y
  available (automatic `pt!`). Also StaticHigh. Can include proofs for free.
  Adds the variables x and y to your **outer** context (lemma parameters
  can depend on them now!). Run tactics to solve the goal. Caveats:
  * Each variable's type must already be in the outer context at time of freezing.
  * Keep freezes in dependency order. Avoid recursor tangles (cases etc on outer
    variables). For case splits over static data, use a separate lemma.
  * Not let variables. To freeze a composite expression E or let value,
    try `generalize h : E = x` first.
  * As usual avoid pending holes. This tactic needs the program term to be
    lambda-abstractable at block end.
  * Freeze proofs: for let-bound proofs e.g. via `have`, use
    `obtain h : ... := by ...` instead to make a plain variable first.
* `pt!` like `pt` with extra static feature:
  if searching for Static x (or High) and otherwise stuck,
  try if **all free variables** of x are (recursively) static.
  Don't use let-bound dependences in such a static term (or its type)!
  This is deliberately lightweight; doesn't try intelligent abstractions.
  E.g. to compute Static (x+y.2) via Static y.2,
  either supply a static_add rule, or generalize y.2.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Polytime
universe u

@[pt_rule] theorem static_const {α : Type} (x : α) : CanPT (Static x) :=
  ⟨_,Plot.fixed_key _,rfl⟩

@[pt_rule] theorem staticHigh_const {α : Type 1} (x : α) : CanPT (StaticHigh x) :=
  ⟨_,Plot.fixed_key _,rfl⟩

namespace Freeze

structure Encoder (α : Sort u) where
  key : α → Key
  inj : Function.Injective key

def high (α : Type 1) : Encoder α where
  key x := ⟨_,x⟩
  inj := by
    intro x y h
    exact eq_of_heq (Key.mk.inj h).2

def low (α : Type) : Encoder α where
  key x := (high (ULift.{1} α)).key (ULift.up x)
  inj := fun _ _ h => congrArg ULift.down ((high _).inj h)

def proof (p : Prop) : Encoder p where
  key _ := (low Unit).key ()
  inj := fun _ _ _ => rfl

variable {e s : Shape} {α : Sort u}

open Classical in
def atKey (c : Encoder α) (F : α → Prog e s) (k : Key) : Prog e s :=
  if h : ∃ x, c.key x = k then F h.choose else Prog.abort _ _

def pick (e s) (α : Sort u) (c : Encoder α) (q : Prog e sₚ) (F : α → Prog e s) : Prog e s where
  run t := (atKey c F (q.run t)).run t
  plot x hx := Plot.freeze (q.plot x hx) _ fun k => (atKey c F k).plot x hx

theorem pick_spec (e s) (α : Sort u) (c : Encoder α) (q : Prog e sₚ)
    (F : α → Prog e s) (x : α) (t) (A : PTask s)
    (hq : q.run t = c.key x) (hf : A.solves ((F x).run t)) :
    A.solves ((pick e s α c q F).run t) := by

  have h : ∃ y, c.key y = c.key x := ⟨x,rfl⟩
  change A.solves ((atKey c F (q.run t)).run t)
  rw [hq,atKey,dite_eq_left h,c.inj h.choose_spec]
  exact hf

end Freeze

namespace Tactic

open Lean Meta Elab Lean.Elab.Tactic

meta section

structure Ice where
  id : FVarId
  type : Expr
  level : Level
  encoder : Expr
  task : Expr

def ice? (x : FVarId) : MetaM (Option Ice) := do
  let decl ← x.getDecl
  if decl.isLet true then return none
  let type ← instantiateMVars decl.type
  if type.hasExprMVar then return none
  let u := (← getLevel type).normalize
  let v := mkFVar x
  if u == 0 then
    let t := mkApp2 (mkConst ``Static) (mkConst ``Unit) (mkConst ``Unit.unit)
    return some ⟨x,type,u,mkApp (mkConst ``Freeze.proof) type,t⟩
  else if u == 1 then
    return some ⟨x,type,u,mkApp (mkConst ``Freeze.low) type,mkApp2 (mkConst ``Static) type v⟩
  else if u == 2 then
    return some ⟨x,type,u,mkApp (mkConst ``Freeze.high) type,mkApp2 (mkConst ``StaticHigh) type v⟩
  else return none

def iced (env A : Expr) (i : Ice) (q f : Evidence) : MetaM Evidence := do
  let x := mkFVar i.id
  let prog ← instantiateMVars f.prog
  let lam ← mkLambdaFVars #[x] prog
  unless ← isDefEqD (mkApp lam x) prog do
    throwError "cannot abstract static program; pending holes?"
  let args := #[← dom env, ← shape A, i.type, i.encoder, q.prog, lam]
  return ⟨mkAppN (mkConst ``Freeze.pick [i.level]) args,
    mkAppN (mkConst ``Freeze.pick_spec [i.level]) (args ++ #[x,env,A,q.proof,f.proof])⟩

open Search

def closedAt (l : LocalContext) (e : Expr) : Bool :=
  !e.hasExprMVar && (collectFVars {} e).fvarIds.all l.contains

def staticHook : Hook := fun solve A => do
  let low := A.isAppOfArity ``Static 2
  unless low || A.isAppOfArity ``StaticHigh 2 do return none
  if A.hasExprMVar || A.appArg!.consumeMData.isFVar then return none
  let ev ← Evidence.ofCan (← here) A
    (mkAppN (mkConst (if low then ``static_const else ``staticHigh_const)) A.getAppArgs)
  let outer := (← (← read).slot.getDecl).lctx
  let mut result := ev
  let mut seen := collectFVars {} A
  unless closedAt outer (← dom (← here)) do return none
  let mut params := #[]
  for id in (← getLCtx).getFVarIds.reverse do
    if !outer.contains id && seen.fvarSet.contains id then
      let some i ← ice? id | return none
      params := params.push i
      seen := collectFVars seen i.type
  for i in params do
    let some q ← solve i.task | return none
    result ← iced (← here) A i q result
  uniform? result

elab &"pt!" opts:effOpts : tactic => effTactic opts staticHook

def freeze (body : Syntax) (hole : Hole) : List Ident → TacticM Unit
  | [] => do
    setGoals [hole.goal]
    focusAndDone <| evalTactic body
  | stx :: xs => do
    let o ← hole.slot.getDecl
    let id ← getFVarId stx
    let some i ← ice? id | throwError "expected a plain variable in Prop/Type/Type 1"
    let decl ← id.getDecl
    if decl.isImplementationDetail || o.lctx.contains id ||
        !closedAt o.lctx i.type then
      throwError "expected inner variable with outer type"
    unless closedAt o.lctx (← dom hole.env) && closedAt o.lctx (← shape hole.task) do
      throwError "cannot freeze due to nonconstant shapes"
    let l := o.lctx.mkLocalDecl id decl.userName i.type decl.binderInfo
    unless l.isSubPrefixOf (← getLCtx) do
      throwError "freeze in local context order"
    let src ← hole.new i.task
    solveHole src {} (← getRules) staticHook
    let slot ← withLCtx l o.localInstances <| mkSlot o.type
    let k ← mkHole hole.env slot hole.task (← hole.goal.getTag)
    freeze body k xs
    hole.assign (← iced hole.env hole.task i (← src.evidence) (← k.evidence))

elab &"pt_freeze" xs:(ppSpace colGt ident)+ " => " body:tacticSeq : tactic => focus do
  let hole ← asHole (← getMainGoal)
  hole.goal.withContext <| freeze body hole xs.toList

end

end Tactic

end OAI.NumberTheory.Transcendence.PeriodRelations.Polytime
