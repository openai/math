module

public import OAI.NumberTheory.Transcendence.Eff.Tactic
public import OAI.NumberTheory.Transcendence.Eff.MoreData
public meta import Lean.Meta.Tactic.Subst

/-!
# Basic computation: logical operations, tuples; recursion tactics

Effectiveness lemmas. Typically don't have to be invoked by name: just use
the `eff` tactic. See Tactic.lean for a guide.

Also adds `eff_destruct`, `eff_rec` for case splitting, recursion;
see below for usage.
-/

public section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-! ### Logic -/

@[effect] theorem can_ite :
    Can (ALL (α : Type u) [ERep α] (p : Prop) [Decidable p],
      getE p ⟶ₑ getE (fun x y : α => if p then x else y)) := by
  eff_intro α _ p _ _ x y
  eff_cases h : p
  · eff
  · rw [ite_eq_left h]; eff
  · rw [ite_eq_right h]; eff

@[effect] theorem can_dite :
    Can (ALL (α : Type u) [ERep α] (p : Prop) [Decidable p],
      getE p ⟶ₑ getE (fun (x : p → α) (y : ¬p → α) => if h : p then x h else y h)) := by
  eff_intro α _ p _ _ x y
  eff_cases h : p
  · eff
  · rw [dite_eq_left h]; eff
  · rw [dite_eq_right h]; eff

@[effect] theorem eff_trueProp : Eff True := by eff_true; trivial
@[effect] theorem eff_falseProp : Eff False := by eff_false; simp

@[effect] theorem eff_not : Eff Not := by
  classical
  eff_intro p
  eff_via if p then False else True
  · eff
  · split <;> simp_all

@[effect] theorem eff_and : Eff And := by
  classical
  eff_intro p q
  eff_via if p then q else False
  · eff
  · split <;> simp_all

@[effect] theorem eff_or : Eff Or := by
  classical
  eff_intro p q
  eff_via if p then True else q
  · eff
  · split <;> simp_all

@[effect] theorem eff_iff : Eff Iff := by
  classical
  eff_intro p q
  eff_via if p then q else ¬q
  · eff
  · split <;> simp_all

@[effect] theorem eff_imp : Eff (fun (p : Prop) (q : p → Prop) => ∀ h, q h) := by
  classical
  eff_intro p q
  eff_via if h : p then q h else True
  · eff
  · split <;> simp_all

@[effect] theorem eff_existsImp :
    Eff (fun (p : Prop) (q : p → Prop) => ∃ h, q h) := by
  eff_intro p q
  eff_via ¬ ∀ h, ¬ q h
  · eff
  · simp

@[effect] theorem can_prop_eq : Can (decEqE Prop) := by
  eff_intro p q
  rw [eq_iff_iff]
  eff

@[effect] theorem can_ne :
    Can (ALL (α : Sort u) (x y : α), getE (x = y) ⟶ₑ getE (x ≠ y)) := by
  eff_intro α x y _
  eff_change getE (¬ x = y)
  eff

/-! ### Bool -/

@[effect] theorem eff_bool_true : Eff true := by eff_rep; eff
@[effect] theorem eff_bool_false : Eff false := by eff_rep; eff

@[effect] theorem eff_bool_toNat : Eff Bool.toNat := by
  eff_intro b
  eff_change getE b
  eff

@[effect] theorem eff_bool_coe : Eff (fun b : Bool => b = true) := by
  eff_intro b
  rw [show getE (b = true) = getE b by
    cases b
    · rw [getE_false (by decide)]; rfl
    · rw [getE_true rfl]; rfl]
  eff

@[effect] theorem can_bool_eq : Can (decEqE Bool) := by
  eff_intro a b
  rw [Bool.eq_iff_iff]
  eff

@[effect] theorem can_decide :
    Can (ALL (p : Prop) [Decidable p], getE p ⟶ₑ getE (decide p)) := by
  eff_intro p _ _
  eff_via if p then true else false
  · eff
  · simp

@[effect] theorem can_cond :
    Can (ALL (α : Type u) [ERep α], getE (@cond α)) := by
  eff_intro α _ b x y
  eff_via if b then x else y
  · eff
  · cases b <;> rfl

@[effect] theorem eff_bool_not : Eff Bool.not := by
  eff_intro b
  eff_via decide (b ≠ true)
  · eff
  · simp

@[effect] theorem eff_bool_and : Eff Bool.and := by
  eff_intro a b
  eff_via decide (a ∧ b)
  · eff
  · simp


@[effect] theorem eff_bool_or : Eff Bool.or := by
  eff_intro a b
  eff_via decide (a ∨ b)
  · eff
  · simp

@[effect] theorem eff_bool_xor : Eff Bool.xor := by
  eff_intro a b
  eff_via decide (a ≠ b)
  · eff
  · cases a <;> cases b <;> rfl

@[effect] theorem can_beq :
    Can (ALL (α : Type u) [BEq α] [LawfulBEq α] (x y : α),
      getE (x = y) ⟶ₑ getE (x == y)) := by
  classical
  eff_intro α _ _ x y _
  eff_via decide (x = y)
  · eff
  · rw [Bool.eq_iff_iff]; simp

@[effect] theorem can_bne :
    Can (ALL (α : Type u) [BEq α] (x y : α), getE (x == y) ⟶ₑ getE (x != y)) := by
  eff_intro α _ x y _
  eff_change getE (!(x == y))
  eff

/-! ### Prod -/

@[effect] theorem can_pair :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Prod.mk α β)) := by
  eff_intro α β _ _ x y
  eff_rep
  eff

@[effect] theorem can_fst :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Prod.fst α β)) := by
  eff_intro α β _ _ (p,h)
  eff_apply h eff_fst

@[effect] theorem can_snd :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Prod.snd α β)) := by
  eff_intro α β _ _ (p,h)
  eff_apply h eff_snd

@[effect] theorem can_pair_swap :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Prod.swap α β)) := by
  eff_intro α β _ _ p
  eff_change getE (p.2, p.1)
  eff

universe z

@[effect] theorem can_pair_map :
    Can (ALL (α : Type u) (β : Type v) (γ : Type w) (δ : Type z)
      [ERep α] [ERep β] [ERep γ] [ERep δ],
      getE (fun (f : α → γ) (g : β → δ) => Prod.map f g)) := by
  unfold Prod.map
  eff

@[effect] theorem can_prod_eq :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      decEqE α ⟶ₑ decEqE β ⟶ₑ decEqE (α × β)) := by
  eff_intro α β _ _ _ _ p q
  rw [Prod.ext_iff]
  eff

/-! ### Sigma -/

@[effect] theorem can_sigma :
    Can (ALL (α : Type u) (β : α → Type v) [ERep α] [∀ x, ERep (β x)],
      getE (@Sigma.mk α β)) := by
  eff_intro α β _ _ x y
  eff_rep
  eff

@[effect] theorem can_sigma_fst :
    Can (ALL (α : Type u) (β : α → Type v) [ERep α] [∀ x, ERep (β x)],
      getE (@Sigma.fst α β)) := by
  eff_intro α β _ _ (p,h)
  eff_apply h eff_fst

@[effect] theorem can_sigma_snd :
    Can (ALL (α : Type u) (β : α → Type v) [ERep α] [∀ x, ERep (β x)],
      getE (@Sigma.snd α β)) := by
  eff_intro α β _ _ (p,h)
  eff_apply h eff_snd

@[effect] theorem can_sigma_eq :
    Can (ALL (α : Type u) (β : α → Type v) [ERep α] [∀ x, ERep (β x)],
      decEqE α ⟶ₑ (INPUT x, decEqE (β x)) ⟶ₑ decEqE (Sigma β)) := by
  eff_intro α β _ _ _ _ (p,hp) (q,hq)
  eff_cases h : p.1 = q.1
  · eff
  · obtain ⟨x,y⟩ := p
    obtain ⟨x',y'⟩ := q
    change x = x' at h
    subst x'
    eff_change getE x ∧ₑ getE y at hp
    eff_change getE x ∧ₑ getE y' at hq
    rw [Sigma.mk.inj_iff]
    simp
    eff
  · eff_false
    exact fun e => h (congrArg _ e)

/-! ### Subtype -/

@[effect] theorem can_subtype :
    Can (ALL (α : Type u) [ERep α] (p : α → Prop),
      getE (@Subtype.mk α p)) := by
  eff_intro α _ p x _
  eff_change getE x
  eff

@[effect] theorem can_subtype_val :
    Can (ALL (α : Type u) [ERep α] (p : α → Prop),
      getE (@Subtype.val α p)) := by
  eff_intro α _ p x
  eff_change getE x
  eff

@[effect] theorem can_subtype_eq :
    Can (ALL (α : Type u) [ERep α] (p : α → Prop),
      decEqE α ⟶ₑ decEqE (Subtype p)) := by
  eff_intro α _ p _ x y
  rw [Subtype.ext_iff]
  eff

/-! ### Trivial types -/

@[effect] theorem can_punit : Can (ALL x : PUnit.{u+1}, getE x) := by
  eff_intro x
  eff_rep
  eff

@[effect] theorem can_pempty : Can (ALL x : PEmpty.{u+1}, getE x) := by
  eff_intro x
  eff_abort
  exact x.elim

@[effect] theorem can_empty : Can (ALL x : Empty, getE x) := by
  eff_intro x
  eff_abort
  exact x.elim

@[effect low] theorem can_eq_trivial :
    Can (ALL (α : Sort u) [Subsingleton α] (x y : α), getE (x = y)) := by
  eff_intro _ _ _ _
  eff_true
  apply Subsingleton.elim

@[effect] theorem can_false_elim :
    Can (ALL (α : Sort u) [ERep α] (h : False), getE (h.elim : α)) := by
  eff_intro α _ h
  eff_abort
  exact h

@[effect] theorem can_empty_elim :
    Can (ALL (α : Type u) [ERep α], getE (@Empty.elim α)) := by
  eff_intro α _ x
  eff_abort
  exact x.elim

@[effect] theorem can_pempty_elim :
    Can (ALL (α : Type u) [ERep α], getE (fun x : PEmpty.{v+1} => (x.elim : α))) := by
  eff_intro α _ x
  eff_abort
  exact x.elim

@[effect] theorem can_ulift_up :
    Can (ALL (α : Type u) [ERep α], getE (@ULift.up.{v} α)) := by
  eff_intro α _ x
  eff_change getE x
  eff

@[effect] theorem can_ulift_down :
    Can (ALL (α : Type u) [ERep α], getE (@ULift.down.{v} α)) := by
  eff_intro α _ x
  eff_change getE x
  eff

@[effect] theorem can_ulift_eq :
    Can (ALL (α : Type u) [ERep α],
      decEqE α ⟶ₑ decEqE (ULift.{v} α)) := by
  eff_intro α _ _ x y
  rw [ULift.ext_iff]
  eff

/-! ### Function combinators, casts -/

@[effect] theorem can_id :
    Can (ALL (α : Type u) [ERep α], getE (@id α)) := by
  unfold id
  eff

@[effect] theorem can_const :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Function.const α β)) := by
  unfold Function.const
  eff

@[effect] theorem can_comp :
    Can (ALL (α : Type u) (β : Type v) (γ : Type w) [ERep α] [ERep β] [ERep γ],
      getE (@Function.comp α β γ)) := by
  unfold Function.comp
  eff

@[effect] theorem can_curry :
    Can (ALL (α : Type u) (β : Type v) (γ : Type w) [ERep α] [ERep β] [ERep γ],
      getE (@Function.curry α β γ)) := by
  unfold Function.curry
  eff

@[effect] theorem can_uncurry :
    Can (ALL (α : Type u) (β : Type v) (γ : Type w) [ERep α] [ERep β] [ERep γ],
      getE (@Function.uncurry α β γ)) := by
  unfold Function.uncurry
  eff

@[effect] theorem can_eq_rec :
    Can (ALL (α : Sort u) (x y : α) (h : x = y) (motive : ∀ z, x = z → Type v)
      [∀ z e, ERep (motive z e)],
      INPUT z, getE (@Eq.rec _ x motive z y h)) := by
  eff_intro α x y h motive _ z
  subst y
  eff_change getE z
  eff

@[effect] theorem can_update :
    Can (ALL (α : Type u) (β : α → Type v) [ERep α] [∀ x, ERep (β x)] [DecidableEq α],
      decEqE α ⟶ₑ getE (Function.update (β := β))) := by
  unfold Function.update
  eff

end OAI.NumberTheory.Transcendence.Effective

/-!
# Case splitting

`eff_destruct x with [] [y z]` splits on x in an eff goal (e.g. on a list:
nil or cons). Give one bracketed group of names per constructor in order,
one name per argument (`eff_intro` style).

Leaves goals for prerequisites (typically compute x); then the original
goal in each case, after substituting x. Use distinct names to avoid surprises
when substitution reorders the context. If you want to keep an equation
instead of substitution (or the target to split on is not a variable) use
`eff_destruct h : t with ...`.

With `eff_destruct!`, prerequisites are solved automatically (like `eff`).

This works off case split lemmas, `@[effect]` lemmas delivering
`splitOnE x A` from prerequisites followed by an arrow input per
branch, wrapped with `eCase` and binding some parameters followed by a
last binder, an equation `x = ...`. See below for examples. Branches
don't *have* to correspond to constructors.
-/

namespace OAI.NumberTheory.Transcendence.Effective

@[expose] def splitOnE {α : Sort*} (_ : α) (A : ETask) : ETask := A
@[expose] def eCase (A : ETask) : ETask := A


universe u v

@[effect] theorem splitOn_bool :
    Can (INPUT x : Bool, ALL A : ETask,
      eCase (ALL _ : x = false, A) ⟶ₑ eCase (ALL _ : x = true, A) ⟶ₑ
      splitOnE x A) := by
  eff_intro x A n p
  eff_change A
  eff_cases h : x = true
  · eff
  · eff_apply p h
  · eff_apply n (by simpa using h)

@[effect] theorem splitOn_prod :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      INPUT p : α × β, ALL A : ETask,
      eCase (INPUT (x : α) (y : β), ALL _ : p = (x,y), A) ⟶ₑ
      splitOnE p A) := by
  eff_intro α β _ _ p A k
  eff_change A
  eff_apply k p.1 p.2 rfl <;> eff

@[effect] theorem splitOn_sigma :
    Can (ALL (α : Type u) (β : α → Type v) [ERep α] [∀ x, ERep (β x)],
      INPUT p : Sigma β, ALL A : ETask,
      eCase (INPUT (x : α) (y : β x), ALL _ : p = ⟨x,y⟩, A) ⟶ₑ
      splitOnE p A) := by
  eff_intro α β _ _ p A k
  eff_change A
  eff_apply k p.1 p.2 rfl <;> eff


@[effect] theorem splitOn_subtype :
    Can (ALL (α : Type u) [ERep α] (p : α → Prop),
      INPUT x : Subtype p, ALL A : ETask,
      eCase (INPUT y, ALL (h : p y) (_ : x = ⟨y,h⟩), A) ⟶ₑ
      splitOnE x A) := by
  eff_intro α _ p x A k
  eff_change A
  eff_apply k x.val x.property rfl
  eff

namespace Tactic

open Lean Meta Elab Lean.Elab.Tactic
meta section

def substLast (hole : Hole) (expected? : Option Expr := none)
    (keep : Bool := false) : MetaM MVarId := hole.goal.withContext do
  let some last := (← getLCtx).lastDecl | throwError "expected equality"
  let some (_, lhs, _) ← matchEq? last.type
    | throwError "expected equality in last binder (wrong number of names?)"
  if let some x := expected? then
    unless ← isDefEq lhs x do throwError "unexpected equality LHS"
  if keep then return hole.goal
  let .fvar id := lhs
    | throwError "expected variable to substitute; use equation name"
  if (← id.getDecl).isLet || (← hole.slot.getDecl).lctx.contains id then
    throwError "cannot substitute let or outer variable; use equation name"
  return (← substCore hole.goal last.fvarId).2


def splitPlan (tree : RuleTree) (x A : Expr) : MetaM Plan := do
  let target ← mkAppM ``splitOnE #[x, A]
  let path ← Index.encode { locals := ← getLCtx, pattern := false } target
  for rule in (Index.lookup tree path).mergeSort Rule.before do
    if let some p ← rule.plan? {} target then return p
  throwError "no splitOnE rule for{indentExpr x}"

def destruct (hole : Hole) (x : Expr) (eq? : Option Binder)
    (patterns : List (List IntroArg)) (auto : Bool) : TacticM (List MVarId) := do
  let tree ← getRules
  let plan ← splitPlan tree x hole.task
  let some src := plan.source? hole.env | throwError "eff environment mismatch"
  -- Create all subgoals and assign main goal first.
  let sub ← plan.subgoals.mapM fun A => do hole.new (← normalize A)
  hole.assign (plan.build hole.env src (sub.map (·.evidence)))
  let mut goals := #[]
  let mut pats := patterns
  for g in sub do
    if g.task.isAppOf ``eCase then
      let pat :: rest := pats | throwError "missing pattern for{indentExpr g.task}"
      pats := rest
      let g ← intros g (pat ++ [{ binder := eq?.getD {} }])
      goals := goals.push (← substLast g (some x) eq?.isSome)
    else if auto then
      Search.solveHole g {} tree
    else goals := goals.push g.goal
  unless pats.isEmpty do throwError "too many patterns"
  return goals.toList

syntax effCasePat := "[" introName* "]"
syntax effDestruct := &"eff_destruct " <|> &"eff_destruct! "


syntax effEquation := atomic(binderIdent " : ")

/-- Split cases using a splitOnE lemma; see Basic.lean. -/
elab kw:effDestruct eq:(effEquation)? t:term " with" pats:(ppSpace colGt effCasePat)* : tactic =>
  holeTactic fun hole => do
    let x ← instantiateMVars (← elabTerm t none)
    let eq? := eq.map fun b => readBinder ⟨b.raw[0]⟩
    let pats := pats.toList.map fun p => p.raw[1].getArgs.toList.map (readIntro ⟨·⟩)
    destruct hole x eq? pats (kw.raw[0][0].getAtomVal == "eff_destruct!")

end
end Tactic

/-!
# Recursion

Use
```
eff_rec ih on x y z => m
```
to introduce binders (as `eff_intro`), and get induction hypothesis
`ih` for the same task with the condition that the measure m is smaller.
This condition goes after the specified binders (as an ALL).

* Measure can refer to variables for ALL and INPUT binders (not arrows).
* Give distinct names (context can be reordered by subst).
* Measure should have a type with a well-founded <. Or specify your own
  well-founded relation by adding `using ...` after m (give well-foundedness
  proof). The type and relation are fixed, not dependent on the binders.
* Set `pp.funBinderTypes` to see the condition binder in the pretty printer.
* Often useful to combine with `eff_destruct`.

Ultimately this rests on Kleene's recursion theorem.
-/

namespace Tactic
namespace Rec

/-- Laws for restricting to a measure predicate. -/
structure Measured (ι : Sort u) (A : ETask) (B : (ι → Prop) → ETask) : Prop where
  collect {r} : (∀ i, Solves (B (fun j => i = j)) r) → Solves A r
  restrict {r} (p) : (∀ i, p i → Solves (B (fun j => i = j)) r) → Solves (B p) r

theorem meas_at (ι : Sort u) (A : ETask) (x : ι) :
    Measured ι A (fun p => ALL _ : p x, A) where
  collect h := h x rfl
  restrict _ h hx := h x hx rfl


theorem meas_all (ι : Sort u) (α : Sort v) (A : α → ETask) (B : α → (ι → Prop) → ETask)
    (h : ∀ x, Measured ι (A x) (B x)) :
    Measured ι (eAll A) (fun p => ALL x, B x p) where
  collect f x := (h x).collect fun i => f i x
  restrict p f x := (h x).restrict p fun i hi => f i hi x

theorem meas_arrow (ι : Sort u) (D A : ETask) (B : (ι → Prop) → ETask)
    (h : Measured ι A B) :
    Measured ι (D ⟶ₑ A) (fun p => D ⟶ₑ B p) where
  collect f x hx := h.collect fun i => f i x hx
  restrict p f x hx := h.restrict p fun i hi => f i hi x hx

theorem meas_input (ι : Sort u) (α : Sort v) [ERep α] (A : α → ETask)
    (B : α → (ι → Prop) → ETask) (h : ∀ x, Measured ι (A x) (B x)) :
    Measured ι (eInput A) (fun p => INPUT x, B x p) :=
  meas_all ι α _ (fun x p => getE x ⟶ₑ B x p)
    fun x => meas_arrow ι _ _ _ (h x)

theorem can_recur :
    Can (ALL (ι : Sort u) (r : ι → ι → Prop) (_ : WellFounded r) (A : ETask)
      (B : (ι → Prop) → ETask) (_ : Measured ι A B),
      (ALL i, B (fun j => r j i) ⟶ₑ B (fun j => i = j)) ⟶ₑ A) := by
  obtain ⟨c, hc⟩ := withSelf (f := fun n d => callE (ueval n 0) d)
    (partrec_callE (partrec_ueval.comp .fst (.const 0)) .snd).to₂
  refine ⟨Part.some c, ?_⟩
  intro ι r wf A B m step hstep
  rw [callE_some]
  obtain ⟨d, hd, h⟩ := hc step.num
  rw [step.spec] at h
  apply m.collect
  intro i
  induction i using wf.induction with
  | _ i ih =>
    rw [h]
    exact hstep i ⟨d, _, hd⟩ (m.restrict _ ih)

open Lean Meta Elab Lean.Elab.Tactic

meta section

structure Data where
  u : Level
  ι : Expr
  part : Expr
  proof : Expr

def Data.transform (m : Data) (fn : Expr → Expr) : Expr :=
  mkLambda `p .default (mkForall `i .default m.ι (mkSort 0)) (fn (mkBVar 0))

/-- Construct restriction operation and proof. -/
partial def buildMeasure (args : List IntroArg) (A : Expr) (stx : Syntax)
    (outer : LocalContext) : TacticM Data := do
  let arg :: args := args | do
    let i ← instantiateMVars (← elabTerm stx none)
    if i.hasExprMVar then throwError "measure should not have holes"
    let ι ← instantiateMVars (← inferType i)
    if ι.hasExprMVar || !(collectFVars {} ι).fvarIds.all outer.contains then
      throwError "measure must have fixed type"
    let u ← getLevel ι
    let proof := mkApp3 (mkConst ``meas_at [u]) ι A i
    let part := (← inferType proof).appArg!
    return { u, ι, proof, part }
  Meta.withIncRecDepth do
    match ← view A with
    | .arrow C D =>
      let m ← buildMeasure args D stx outer
      let proof := mkApp5 (mkConst ``meas_arrow [m.u]) m.ι C D m.part m.proof
      let part := m.transform fun p => mkApp2 (mkConst ``eArrow) C (mkApp m.part p)
      return { m with proof, part }


    | .all scope input =>
      -- Use surface names for the restricted telescope; retain originals
      -- when user gives underscores.
      let name ← arg.binder.name
      withLocalDecl name scope.bi scope.α fun x => do
        let (D, inst?) ← if input then do
            let .arrow C D ← form (scope.atArg x) | throwError "expected input arrow"
            -- Not normalized: C still syntactic getE.
            unless C.isAppOfArity ``getE 3 do throwError "expected input domain"
            pure (D, some (C.getArg! 1))
          else pure (scope.atArg x, none)
        let m ← buildMeasure args D stx outer
        let (pfFn, taskFn) := if let some inst := inst? then
            (mkApp3 (mkConst ``meas_input [m.u, scope.u]) m.ι scope.α inst,
             mkApp2 (mkConst ``eInput [scope.u]) scope.α inst)
          else
            (mkApp2 (mkConst ``meas_all [m.u, scope.u]) m.ι scope.α,
             mkApp (mkConst ``eAll [scope.u]) scope.α)
        let b ← mkLambdaFVars #[x] m.part
        let proof := mkApp3 pfFn (← mkLambdaFVars #[x] D) b (← mkLambdaFVars #[x] m.proof)
        let n := if arg.binder.id?.isSome then name else scope.name
        let part := m.transform fun _ =>
          mkApp taskFn (mkLambda n scope.bi scope.α (mkApp2 b (mkBVar 0) (mkBVar 1)))
        return { m with proof, part }
    | _ => throwError "expected input, arrow or ALL"

def relation (using? : Option Syntax) (m : Data) : TacticM (Expr × Expr) := do
  let pf ← if let some stx := using? then instantiateMVars (← elabTerm stx none)
    else
      -- Default: LT
      mkAppOptM ``wellFounded_lt #[m.ι, none, none]
  if pf.hasExprMVar then throwError "well-foundedness proof should not have holes"
  let some ty ← withDefault <| whnfUntil (← inferType pf) ``WellFounded
    | throwError "expected well-foundedness proof"
  unless ← isDefEqD (ty.getArg! 0) m.ι do throwError "measure type mismatch"
  return (ty.appArg!, pf)

open Apply

def applyRecur (hole : Hole) (m : Data) (rel wf : Expr) : MetaM Hole := do
  let mut p ← ofProof (mkConst ``can_recur [m.u])
  for arg in [m.ι, rel, wf, hole.task, m.part, m.proof] do
    let .all scope _ ← view p.result | throwError "expected ALL"
    p := p.spec scope arg
  let .arrow A B ← view p.result | throwError "expected arrow"
  p := p.step (.arg A B) B
  let some src := p.source? hole.env | throwError "eff environment mismatch"
  let g ← hole.new (← Core.betaReduce A)
  hole.assign (p.build hole.env src #[g.evidence])
  return g


def recurse (hole : Hole) (ih : Binder) (args : List IntroArg) (meas : Syntax)
    (using? : Option Syntax) : TacticM MVarId := do
  let m ← buildMeasure args hole.task meas (← getLCtx)
  let (rel, wf) ← relation using? m
  let g ← applyRecur hole m rel wf
  let anon : IntroArg := { binder := {} }
  let g ← intros g (anon :: { binder := ih } :: (args ++ [anon]))
  substLast g

/-- Introduce binders with recursion on a measure; see Basic.lean. -/
elab &"eff_rec " ih:binderIdent ppSpace &"on" args:(ppSpace colGt introName)+
    " => " m:term u:(" using " term)? : tactic =>
  holeTactic fun hole => do
    let g ← recurse hole (readBinder ih) (args.toList.map readIntro) m
      (u.map fun stx => stx.raw[1])
    return [g]

end
end Rec
end Tactic

end OAI.NumberTheory.Transcendence.Effective
