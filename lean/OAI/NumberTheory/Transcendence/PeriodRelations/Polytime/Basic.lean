module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Tactic.Basic
public meta import Lean.Meta.Tactic.Subst

/-!
# Basic logical ops, tuples, word ops, destruct

Algorithm library start. Inspired by & adapting OAI.NumberTheory.Transcendence.Eff.Basic.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Polytime

universe u v w

/-- Can compute f on inputs. -/
@[expose] def ApplyP {α : Sort u} {β : α → Sort v} [PRep α] [∀ x, PRep (β x)]
    (f : ∀ x, β x) := INPUTP x, Get (f x)

@[expose] def ApplyP₂ {α : Sort u} {β : α → Sort v} {γ : ∀ x, β x → Sort w}
    [PRep α] [∀ x, PRep (β x)] [∀ x y, PRep (γ x y)]
    (f : ∀ x y, γ x y) := INPUTP (x : α) (y : β x), Get (f x y)

/-! ### Word codes -/

theorem canPT_word (A : PTask wₚ) :
    CanPT A ↔ ∃ w, A.accepts w :=
  ⟨fun ⟨r, _, h⟩ => ⟨ULift.down r, h⟩, fun ⟨w,h⟩ => ⟨ULift.up w, Quick.const w, h⟩⟩

@[pt_rule low] theorem constWord (w : PWord) : CanPT (Get w) :=
  (canPT_word _).mpr ⟨_,rfl⟩

theorem asWord :
    CanPT (ALLP A : PTask wₚ, A ⟶ₚ FINDP w, A.accepts w) :=
  ⟨fun r => r, fun _ _ _ h => h, fun _ r h => ⟨ULift.down r,h,rfl⟩⟩

theorem ofWord :
    CanPT (ALLP A : PTask wₚ, INPUTP w, ALLP _ : A.accepts w, A) := by
  refine ⟨fun r => r, fun _ _ _ h => h, ?_⟩
  rintro A w ⟨w'⟩ (h : w' = w)
  subst w'
  exact id

theorem quick_apply {f : PWord → PWord} (h : Quick f) : CanPT (ApplyP f) :=
  ⟨fun x => ULift.up (f (ULift.down x)),
   fun _ _ _ g => Quick.comp h g,
   fun _ _ e => congrArg f e⟩

@[pt_rule] theorem word_pair : CanPT (ApplyP₂ PWord.pair) := by
  pt_intro x y
  pt_have h : Get x ⋏ₚ Get y
  · pt
  pt_obtain z hz := asWord (Get x ⋏ₚ Get y)
  · pt
  pt_via z
  · pt
  obtain ⟨_,_,rfl,rfl,rfl⟩ := hz; rfl

@[pt_rule] theorem word_left : CanPT (ApplyP PWord.left) := quick_apply .left

@[pt_rule] theorem word_right : CanPT (ApplyP PWord.right) := quick_apply .right

@[pt_rule] theorem word_size : CanPT (ApplyP PWord.size) := quick_apply .size

@[pt_rule] theorem word_len : CanPT (ApplyP PWord.len) := quick_apply .len

@[pt_rule] theorem word_unary : CanPT (ApplyP PWord.unary) := by
  pt_intro n
  pt_change Get n
  pt

@[pt_rule] theorem proof_get :
    CanPT (ALLP (p : Prop) (h : p), Get h) := by
  pt_intro p h
  pt_rep
  pt

instance : PRep Empty := ⟨fun _ => Get PWord.nil⟩

instance : PRep PEmpty.{u+1} := ⟨fun _ => Get PWord.nil⟩

/-! ### Logic -/

@[pt_rule] theorem can_ite :
    CanPT (ALLP (α : Type u) [PRep α] (p : Prop) [Decidable p],
      Get p ⟶ₚ ALLP x y : α,
        (ALLP _ : p, Get x) ⟶ₚ (ALLP _ : ¬p, Get y) ⟶ₚ Get (if p then x else y)) := by
  pt_intro α _ p _ _ x y _ _
  pt_cases h : p
  · pt
  · rw [ite_eq_left h]; pt
  · rw [ite_eq_right h]; pt

@[pt_rule] theorem can_dite :
    CanPT (ALLP (α : Type u) [PRep α] (p : Prop) [Decidable p],
      Get p ⟶ₚ ALLP (x : p → α) (y : ¬p → α),
        (ALLP h, Get (x h)) ⟶ₚ (ALLP h, Get (y h)) ⟶ₚ Get (if h : p then x h else y h)) := by
  pt_intro α _ p _ _ x y _ _
  pt_cases h : p
  · pt
  · rw [dite_eq_left h]; pt
  · rw [dite_eq_right h]; pt

@[pt_rule] theorem pt_trueProp : CanPT (Get True) := by pt_true; trivial
@[pt_rule] theorem pt_falseProp : CanPT (Get False) := by pt_false; simp

@[pt_rule] theorem pt_not : CanPT (ApplyP Not) := by
  classical
  pt_intro p
  pt_via if p then False else True
  · pt
  · split <;> simp_all

@[pt_rule] theorem pt_and : CanPT (ApplyP₂ And) := by
  classical
  pt_intro p q
  pt_via if p then q else False
  · pt
  · split <;> simp_all

@[pt_rule] theorem pt_or : CanPT (ApplyP₂ Or) := by
  classical
  pt_intro p q
  pt_via if p then True else q
  · pt
  · split <;> simp_all

@[pt_rule] theorem pt_iff : CanPT (ApplyP₂ Iff) := by
  classical
  pt_intro p q
  pt_via if p then q else ¬q
  · pt
  · split <;> simp_all

@[pt_rule] theorem pt_imp : CanPT (INPUTP p : Prop, ALLP q : p → Prop,
    (ALLP h, Get (q h)) ⟶ₚ Get (∀ h, q h)) := by
  classical
  pt_intro p q _
  pt_via if h : p then q h else True
  · pt
  · split <;> simp_all

@[pt_rule] theorem pt_existsImp :
    CanPT (INPUTP p : Prop, ALLP q : p → Prop,
    (ALLP h, Get (q h)) ⟶ₚ Get (∃ h, q h)) := by
  pt_intro p q _
  pt_via ¬ ∀ h, ¬ q h
  · pt
  · simp

@[pt_rule] theorem can_prop_eq : CanPT (EqP Prop) := by
  pt_intro p q
  rw [eq_iff_iff]
  pt

@[pt_rule] theorem can_ne :
    CanPT (ALLP (α : Sort u) (x y : α), Get (x = y) ⟶ₚ Get (x ≠ y)) := by
  pt_intro α x y _
  pt_change Get (¬ x = y)
  pt

/-! ### Bool -/

@[pt_rule] theorem pt_bool_true : CanPT (Get true) := by pt_rep; pt
@[pt_rule] theorem pt_bool_false : CanPT (Get false) := by pt_rep; pt

@[pt_rule] theorem pt_bool_toNat : CanPT (ApplyP Bool.toNat) := by
  pt_intro b
  pt_change Get b
  pt

@[pt_rule] theorem pt_bool_coe : CanPT (ApplyP (fun b : Bool => b = true)) := by
  pt_intro b
  rw [show Get (b = true) = Get b by
    change Get (@decide (b = true) (Classical.propDecidable _)) = _
    simp]
  pt

@[pt_rule] theorem can_bool_eq : CanPT (EqP Bool) := by
  pt_intro a b
  rw [Bool.eq_iff_iff]
  pt

@[pt_rule] theorem can_decide :
    CanPT (ALLP (p : Prop) [Decidable p], Get p ⟶ₚ Get (decide p)) := by
  pt_intro p _ _
  pt_via if p then true else false
  · pt
  · simp

@[pt_rule] theorem can_cond :
    CanPT (ALLP (α : Type u) [PRep α], INPUTP b : Bool, INPUTP x y : α, Get (cond b x y)) := by
  pt_intro α _ b x y
  pt_via if b then x else y
  · pt
  · cases b <;> rfl

@[pt_rule] theorem pt_bool_not : CanPT (ApplyP Bool.not) := by
  pt_intro b
  pt_via decide (b ≠ true)
  · pt
  · simp

@[pt_rule] theorem pt_bool_and : CanPT (ApplyP₂ Bool.and) := by
  pt_intro a b
  pt_via decide (a ∧ b)
  · pt
  · simp

@[pt_rule] theorem pt_bool_or : CanPT (ApplyP₂ Bool.or) := by
  pt_intro a b
  pt_via decide (a ∨ b)
  · pt
  · simp

@[pt_rule] theorem pt_bool_xor : CanPT (ApplyP₂ Bool.xor) := by
  pt_intro a b
  pt_via decide (a ≠ b)
  · pt
  · cases a <;> cases b <;> rfl

@[pt_rule] theorem can_beq :
    CanPT (ALLP (α : Type u) [BEq α] [LawfulBEq α] (x y : α),
      Get (x = y) ⟶ₚ Get (x == y)) := by
  classical
  pt_intro α _ _ x y _
  pt_via decide (x = y)
  · pt
  · rw [Bool.eq_iff_iff]; simp

@[pt_rule] theorem can_bne :
    CanPT (ALLP (α : Type u) [BEq α] (x y : α), Get (x == y) ⟶ₚ Get (x != y)) := by
  pt_intro α _ x y _
  pt_change Get (!(x == y))
  pt

/-! ### Prod -/

@[pt_rule] theorem can_pair :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      ApplyP₂ (@Prod.mk α β)) := by
  pt_intro α β _ _ x y
  pt_rep
  pt

@[pt_rule] theorem can_fst :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      ApplyP (@Prod.fst α β)) := by
  pt_intro α β _ _ (p,h)
  pt_apply h pt_fst

@[pt_rule] theorem can_snd :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      ApplyP (@Prod.snd α β)) := by
  pt_intro α β _ _ (p,h)
  pt_apply h pt_snd

@[pt_rule] theorem can_pair_swap :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      ApplyP (@Prod.swap α β)) := by
  pt_intro α β _ _ p
  pt_change Get (p.2, p.1)
  pt

universe z

@[pt_rule] theorem can_prod_eq :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      EqP α ⟶ₚ EqP β ⟶ₚ EqP (α × β)) := by
  pt_intro α β _ _ _ _ p q
  rw [Prod.ext_iff]
  pt

/-! ### Sigma -/

@[pt_rule] theorem can_sigma :
    CanPT (ALLP (α : Type u) (β : α → Type v) [PRep α] [∀ x, PRep (β x)],
      ApplyP₂ (@Sigma.mk α β)) := by
  pt_intro α β _ _ x y
  pt_rep
  pt

@[pt_rule] theorem can_sigma_fst :
    CanPT (ALLP (α : Type u) (β : α → Type v) [PRep α] [∀ x, PRep (β x)],
      ApplyP (@Sigma.fst α β)) := by
  pt_intro α β _ _ (p,h)
  pt_apply h pt_fst

@[pt_rule] theorem can_sigma_snd :
    CanPT (ALLP (α : Type u) (β : α → Type v) [PRep α] [∀ x, PRep (β x)],
      ApplyP (@Sigma.snd α β)) := by
  pt_intro α β _ _ (p,h)
  pt_apply h pt_snd

@[pt_rule] theorem can_sigma_eq :
    CanPT (ALLP (α : Type u) (β : α → Type v) [PRep α] [∀ x, PRep (β x)],
      EqP α ⟶ₚ (INPUTP x, EqP (β x)) ⟶ₚ EqP (Sigma β)) := by
  pt_intro α β _ _ _ _ (p,hp) (q,hq)
  pt_cases h : p.1 = q.1
  · pt
  · obtain ⟨x,y⟩ := p
    obtain ⟨x',y'⟩ := q
    change x = x' at h
    subst x'
    pt_change Get x ⋏ₚ Get y at hp
    pt_change Get x ⋏ₚ Get y' at hq
    rw [Sigma.mk.inj_iff]
    simp
    pt
  · pt_false
    exact fun e => h (congrArg _ e)

/-! ### Subtype -/

@[pt_rule] theorem can_subtype :
    CanPT (ALLP (α : Type u) [PRep α] (p : α → Prop),
      ApplyP₂ (@Subtype.mk α p)) := by
  pt_intro α _ p x _
  pt_change Get x
  pt

@[pt_rule] theorem can_subtype_val :
    CanPT (ALLP (α : Type u) [PRep α] (p : α → Prop),
      ApplyP (@Subtype.val α p)) := by
  pt_intro α _ p x
  pt_change Get x
  pt

@[pt_rule] theorem can_subtype_eq :
    CanPT (ALLP (α : Type u) [PRep α] (p : α → Prop),
      EqP α ⟶ₚ EqP (Subtype p)) := by
  pt_intro α _ p _ x y
  rw [Subtype.ext_iff]
  pt

/-! ### Trivial types -/

@[pt_rule] theorem can_punit : CanPT (ALLP x : PUnit.{u+1}, Get x) := by
  pt_intro x
  pt_rep
  pt

@[pt_rule] theorem can_pempty : CanPT (ALLP x : PEmpty.{u+1}, Get x) := by
  pt_intro x
  pt_abort
  exact x.elim

@[pt_rule] theorem can_empty : CanPT (ALLP x : Empty, Get x) := by
  pt_intro x
  pt_abort
  exact x.elim

@[pt_rule low] theorem can_eq_trivial :
    CanPT (ALLP (α : Sort u) [Subsingleton α] (x y : α), Get (x = y)) := by
  pt_intro _ _ _ _
  pt_true
  apply Subsingleton.elim

@[pt_rule] theorem can_false_elim :
    CanPT (ALLP (α : Sort u) [PRep α] (h : False), Get (h.elim : α)) := by
  pt_intro α _ h
  pt_abort
  exact h

@[pt_rule] theorem can_empty_elim :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP (@Empty.elim α)) := by
  pt_intro α _ x
  pt_abort
  exact x.elim

@[pt_rule] theorem can_pempty_elim :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP (fun x : PEmpty.{v+1} => (x.elim : α))) := by
  pt_intro α _ x
  pt_abort
  exact x.elim

@[pt_rule] theorem can_ulift_up :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP (@ULift.up.{v} α)) := by
  pt_intro α _ x
  pt_change Get x
  pt

@[pt_rule] theorem can_ulift_down :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP (@ULift.down.{v} α)) := by
  pt_intro α _ x
  pt_change Get x
  pt

@[pt_rule] theorem can_ulift_eq :
    CanPT (ALLP (α : Type u) [PRep α],
      EqP α ⟶ₚ EqP (ULift.{v} α)) := by
  pt_intro α _ _ x y
  rw [ULift.ext_iff]
  pt

/-! ### Function combinators, casts -/

@[pt_rule] theorem can_id :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP (@id α)) := by
  pt_intro α _ x
  pt_change Get x
  pt

@[pt_rule] theorem can_const :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      ApplyP₂ (@Function.const α β)) := by
  unfold Function.const
  pt

@[pt_rule] theorem can_eq_rec :
    CanPT (ALLP (α : Sort u) (x y : α) (h : x = y) (motive : ∀ z, x = z → Type v)
      [∀ z e, PRep (motive z e)],
      INPUTP z, Get (@Eq.rec _ x motive z y h)) := by
  pt_intro α x y h motive _ z
  subst y
  pt_change Get z
  pt

end OAI.NumberTheory.Transcendence.PeriodRelations.Polytime

/-!
# Case splitting

`pt_destruct x with [] [y z]` splits on x in an pt goal (e.g. on a list:
nil or cons). Give one bracketed group of names per constructor in order,
one name per argument (`pt_intro` style).

Leaves goals for prerequisites (typically compute x); then the original
goal in each case, after substituting x. Use distinct names to avoid surprises
when substitution reorders the context. If you want to keep an equation
instead of substitution (or the target to split on is not a variable) use
`pt_destruct h : t with ...`.

With `pt_destruct!`, prerequisites are solved automatically (like `pt`).

This works off case split lemmas, `@[pt_rule]` lemmas delivering
`splitOnE x A` from prerequisites followed by an arrow input per
branch, wrapped with `eCase` and binding some parameters followed by a
last binder, an equation `x = ...`. See below for examples. Branches
don't *have* to correspond to constructors.
-/

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Polytime

variable {s : Shape}

@[expose] def splitOnE {α : Sort*} (_ : α) (A : PTask s) : PTask s := A
@[expose] def eCase (A : PTask s) : PTask s := A

universe u v

@[pt_rule] theorem splitOn_bool :
    CanPT (INPUTP x : Bool, ALLP A : PTask s,
      eCase (ALLP _ : x = false, A) ⟶ₚ eCase (ALLP _ : x = true, A) ⟶ₚ
      splitOnE x A) := by
  pt_intro x A n p
  pt_change A
  pt_cases h : x = true
  · pt
  · pt_apply p h
  · pt_apply n (by simpa using h)

@[pt_rule] theorem splitOn_prod :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      INPUTP p : α × β, ALLP A : PTask s,
      eCase (INPUTP (x : α) (y : β), ALLP _ : p = (x,y), A) ⟶ₚ
      splitOnE p A) := by
  pt_intro α β _ _ p A k
  pt_change A
  pt_apply k p.1 p.2 rfl <;> pt

@[pt_rule] theorem splitOn_sigma :
    CanPT (ALLP (α : Type u) (β : α → Type v) [PRep α] [∀ x, PRep (β x)],
      INPUTP p : Sigma β, ALLP A : PTask s,
      eCase (INPUTP (x : α) (y : β x), ALLP _ : p = ⟨x,y⟩, A) ⟶ₚ
      splitOnE p A) := by
  pt_intro α β _ _ p A k
  pt_change A
  pt_apply k p.1 p.2 rfl <;> pt

@[pt_rule] theorem splitOn_subtype :
    CanPT (ALLP (α : Type u) [PRep α] (p : α → Prop),
      INPUTP x : Subtype p, ALLP A : PTask s,
      eCase (INPUTP y, ALLP (h : p y) (_ : x = ⟨y,h⟩), A) ⟶ₚ
      splitOnE x A) := by
  pt_intro α _ p x A k
  pt_change A
  pt_apply k x.val x.property rfl
  pt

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
  let some src := ← plan.source? hole.env | throwError "pt environment mismatch"
  -- Create all subgoals and assign main goal first.
  let sub ← plan.subgoals.mapM fun A => do hole.new (← normalize A)
  hole.assign (← plan.build hole.env src (← sub.mapM fun g => g.evidence))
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

syntax ptCasePat := "[" introName* "]"
syntax ptDestruct := &"pt_destruct " <|> &"pt_destruct! "

syntax ptEquation := atomic(binderIdent " : ")

/-- Split cases using a splitOnE lemma; see Basic.lean. -/
elab kw:ptDestruct eq:(ptEquation)? t:term " with" pats:(ppSpace colGt ptCasePat)* : tactic =>
  holeTactic fun hole => do
    let x ← instantiateMVars (← elabTerm t none)
    let eq? := eq.map fun b => readBinder ⟨b.raw[0]⟩
    let pats := pats.toList.map fun p => p.raw[1].getArgs.toList.map (readIntro ⟨·⟩)
    destruct hole x eq? pats (kw.raw[0][0].getAtomVal == "pt_destruct!")

end
end Tactic

end OAI.NumberTheory.Transcendence.PeriodRelations.Polytime
