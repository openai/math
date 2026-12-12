module

public import OAI.NumberTheory.Transcendence.ACF.Defs
public import OAI.NumberTheory.Transcendence.Eff.Finite

@[expose] public section
namespace OAI.NumberTheory.Transcendence.ACF
open Effective

noncomputable section

/-- Symbolic map of represented types, from a base scene onward.
Input conventions for this argument are different from Pi representation:
here the input must be *symbolically* given itself. -/
def sym {w : World} {X Y : Type} [SRep w X] [SRep w Y]
    (Γ : Scene w) (f : X → Y) : ETask :=
  ALL (δ : Scene w) (x : X), arity (Γ.push δ) ⟶ₑ sd (Γ.push δ) x ⟶ₑ sd (Γ.push δ) (f x)

class Logic : Prop where
  static : Can (ALL (w : World) (Γ : Scene w), INPUT p : Prop, sd Γ p)
  sd_not : Can (ALL (w : World) (Γ : Scene w) (p : Prop), sd Γ p ⟶ₑ sd Γ (¬p))
  sd_and : Can (ALL (w : World) (Γ : Scene w) (p q : Prop),
    sd Γ p ⟶ₑ sd Γ q ⟶ₑ sd Γ (p ∧ q))
  sd_exists_tuple : Can (ALL (w : World) (Γ : Scene w), INPUT n : ℕ,
    ALL P : (Fin n → w.K) → Prop, arity Γ ⟶ₑ sym Γ P ⟶ₑ sd Γ (∃ x, P x))
  sd_var : Can (ALL (w : World) (Γ : Scene w), INPUT i, sd Γ (Γ.vars i))
  sd_zero : Can (ALL (w : World) (Γ : Scene w), sd Γ (0 : w.K))
  sd_one : Can (ALL (w : World) (Γ : Scene w), sd Γ (1 : w.K))
  sd_const : Can (ALL (w : World) (Γ : Scene w), INPUT a, sd Γ (w.ι a))
  eq_elem : Can (ALL w : World, equality w w.K)
  sd_add : Can (ALL (w : World) (Γ : Scene w) (x y : w.K),
    sd Γ x ⟶ₑ sd Γ y ⟶ₑ sd Γ (x + y))
  sd_mul : Can (ALL (w : World) (Γ : Scene w) (x y : w.K),
    sd Γ x ⟶ₑ sd Γ y ⟶ₑ sd Γ (x * y))
  identify : Can (ALL (w : World) (Γ : Scene w) (x : w.K),
    arity Γ ⟶ₑ sym Γ (fun y => x = y) ⟶ₑ sd Γ x)

attribute [effect 0] Logic.static
attribute [effect] Logic.sd_not Logic.sd_and Logic.sd_var Logic.sd_zero Logic.sd_one
  Logic.sd_const Logic.eq_elem Logic.sd_add Logic.sd_mul

end

/-! ## Tactic -/

namespace Solver
open Lean Meta
open OAI.NumberTheory.Transcendence.Effective.Tactic
open OAI.NumberTheory.Transcendence.Effective.Tactic.Search

lemma via (s : EEnv) (e : EProg) (w : World) (X : Type) [SRep w X] (Γ : Scene w)
    (x y : X) (h : Runs s e (sd Γ y)) (he : y = x) :
    Runs s e (sd Γ x) := he ▸ h

meta section

structure Shape where
  w : Expr
  X : Expr
  inst : Expr
  scene : Expr
  val : Expr

def Shape.task (t : Shape) :=
  mkApp5 (mkConst ``sd) t.w t.X t.inst t.scene t.val

def shape (A : Expr) : Shape :=
  ⟨A.getArg! 0, A.getArg! 1, A.getArg! 2, A.getArg! 3, A.getArg! 4⟩

def getShape (A : Expr) : MetaM Shape := withDefault do
  let some t ← whnfUntil A ``sd | throwError "expected sd"
  return shape t

def Shape.raw? (t : Shape) : MetaM (Option Expr) := withDefault do
  let i ← whnf t.inst
  unless i.isAppOfArity ``SRep.mk 4 do return none
  return some <| (mkApp2 (i.getArg! 2) t.scene t.val).headBeta

def root : DiscrTree.Key := .const ``sd 5

def separate (rules : RuleTree) : RuleTree × RuleTree :=
  if let some trie := rules.root.find? root then
    let s : RuleTree := {}
    ({ root := rules.root.erase root }, { root := s.root.insert root trie })
  else (rules, {})

def candidates (rules : RuleTree) (A : Expr) : MetaM (Array Rule) := do
  let path ← Index.encode { locals := ← getLCtx, pattern := false } A
  return (Index.lookup rules path).mergeSort Rule.before

partial def weakened (solve : Solve) (t : Shape) : SearchM Result := withIncRecDepth do
  let c := t.scene.headBeta
  unless c.isAppOfArity ``Scene.push 3 do return none
  let t' := {t with scene := c.getArg! 1}
  let r ← go t'
  let some ev := r | return none
  let h := mkApp8 (mkConst ``SRep.weaken) t.w t.X t.inst t'.scene c.appArg! t.val
    (mkApp2 (mkConst ``EProg.run) ev.prog (← here)) ev.proof
  return some ⟨ev.prog, h⟩
where
  -- Only try weakening from an actual local rule; don't re-enter
  -- the entire search at every prefix, e.g. to prove a quantifier.
  go (t' : Shape) : SearchM Result := do
    for rule in ← candidates (← read).localRules t'.task do
      if let some ev ← viaRule solve rule t'.task then return some ev
    weakened solve t'

/-- Function-like types with the symbolic representation via
ordinary-input functions. Also peels projections through such types. -/
def viaApp (solve : Solve) (t : Shape) : SearchM Result := do
  let .app f x := t.val | return none
  let T ← inferType f
  let u ← getLevel T
  unless ← isLevelDefEq u 1 do return none
  let .some i ← trySynthInstance (mkApp2 (mkConst ``SRep) t.w T) | return none
  let ft := {t with X := T, inst := i, val := f}
  let some r ← ft.raw? | return none
  let .all scope true ← form r | return none
  let mode := (← read).config.transparency
  unless ← withTransparency mode (do isDefEq scope.α (← inferType x)) do return none
  let .arrow A B ← form (scope.atArg x) | return none
  let ok ← withTransparency mode do
    if B.isAppOf ``sd then isDefEq B t.task
    else
      let some tRaw ← t.raw? | return false
      isDefEq B tRaw
  unless ok do return none
  let some fe ← solve ft.task | return none
  let some xe ← solve A | return none
  return some ((fe.spec x).apply (← here) A B xe)

def unfoldVal (v : Expr) (names : Array Name) : MetaM Expr := withReducible do
  let z ← whnfCore v
  if v != z then return z
  let user := v.getAppFn.constName?.any (names.contains ·)
  let z? ← if user then withDefault (unfoldDefinition? v) else unfoldDefinition? v
  if let some z := z? then whnfCore z else return v

def hook (globalSd : RuleTree) : Hook := fun solve A => do
  unless A.isAppOfArity ``sd 5 do return none
  let t := shape A
  let val ← strip t.val
  if val != t.val then return ← solve {t with val}.task
  if let some ev ← weakened solve t then return some ev
  let (normal, late) := (← candidates globalSd A).partition (·.priority > 0)
  for rule in normal do
    if let some ev ← viaRule solve rule A then return some ev
  if t.val.isLambda && t.inst.headBeta.isAppOf ``SRep.pi then
    if let some r ← t.raw? then
      if let some ev ← solve r then return some ev
  if let some ev ← viaApp solve t then return some ev
  let v ← unfoldVal t.val (← read).config.unfoldValues
  if t.val != v then
    if let some ev ← solve {t with val := v}.task then return some ev
  for rule in late do
    if let some ev ← viaRule solve rule A then return some ev
  return none

open Elab Lean.Elab.Tactic

/-- Like `eff` (same conventions/limitations), adding sd-specific steps:
weakening of local hypotheses, Pi application, lambda introduction,
abbreviation unfolding (`unfoldVal` options like `eff`). -/
elab &"acf_eff" opts:effOpts : tactic =>
  holeTactic fun hole => do
    let (cfg, rules) ← parseEffOpts opts
    let (other, symRules) := separate rules
    solveHole hole cfg other (hook symRules)
    return []

elab &"acf_rep" h:(effLoc)? : tactic =>
  holeTactic fun hole =>
    changeTask hole (fun e => do
      let some r ← (← getShape e).raw? | throwError "cannot unfold sd"
      return r) (readLoc h)

elab &"acf_via " val:term : tactic => holeTactic fun hole => do
  let t ← getShape hole.task
  let (y, gs) ← elabWithHoles val t.X
  let g ← mkHole hole.env hole.slot {t with val := y}.task (← hole.goal.getTag)
  let h ← hole.newProof (← mkEq y t.val)
  setProof hole.goal <| mkAppN (mkConst ``via)
    #[hole.env, mkMVar hole.slot, t.w, t.X, t.inst, t.scene, t.val, y, mkMVar g.goal, h]
  return gs ++ [g.goal, h.mvarId!]

end
end Solver

noncomputable section

namespace Scene
variable {w : World}

@[simp] lemma push_empty (Γ : Scene w) : Γ.push (empty w) = Γ := by
  cases Γ
  unfold push empty
  congr 1
  funext i
  exact Fin.append_left _ _ i

lemma ext_cast {Γ δ : Scene w} (h : Γ.n = δ.n)
    (he : Γ.vars = δ.vars ∘ Fin.cast h) : Γ = δ := by
  cases Γ
  cases δ
  cases h
  exact congrArg _ he

@[simp] lemma empty_push (Γ : Scene w) : (empty w).push Γ = Γ := by
  symm
  refine ext_cast (Nat.zero_add _).symm (funext fun i => ?_)
  rw [Function.comp_apply]
  simp [push, empty]

lemma push_assoc (Γ δ ε : Scene w) : (Γ.push δ).push ε = Γ.push (δ.push ε) :=
  ext_cast (Nat.add_assoc ..) (Fin.append_assoc ..)

class IsPrefix (Γ δ : Scene w) : Prop where
  out : ∃ ε, δ = Γ.push ε

instance (Γ : Scene w) : IsPrefix Γ Γ := ⟨empty w, (push_empty Γ).symm⟩

instance (Γ : Scene w) : IsPrefix (empty w) Γ := ⟨Γ, (empty_push Γ).symm⟩

instance (Γ δ ε : Scene w) [h : IsPrefix Γ δ] : IsPrefix Γ (δ.push ε) := by
  obtain ⟨η, rfl⟩ := h.out
  exact ⟨η.push ε, push_assoc ..⟩

end Scene

instance SRep.set {w : World} {X : Type} [SRep w X] : SRep w (Set X) where
  task Γ s := sym Γ (fun x => x ∈ s)
  weaken := by
    intro Γ δ s r h ε
    dsimp only
    rw [Scene.push_assoc]
    exact h _

lemma sym_prefix : Can (ALL (w : World) (X Y : Type) [SRep w X] [SRep w Y]
    (Γ : Scene w) (f : X → Y), sym Γ f ⟶ₑ
    ALL (δ : Scene w) [Γ.IsPrefix δ] (x : X), arity δ ⟶ₑ sd δ x ⟶ₑ sd δ (f x)) := by
  eff_intro w X Y _ _ Γ f h δ p
  obtain ⟨ε, he⟩ := p.out
  rw [he]
  eff_apply h ε

lemma weaken : Can (ALL (w : World) (X : Type) [SRep w X] (Γ : Scene w) (x : X),
    sd Γ x ⟶ₑ ALL (δ : Scene w) [Γ.IsPrefix δ], sd δ x) := by
  eff_intro w X _ Γ x _ δ p
  obtain ⟨ε, he⟩ := p.out
  rw [he]
  acf_eff

@[effect] lemma sd_setOf : Can (ALL (w : World) (X : Type) [SRep w X] (Γ : Scene w)
    (p : X → Prop), sym Γ p ⟶ₑ sd Γ {x | p x}) := by
  eff_intro w X _ Γ p h
  eff_change sym Γ p
  eff_apply h

@[effect] lemma sd_mem : Can (ALL (w : World) (X : Type) [SRep w X] (Γ : Scene w)
    (x : X) (s : Set X), arity Γ ⟶ₑ sd Γ s ⟶ₑ sd Γ x ⟶ₑ sd Γ (x ∈ s)) := by
  eff_intro w X _ Γ x s _ h _
  eff_apply sym_prefix w X Prop Γ (fun x => x ∈ s) Γ x
  · acf_rep at h
    eff_apply h
  all_goals eff

@[effect] lemma arity_empty : Can (ALL w, arity (Scene.empty w)) := by
  eff_intro w
  eff_change getE (0 : ℕ)
  eff

@[effect] lemma arity_push : Can (ALL (w : World) (Γ δ : Scene w),
    arity Γ ⟶ₑ arity δ ⟶ₑ arity (Γ.push δ)) := by
  eff_intro w Γ δ _ _
  eff_change getE (Γ.n + δ.n)
  eff

/-! ## Logical rules -/
variable [Logic]

@[effect] lemma sd_imp : Can (ALL (w : World) (Γ : Scene w) (p q : Prop),
    sd Γ p ⟶ₑ sd Γ q ⟶ₑ sd Γ (p → q)) := by
  eff_intro w Γ p q _ _
  acf_via ¬(p ∧ ¬q)
  · acf_eff
  · simp

@[effect] lemma sd_iff : Can (ALL (w : World) (Γ : Scene w) (p q : Prop),
    sd Γ p ⟶ₑ sd Γ q ⟶ₑ sd Γ (p ↔ q)) := by
  eff_intro w Γ p q _ _
  rw [iff_iff_implies_and_implies]
  acf_eff

@[effect] lemma sd_or : Can (ALL (w : World) (Γ : Scene w) (p q : Prop),
    sd Γ p ⟶ₑ sd Γ q ⟶ₑ sd Γ (p ∨ q)) := by
  eff_intro w Γ p q _ _
  rw [or_iff_not_imp_left]
  acf_eff

@[effect] lemma sd_ne : Can (ALL (w : World) (Γ : Scene w) (X : Type) (x y : X),
    sd Γ (x = y) ⟶ₑ sd Γ (x ≠ y)) := by
  unfold Ne
  acf_eff

@[effect 1200] lemma sd_forall_list : Can (ALL (w : World) (Γ : Scene w)
    (α : Type) [ERep α] (p : α → Prop), (INPUT x, sd Γ (p x)) ⟶ₑ
    INPUT l : List α, sd Γ (∀ x ∈ l, p x)) := by
  eff_intro w Γ α _ p _
  eff_apply can_list_induction α (fun l => sd Γ (∀ x ∈ l, p x))
  · simp; acf_eff
  eff_intro x l _
  rw [List.forall_mem_cons]
  acf_eff

@[effect 1200] lemma sd_exists_list : Can (ALL (w : World) (Γ : Scene w)
    (α : Type) [ERep α] (p : α → Prop), (INPUT x, sd Γ (p x)) ⟶ₑ
    INPUT l : List α, sd Γ (∃ x ∈ l, p x)) := by
  eff_intro w Γ α _ p _ l
  acf_via ¬(∀ x ∈ l, ¬p x)
  · acf_eff
  · simp

@[effect 300] lemma sd_forall_finite : Can (ALL (w : World) (Γ : Scene w)
    (α : Type) [ERep α] (p : α → Prop), listAll α ⟶ₑ
    (INPUT x, sd Γ (p x)) ⟶ₑ sd Γ (∀ x, p x)) := by
  eff_intro w Γ α _ p h _
  eff_obtain l hl := h
  acf_via ∀ x ∈ l, p x
  · acf_eff
  · simp [hl]

@[effect 300] lemma sd_exists_finite : Can (ALL (w : World) (Γ : Scene w)
    (α : Type) [ERep α] (p : α → Prop), listAll α ⟶ₑ
    (INPUT x, sd Γ (p x)) ⟶ₑ sd Γ (∃ x, p x)) := by
  eff_intro w Γ α _ p _ _
  acf_via ¬(∀ x, ¬p x)
  · acf_eff
  · simp

lemma sd_exists_mem : Can (ALL (w : World) (Γ : Scene w)
    (X : Type) [SRep w X] (s : Set X) (p : X → Prop), presentSub (w := w) s ⟶ₑ
    arity Γ ⟶ₑ sym Γ p ⟶ₑ sd Γ (∃ x ∈ s, p x)) := by
  eff_intro w Γ X _ s p h _ _
  eff_obtain n (hn) := h
  eff_obtain f hf := hn eff_snd
  rw [← hf, Set.exists_range_iff]
  eff_apply Logic.sd_exists_tuple
  all_goals acf_eff

@[effect 100] lemma sd_exists : Can (ALL (w : World) (Γ : Scene w)
    (X : Type) [SRep w X] (p : X → Prop), present w X ⟶ₑ
    arity Γ ⟶ₑ sym Γ p ⟶ₑ sd Γ (∃ x, p x)) := by
  eff_intro w Γ X _ p h hΓ hp
  acf_via ∃ x ∈ Set.univ, p x
  · eff_apply sd_exists_mem
    · eff_apply h
    · eff_apply hΓ
    · eff_apply hp
  · simp

lemma sd_forall_mem : Can (ALL (w : World) (Γ : Scene w)
    (X : Type) [SRep w X] (s : Set X) (p : X → Prop), presentSub (w := w) s ⟶ₑ
    arity Γ ⟶ₑ sym Γ p ⟶ₑ sd Γ (∀ x ∈ s, p x)) := by
  eff_intro w Γ X _ s p _ _ _
  acf_via ¬(∃ x ∈ s, ¬p x)
  · eff_apply Logic.sd_not
    eff_apply sd_exists_mem
    all_goals acf_eff
  · simp

@[effect 100] lemma sd_forall : Can (ALL (w : World) (Γ : Scene w)
    (X : Type) [SRep w X] (p : X → Prop), present w X ⟶ₑ
    arity Γ ⟶ₑ sym Γ p ⟶ₑ sd Γ (∀ x, p x)) := by
  eff_intro w Γ X _ p _ _ _
  acf_via ¬(∃ x, ¬p x)
  · acf_eff
  · simp

section
omit [Logic]

/-- Effective symbolic map across all scenes. -/
def mapper (w : World) {X Y : Type} [SRep w X] [SRep w Y] (f : X → Y) :=
  ALL (Γ : Scene w) (x : X), arity Γ ⟶ₑ sd Γ x ⟶ₑ sd Γ (f x)

lemma present_params : Can (ALL (w : World) (X : Type) [SRep w X] (s : Set X)
    (α : Type) [ERep α] (f : (α → w.K) → X) (_ : Set.range f = s),
    finData α ⟶ₑ mapper w f ⟶ₑ presentSub (w := w) s) := by
  eff_intro w X _ s α _ f hs _ _
  eff_obtain n e := can_equiv_fin α
  · eff
  eff_use n
  eff_split
  · eff
  eff_use fun x => f (fun i => x (e.symm i))
  eff_split
  · acf_eff
  · rw [← hs]
    ext
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨fun i => x (e i), by simp⟩

lemma present_image : Can (ALL (w : World) (X Y : Type) [SRep w X] [SRep w Y]
    (s : Set X) (f : X → Y),
    presentSub (w := w) s ⟶ₑ mapper w f ⟶ₑ presentSub (w := w) (f '' s)) := by
  eff_intro w X Y _ _ s f h _
  eff_obtain n (hn) := h
  eff_obtain g hg := hn eff_snd
  rw [← hg]
  eff_use n
  eff_split
  · eff
  eff_use fun x => f (g x)
  eff_split
  · acf_eff
  · exact Set.range_comp ..

lemma present_surj : Can (ALL (w : World) (X Y : Type) [SRep w X] [SRep w Y]
    (f : X → Y) (_ : Function.Surjective f),
    present w X ⟶ₑ mapper w f ⟶ₑ present w Y) := by
  eff_intro w X Y _ _ f hf _ _
  unfold present
  rw [← Set.image_univ_of_surjective hf]
  eff_apply present_image
  all_goals acf_eff

@[effect 0] lemma sd_nat : Can (ALL (w : World) (Γ : Scene w), INPUT n : ℕ, sd Γ n) := by
  eff_intro w Γ n
  acf_rep
  eff

@[effect 0] lemma sd_int : Can (ALL (w : World) (Γ : Scene w), INPUT n : ℤ, sd Γ n) := by
  eff_intro w Γ n
  acf_rep
  eff

@[effect] lemma sd_unit : Can (ALL (w : World) (Γ : Scene w) (x : Unit), sd Γ x) := by
  eff_intro w Γ x
  acf_rep
  eff

@[effect] lemma sd_sub_mk : Can (ALL (w : World) (Γ : Scene w)
    (X : Type) [SRep w X] (p : X → Prop) (x : X) (h : p x),
    sd Γ x ⟶ₑ sd Γ (⟨x,h⟩ : Subtype p)) := by
  eff_intro w Γ X _ p x h _
  eff_change sd Γ x
  acf_eff

@[effect] lemma sd_sub_val : Can (ALL (w : World) (Γ : Scene w)
    (X : Type) [SRep w X] (p : X → Prop) (x : Subtype p),
    sd Γ x ⟶ₑ sd Γ x.val) := by
  eff_intro w Γ X _ p x _
  eff_change sd Γ x
  acf_eff

@[effect] lemma sd_pair : Can (ALL (w : World) (Γ : Scene w)
    (X Y : Type) [SRep w X] [SRep w Y] (x : X) (y : Y),
    sd Γ x ⟶ₑ sd Γ y ⟶ₑ sd Γ (x,y)) := by
  eff_intro w Γ X Y _ _ x y _ _
  acf_rep
  acf_eff

@[effect] lemma sd_fst : Can (ALL (w : World) (Γ : Scene w)
    (X Y : Type) [SRep w X] [SRep w Y] (x : X × Y), sd Γ x ⟶ₑ sd Γ x.1) := by
  eff_intro w Γ X Y _ _ x h
  acf_rep at h
  acf_eff

@[effect] lemma sd_snd : Can (ALL (w : World) (Γ : Scene w)
    (X Y : Type) [SRep w X] [SRep w Y] (x : X × Y), sd Γ x ⟶ₑ sd Γ x.2) := by
  eff_intro w Γ X Y _ _ x h
  acf_rep at h
  acf_eff

@[effect] lemma present_elem : Can (ALL w : World, present w w.K) := by
  eff_intro w
  eff_apply present_params w _ _ Unit (fun x => x ())
    (by rw [Set.range_eq_univ]; exact fun x => ⟨fun _ => x, rfl⟩)
  all_goals acf_eff

@[effect] lemma present_unit : Can (ALL w : World, present w Unit) := by
  eff_intro w
  eff_apply present_surj w w.K Unit (fun _ => ()) (fun _ => ⟨0, rfl⟩)
  all_goals acf_eff

@[effect] lemma presentSub_prod : Can (ALL (w : World) (X Y : Type)
    [SRep w X] [SRep w Y] (s : Set X) (t : Set Y),
    presentSub (w := w) s ⟶ₑ presentSub (w := w) t ⟶ₑ presentSub (w := w) (s ×ˢ t)) := by
  eff_intro w X Y _ _ s t h k
  eff_obtain n (hn) := h
  eff_obtain f hf := hn eff_snd
  eff_obtain m (hm) := k
  eff_obtain g hg := hm eff_snd
  eff_apply present_params w (X × Y) _ (Fin n ⊕ Fin m)
    (fun x => (f (fun i => x (.inl i)), g (fun j => x (.inr j))))
  · rw [← hf, ← hg]
    exact Set.ext fun _ => ⟨by rintro ⟨x, rfl⟩; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, by
      rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      exact ⟨Sum.elim x y, Prod.ext hx hy⟩⟩
  all_goals acf_eff

@[effect] lemma present_prod : Can (ALL (w : World) (X Y : Type)
    [SRep w X] [SRep w Y], present w X ⟶ₑ present w Y ⟶ₑ present w (X × Y)) := by
  eff_intro w X Y _ _ _ _
  unfold present
  rw [← Set.univ_prod_univ]
  acf_eff

@[effect] lemma presentSub_pi : Can (ALL (w : World) (I X : Type)
    [ERep I] [SRep w X] (s : Set X),
    finData I ⟶ₑ presentSub (w := w) s ⟶ₑ
    presentSub (w := w) {x : I → X | ∀ i, x i ∈ s}) := by
  eff_intro w I X _ _ s _ h
  eff_obtain n (hn) := h
  eff_obtain f hf := hn eff_snd
  eff_apply present_params w _ _ (I × Fin n) (fun x i => f (fun j => x (i, j)))
  · rw [← hf]; ext y
    constructor
    · rintro ⟨x, rfl⟩ i
      exact ⟨_, rfl⟩
    · intro hy
      choose x hx using hy
      exact ⟨Function.uncurry x, funext hx⟩
  all_goals acf_eff

@[effect] lemma present_pi : Can (ALL (w : World) (I X : Type)
    [ERep I] [SRep w X], finData I ⟶ₑ present w X ⟶ₑ present w (I → X)) := by
  eff_intro w I X _ _ _ _
  unfold present
  rw [show (Set.univ : Set (I → X)) = {x | ∀ i, x i ∈ Set.univ} by simp]
  acf_eff

end

@[effect] lemma equality_prop : Can (ALL w : World, equality w Prop) := by
  eff_intro w Γ p q _ _ _
  rw [eq_iff_iff]
  acf_eff

@[effect] lemma equality_unit : Can (ALL w : World, equality w Unit) := by
  eff_intro w Γ x y _ _ _
  acf_via True
  · acf_eff
  · simp

@[effect] lemma equality_nat : Can (ALL w : World, equality w ℕ) := by
  eff_intro w Γ x y _ h k
  acf_rep at h
  acf_rep at k
  acf_eff

@[effect] lemma equality_prod : Can (ALL (w : World) (X Y : Type)
    [SRep w X] [SRep w Y], equality w X ⟶ₑ equality w Y ⟶ₑ equality w (X × Y)) := by
  eff_intro w X Y _ _ _ _ Γ x y _ _ _
  rw [Prod.ext_iff]
  acf_eff

@[effect] lemma equality_pi : Can (ALL (w : World) (I X : Type)
    [ERep I] [SRep w X], listAll I ⟶ₑ equality w X ⟶ₑ equality w (I → X)) := by
  eff_intro w I X _ _ _ _ Γ x y _ _ _
  rw [funext_iff]
  acf_eff

omit [Logic] in
@[effect 200] lemma sd_ite_static : Can (ALL (w : World) (Γ : Scene w)
    (X : Type) [SRep w X], INPUT p : Prop, ALL [Decidable p] (x y : X),
    sd Γ x ⟶ₑ sd Γ y ⟶ₑ sd Γ (if p then x else y)) := by
  eff_intro w Γ X _ p _ x y _ _
  eff_cases h : p
  · eff
  · rw [ite_eq_left h]
    eff
  · rw [ite_eq_right h]
    eff

@[effect] lemma branch_prop : Can (ALL w : World, branch w Prop) := by
  eff_intro w Γ p _ x y _ _ _ _
  acf_via (p ∧ x) ∨ (¬p ∧ y)
  · acf_eff
  · by_cases h : p <;> simp [h]

@[effect] lemma branch_elem : Can (ALL w : World, branch w w.K) := by
  eff_intro w Γ p _ x y _ _ _ _
  eff_apply Logic.identify
  · eff
  eff_intro δ z _ _
  acf_via (p ∧ x = z) ∨ (¬p ∧ y = z)
  · acf_eff
  · by_cases h : p <;> simp [h]

omit [Logic] in
@[effect] lemma branch_unit : Can (ALL w : World, branch w Unit) := by
  eff_intro w Γ p _ x y _ _ _ _
  acf_eff

omit [Logic] in
@[effect] lemma branch_prod : Can (ALL (w : World) (X Y : Type)
    [SRep w X] [SRep w Y], branch w X ⟶ₑ branch w Y ⟶ₑ branch w (X × Y)) := by
  eff_intro w X Y _ _ _ _ Γ p _ x y _ _ _ _
  acf_via ((if p then x.1 else y.1), (if p then x.2 else y.2))
  · acf_eff
  · split <;> rfl

omit [Logic] in
@[effect] lemma branch_pi : Can (ALL (w : World) (I X : Type)
    [ERep I] [SRep w X], branch w X ⟶ₑ branch w (I → X)) := by
  eff_intro w I X _ _ _ Γ p _ x y _ _ _ _
  acf_via fun i => if p then x i else y i
  · acf_eff
  · funext i; split <;> rfl

@[effect] lemma branch_set : Can (ALL (w : World) (X : Type)
    [SRep w X], branch w (Set X)) := by
  eff_intro w X _ Γ p _ s t _ _ _ _
  acf_via {x | if p then x ∈ s else x ∈ t}
  · acf_eff
  · ext; by_cases h : p <;> simp [h]

@[effect 1200] lemma sd_exists_lt : Can (ALL (w : World) (Γ : Scene w)
    (p : ℕ → Prop), (INPUT i, sd Γ (p i)) ⟶ₑ
    INPUT n, sd Γ (∃ i, i < n ∧ p i)) := by
  eff_intro w Γ p _ n
  acf_via ∃ i ∈ List.range n, p i
  · acf_eff
  · simp

@[effect 1200] lemma sd_exists_le : Can (ALL (w : World) (Γ : Scene w)
    (p : ℕ → Prop), (INPUT i, sd Γ (p i)) ⟶ₑ
    INPUT n, sd Γ (∃ i, i ≤ n ∧ p i)) := by
  eff_intro w Γ p _ n
  acf_via ∃ i ∈ List.range (n+1), p i
  · acf_eff
  · simp

@[effect 1200] lemma sd_forall_lt : Can (ALL (w : World) (Γ : Scene w)
    (p : ℕ → Prop), (INPUT i, sd Γ (p i)) ⟶ₑ
    INPUT n, sd Γ (∀ i, i < n → p i)) := by
  eff_intro w Γ p _ n
  acf_via ∀ i ∈ List.range n, p i
  · acf_eff
  · simp

@[effect 1200] lemma sd_forall_le : Can (ALL (w : World) (Γ : Scene w)
    (p : ℕ → Prop), (INPUT i, sd Γ (p i)) ⟶ₑ
    INPUT n, sd Γ (∀ i, i ≤ n → p i)) := by
  eff_intro w Γ p _ n
  acf_via ∀ i ∈ List.range (n+1), p i
  · acf_eff
  · simp

/-!
## Usage notes

* Most users need a `[ACF.Logic]` parameter to the whole lemma.
* Use `acf_eff` to automate. This extends `eff`; same caveats as in
  Eff.Tactic (closed terms, outer vs inner scope, etc.).
* Add `@[effect]` rules (not acf-specific attribute).
  For operations on represented objects, a rule concludes `sd Γ ...`,
  with static inputs as `INPUT` and symbolic ones as `ALL` plus
  arrows from `sd Γ ...`. Usually assume arity (`arity Γ`),
  and `finData` for finite index sets. Lean's `ℕ`, `ℤ` have static
  representations but automation distinguishes `sd` and `getE`:
  it knows `getE` suffices for `sd` but won't automatically go back.
* Don't give a rule stripping arity: arity is needed for quantifier
  steps, for example. Conversely, use `desc` or `describe` in top-level
  goals; those have no scene parameter.
* Tactics:
  * `acf_rep` or `acf_rep at h` unfolds symbolic representation.
    Necessary e.g. to construct a description of a new type.
  * `acf_via y` like `eff_via`: for `sd Γ x`, via producing y then
    proving y = x.
* `sym Γ f`: ask that the function operate symbolically in this
  scene and all larger ones. The task unfolds with a binder for a
  scene extension δ. E.g., this can be used for quantification,
  where one works in a bigger context under a binder. To use a
  hypothesis of this form in the *same* scene or after multiple
  push steps, see `sym_prefix`. For predicates it's typically
  easiest to offer hypotheses as `sd Γ` on a Set.
* `mapper w f`: similar, everywhere. There is no weakening
  bookkeeping.
* Search at `sd` tasks:
  * locals (direct)
  * weakening local rule conclusions along pushes
  * effect rules positive priority
  * lambda intro (syntactic lambda with representation `SRep.pi`)
  * application (if representation permits, e.g. functions, matrices)
  * unfold abbreviation / reduce / user-specified `unfoldVal`
  * effect rules priority 0 (e.g., `getE` of a proposition
    implies `sd`)
  * generic eff fallbacks
* Weakening: local rules whose *conclusion* can prove a description
  at a prefix of the current scene (syntactic pushes) may still be
  used. Assumptions of such rules also need to be established as is,
  e.g. if the rule needs arity in the smaller scene, make sure it's
  available. Prefer systematic rules that work at any scene.
* To compute symbolic equality, make a lemma for `equality`.
  To quantify a type, give a `present` lemma (e.g. using
  `present_surj`). To use if-then-else with symbolic condition, give
  a `branch` lemma. For each kind, examples in this file.
* `Logic.identify`: if a field element x has the graph of its equality
  with a fresh variable definable, it's itself symbolically given.
-/

end
end OAI.NumberTheory.Transcendence.ACF
