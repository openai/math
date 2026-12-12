module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Finset
public import Mathlib.Data.Fintype.Pi

/-!
# Static finite types

`StaticFin α` is a convenient package for index sets whose elements can
be treated as fully static. In a fixed-format proof, this could be used for
an index set of fixed format. Its fields:
* `StaticHigh α`
* `EnumP α`
* `EqP α`
* codec: `Get x` ↔ `Static x`

Often to establish the codec it's enough to show just one of the directions.
Cf. `staticFinIntro`, `staticFinIntro'`.

`pt` does not automatically unbundle a StaticFin instance unless present
as a hypothesis (`pt_have`). It does bundle componentwise if no other rule
worked; this usually fails if you didn't explicitly provide codec hints.

Also: `StaticFin α` does **not** imply `CompactP α`. That's orthogonal
(extra size condition on the representation).
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Polytime

/-- Build package for a finite type. -/
theorem staticFinIntro :
    CanPT (ALLP (α : Type) [PRep α] [Finite α],
      StaticHigh α ⟶ₚ EqP α ⟶ₚ
      (ALLP x : α, Static x ⟶ₚ Get x) ⟶ₚ StaticFin α) := by
  pt_intro α _ fin _ _ encode
  pt_freeze α fin =>
    -- frozen enumeration, via finite equivalence

    pt_have list : ApplyP (Finite.equivFin α).symm
    · pt_intro i
      pt_have : Static i
      · pt_apply fin_static _ pt_arrow i <;> pt
      pt_apply encode
      pt!
    pt_split
    · pt
    pt_split
    · pt_apply enum_transfer _ α (Finite.equivFin α).symm (Finite.equivFin α).symm.bijective
      · pt
      · pt
    pt_split
    · pt
    pt_split
    · pt_intro x
      pt_obtain i hi := enumSearch _ (fun i => (Finite.equivFin α).symm i = x)
        ((Finite.equivFin α).symm.surjective x)
      · pt
      · pt
      pt_have : Static i
      · pt_apply fin_static _ pt_arrow i <;> pt
      rw [← hi]
      pt!
    · pt_apply encode pt_stop

theorem staticFinIntro' :
    CanPT (ALLP (α : Type) [PRep α],
      StaticHigh α ⟶ₚ EnumP α ⟶ₚ
      (INPUTP x : α, Static x) ⟶ₚ StaticFin α) := by
  pt_intro α _ _ _ _
  pt_split
  · pt
  pt_split
  · pt
  pt_split
  · pt_intro x y
    pt_apply static_get
    pt!
  pt_split
  · pt
  · pt_intro x _
    pt_obtain y hy := enumSearch α (fun y => y = x) ⟨x,rfl⟩
    · pt
    · pt_intro y
      pt_apply static_get
      pt!
    rw [← hy]; pt

/-! ### Static function accumulation -/

private theorem gatherPlots {ι : Type} [Finite ι] {k : ι → PWord → Key}
    (hk : ∀ i, Plot sₚ (k i)) (g : (ι → Key) → Key) :
    Plot sₚ (fun w => g (fun i => k i w)) := by
  classical
  suffices ∀ t : Set ι, t.Finite → ∀ d : ι → Key,
      Plot sₚ (fun w => g (fun i => if i ∈ t then k i w else d i)) by
    simpa using this Set.univ Set.finite_univ (fun _ => (Freeze.low Unit).key ())
  intro t ht
  induction t,ht using Set.Finite.induction_on with
  | empty => intro d; simp; exact Plot.fixed_key _
  | @insert i t hi _ ih =>
    intro d
    have p := Plot.freeze (s := sₚ) (hk i)
      (fun v w => g (fun j => if j ∈ t then k j w else Function.update d i v j))
      (fun v => ih (Function.update d i v))
    convert! p using 1
    apply iff_of_eq
    apply congrArg (Plot sₚ)
    funext w
    apply congrArg g
    funext j
    by_cases e : j = i <;> simp [e,hi]

private theorem staticFunctionCore (α : Type) [Finite α] {β : α → Type 1} :
    CanPT (ALLP f : ∀ x, β x,
      (ALLP x, Static x ⟶ₚ StaticHigh (f x)) ⟶ₚ StaticHigh f) := by
  classical
  let enc (f : ∀ x, β x) (x : α) := (Freeze.high _).key (f x)

  have inj : Function.Injective enc := by
    intro f g h
    funext x
    exact (Freeze.high _).inj (congrFun h x)
  let read : (α → Key) → Key := Function.extend enc (Freeze.high _).key
    (fun _ => (Freeze.low Unit).key ())
  let input := (Freeze.low α).key
  refine ⟨fun a => read (fun x => (show Key → Key from a) (input x)), ?_, ?_⟩
  · intro _ _ a ha
    exact gatherPlots (fun x => ha _ Quick.identity _ (Plot.fixed_key (input x))) read
  · intro f a h
    have e : (fun x => (show Key → Key from a) (input x)) = enc f :=
      funext fun x => h x _ rfl
    change read _ = (Freeze.high _).key f
    rw [e]
    exact inj.extend_apply ..

theorem staticTypeFamily :
    CanPT (ALLP (α : Type) [Finite α] (β : α → Type),
      StaticHigh α ⟶ₚ
      (ALLP x, Static x ⟶ₚ StaticHigh (β x)) ⟶ₚ StaticHigh β) := by
  pt_intro α fin β _
  pt_freeze α fin =>
    pt_apply (staticFunctionCore α (β := fun _ => Type)) β pt_stop

private theorem staticFunctionLow (α : Type) [Finite α] {β : α → Type} :
    CanPT (ALLP f : ∀ x, β x,
      (ALLP x, Static x ⟶ₚ Static (f x)) ⟶ₚ Static f) := by
  pt_intro f h
  pt_obtain g hg : SOMEP g : ∀ x, ULift.{1} (β x),
      Ensure ((fun x => (g x).down) = f) (StaticHigh g)
  · pt_use fun x => ULift.up (f x)
    pt_split
    · pt_apply (staticFunctionCore α)
      pt_apply h pt_stop
    · rfl
  rw [← hg]
  pt!

theorem staticFunction :
    CanPT (ALLP (α : Type) [Finite α] (β : α → Type) (f : ∀ x, β x),
      StaticHigh α ⟶ₚ StaticHigh β ⟶ₚ
      (ALLP x, Static x ⟶ₚ Static (f x)) ⟶ₚ Static f) := by
  pt_intro α fin β f _ _
  pt_freeze α fin β =>
    pt_apply (staticFunctionLow α (β := β)) f pt_stop

/-! ### Closure rules -/

@[pt_rule] theorem staticFin_bool : CanPT (StaticFin Bool) := by
  pt_apply staticFinIntro'
  · pt
  · pt
  · pt_intro b
    pt_destruct! b with [] [] <;> pt

@[pt_rule] theorem staticFin_prop : CanPT (StaticFin Prop) := by
  pt_apply staticFinIntro' <;> pt

@[pt_rule] theorem staticFin_unit : CanPT (StaticFin Unit) := by
  pt_apply staticFinIntro' Unit
  · pt
  · pt
  · pt_intro x; rw [show x = () from rfl]; pt

@[pt_rule] theorem staticFin_empty : CanPT (StaticFin Empty) := by
  pt_apply staticFinIntro'
  · pt
  · pt
  · pt_intro x; pt_abort; exact x.elim

@[pt_rule] theorem staticFin_fin :
    CanPT (ALLP n : ℕ, Static n ⟶ₚ StaticFin (Fin n)) := by
  pt_intro n _
  pt_apply staticFinIntro'
  · pt
  · pt [thawN]
  · pt_apply fin_static; pt

@[pt_rule] theorem staticFin_prod :
    CanPT (ALLP (α β : Type) [PRep α] [PRep β],
      StaticFin α ⟶ₚ StaticFin β ⟶ₚ StaticFin (α × β)) := by
  pt_intro α β _ _ _ _
  pt_apply staticFinIntro'
  · pt!
  · pt
  · pt_intro x
    pt_destruct! x with [a b]
    pt!

@[pt_rule] theorem staticFin_sum :
    CanPT (ALLP (α β : Type) [PRep α] [PRep β],
      StaticFin α ⟶ₚ StaticFin β ⟶ₚ StaticFin (α ⊕ β)) := by
  pt_intro α β _ _ _ _
  pt_apply staticFinIntro'
  · pt!
  · pt
  · pt_intro x
    pt_destruct! x with [a] [b] <;> pt!

@[pt_rule] theorem staticFin_option :
    CanPT (ALLP (α : Type) [PRep α],
      StaticFin α ⟶ₚ StaticFin (Option α)) := by
  pt_intro α _ _
  pt_apply staticFinIntro'
  · pt!
  · pt
  · pt_intro x
    pt_destruct! x with [] [a] <;> pt!

@[pt_rule] theorem staticFin_subtype :
    CanPT (ALLP (α : Type) [PRep α] (p : α → Prop),
      StaticFin α ⟶ₚ ApplyP p ⟶ₚ StaticFin (Subtype p)) := by
  pt_intro α _ p _ _
  pt_obtain _ := enumFinite α
  · pt
  pt_have : Static p
  · pt_apply staticFunction α (fun _ => Prop) p
    · pt!
    · pt!
    · pt
  pt_apply staticFinIntro'
  · pt!
  · pt
  · pt_intro x
    pt_destruct! x with [a h]
    pt!

theorem staticFamPT :
    CanPT (ALLP (α : Type) (β : α → Type) [PRep α],
      StaticFin α ⟶ₚ (INPUTP x : α, StaticHigh (β x)) ⟶ₚ StaticHigh β) := by
  pt_intro α β _ _ _
  pt_obtain _ := enumFinite α
  · pt
  pt_apply staticTypeFamily α β <;> pt

@[pt_rule] theorem staticFin_sigma :
    CanPT (ALLP (α : Type) (β : α → Type) [PRep α] [∀ x, PRep (β x)],
      StaticFin α ⟶ₚ (INPUTP x : α, StaticFin (β x)) ⟶ₚ StaticFin (Sigma β)) := by
  pt_intro α β _ _ _ _
  pt_have := staticFamPT α β
  · pt
  · pt
  pt_apply staticFinIntro'
  · pt!
  · pt
  · pt_intro x
    pt_destruct! x with [a b]
    pt!

@[pt_rule] theorem staticFin_pi :
    CanPT (ALLP (α : Type) (β : α → Type) [PRep α] [∀ x, PRep (β x)],
      StaticFin α ⟶ₚ (INPUTP x : α, StaticFin (β x)) ⟶ₚ StaticFin (∀ x, β x)) := by
  pt_intro α β _ _ _ _
  pt_have := staticFamPT α β
  · pt
  · pt
  pt_obtain _ := enumFinite α
  · pt
  pt_obtain _ := enumFinite (Sigma β)
  · pt
  have : ∀ x, Finite (β x) := fun x =>
    Finite.of_injective (Sigma.mk (β := β) x) (by intro; simp)
  pt_apply staticFinIntro
  · pt!
  · pt
  · pt_intro f _
    pt_apply tabulatePT
    · pt
    · pt!

@[pt_rule] theorem staticFin_matrix :
    CanPT (ALLP (m n α : Type) [PRep m] [PRep n] [PRep α],
      StaticFin m ⟶ₚ StaticFin n ⟶ₚ StaticFin α ⟶ₚ StaticFin (Matrix m n α)) := by
  pt_intro m n α _ _ _ _ _ _
  pt_change StaticFin (m → n → α)
  pt

@[pt_rule] theorem staticFin_finset :
    CanPT (ALLP (α : Type) [PRep α],
      StaticFin α ⟶ₚ StaticFin (Finset α)) := by
  classical
  pt_intro α _ _
  pt_obtain _ := enumFinite α
  · pt
  let := Fintype.ofFinite α
  pt_apply staticFinIntro
  · pt!
  · pt
  · pt_intro s _
    pt_via Finset.univ.filter (fun x => x ∈ s)
    · pt_apply finset_filter
      · pt
      · pt_intro x _
        pt_apply static_get
        pt!
    · ext; simp

/-- Static equivalence as relabeling (the equivalence needn't itself be
represented by a table). -/
theorem staticFin_transfer :
    CanPT (ALLP (α β : Type) [PRep α] [PRep β] (e : α ≃ β),
      StaticFin α ⟶ₚ StaticHigh β ⟶ₚ Static e ⟶ₚ
      ApplyP e ⟶ₚ EqP β ⟶ₚ StaticFin β) := by
  pt_intro α β _ _ e _ _ _ _ _
  pt_obtain _ := enumFinite α
  · pt
  have : Finite β := Finite.of_equiv α e
  pt_apply staticFinIntro
  · pt
  · pt
  · pt_intro y _
    pt_via e (e.symm y)
    · pt!
    · simp

/-! ### Static union bounds -/

universe u v

theorem fixedGatherEnum :
    CanPT (ALLP (α : Type u) [PRep α] (β : α → Sort v) (f : ∀ x, β x → ℕ),
      EnumP α ⟶ₚ (INPUTP x, ALLP y, Fixed (f x y)) ⟶ₚ
      SOMEP n : ℕ, Ensure (∀ x y, f x y ≤ n) (Static n)) := by
  pt_intro α _ β f enum alg
  pt_obtain l hl := enum
  pt_obtain g hg := can_choose_spec (Fin l.length) (fun _ => ℕ)
    (fun i n => ∀ y, f (l.get i) y ≤ n) (fun _ n => Static n)
  · pt
  · pt_intro i
    pt_apply fixedBoundPT
    pt_apply alg (l.get i)
    pt
  pt_cases h : l = []
  · pt
  · subst l
    pt_use 0
    pt_split
    · pt
    · intro x; have := hl.2 x; simp at this
  · have : Nonempty (Fin l.length) := ⟨⟨0,List.length_pos_iff.mpr h⟩⟩
    pt_obtain i hi := enumSearch (Fin l.length) (fun i => ∀ j, g j ≤ g i)
      (by
        obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
        exact ⟨i,fun j => hi j (Finset.mem_univ _)⟩)
    · pt
    · pt [thawN]
    pt_use g i
    pt_split
    · pt
    · intro x y
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (hl.2 x)
      exact (hg j y).trans (hi j)

@[pt_rule] theorem fixed_sup :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP s : Finset α, ALLP f : α → ℕ,
      (INPUTP x, ALLP _ : x ∈ s, Fixed (f x)) ⟶ₚ Fixed (s.sup f)) := by
  pt_intro α _ s f alg
  pt_obtain n hn := fixedGatherEnum ↥s (fun _ => Unit) (fun x _ => f x)
  · pt
  · pt_intro x _
    pt_apply alg x.val x.property
    pt
  pt_use n
  pt_split
  · pt
  · exact Finset.sup_le fun x hx => hn ⟨x,hx⟩ ()

end OAI.NumberTheory.Transcendence.PeriodRelations.Polytime
