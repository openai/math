module

public import Mathlib.Order.WithBotTop
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite

/-! # Indexing for spreading out

A directed preorder `I` describes finite stages; `WithTop I` adds a generic stage.
For a cutoff `c`, `Scope c` is its tail including the generic stage.
`Lift α a` is a sequence over a tail with prescribed generic datum `a`. Its
`.val` clamps at ⊤, so `.val ⊤` is definally `a`, useful for chaining
dependent lifting problems.

For there to be a lift after some cutoff, the typical idiom is
`∀ᶠ d in atTop, ∀ h : c ≤ d, ∃ x : Lift ... a, Good h x.val`, where
`Good` and the types of values depend on previously lifted data on
`Scope c`. Use `Lifts` and `Lifts.intro` to produce this conclusion without the clamp
getting in your way (`Good` an arbitrary predicate on whole sequences).
Use `From c` to abbreviate the eventually-after-c quantifier, convenient
for picking the new cutoff and imposing finitely many constraints.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Spread

open Filter

universe u v
variable {I : Type*} [Preorder I] {a b c : I}

@[ext]
structure Scope (c : I) where
  idx : WithTop I
  le : ↑c ≤ idx

namespace Scope

instance : Preorder (Scope c) := .lift idx

theorem le_iff {i j : Scope c} : i ≤ j ↔ i.idx ≤ j.idx := Iff.rfl

theorem mono_idx : Monotone (idx (c := c)) := fun _ _ h ↦ h

instance : OrderTop (Scope c) where
  top := ⟨⊤, le_top⟩
  le_top _ := le_iff.mpr le_top

@[simp] theorem idx_top : (⊤ : Scope c).idx = ⊤ := rfl


@[simp] theorem idx_eq_top {i : Scope c} : i.idx = ⊤ ↔ i = ⊤ :=
  ⟨fun h => Scope.ext h, by rintro rfl; rfl⟩

/-- Finite stage in scope. -/
def of (d : I) (h : c ≤ d) : Scope c :=
  ⟨↑d, WithTop.coe_le_coe.mpr h⟩

@[simp] theorem idx_of (d : I) (h : c ≤ d) : (of d h).idx = ↑d := rfl

@[simp] theorem of_ne_top (d : I) (h : c ≤ d) : of d h ≠ ⊤ := by simp [← idx_eq_top]

@[simp] theorem of_le_of {d e : I} {hd : c ≤ d} {he : c ≤ e} : of d hd ≤ of e he ↔ d ≤ e :=
  WithTop.coe_le_coe

instance : OrderBot (Scope c) where
  bot := of c le_rfl
  bot_le i := i.le

@[simp] theorem idx_bot : (⊥ : Scope c).idx = ↑c := rfl

/-- Regard an index in an earlier scope. Composition and preservation of ⊤ definitional. -/
def up (h : b ≤ c) (i : Scope c) : Scope b :=
  ⟨i.idx, le_trans (WithTop.coe_le_coe.mpr h) i.le⟩

@[simp] theorem idx_up (i : Scope c) (h : b ≤ c) : (i.up h).idx = i.idx := rfl

@[simp] theorem up_top (h : b ≤ c) : (⊤ : Scope c).up h = ⊤ := rfl

@[simp] theorem up_bot (h : b ≤ c) : (⊥ : Scope c).up h = of c h := rfl

theorem mono_up (h : b ≤ c) : Monotone (up h) :=
  fun _ _ hij => hij


@[simp] theorem up_up (i : Scope c) (h : b ≤ c) (g : a ≤ b) :
    (i.up h).up g = i.up (g.trans h) := rfl

@[simp] theorem up_refl (i : Scope c) : i.up le_rfl = i := rfl

@[elab_as_elim] def cases {motive : Scope c → Sort u} (top : motive ⊤)
    (stage : (d : I) → (h : c ≤ d) → motive (of d h)) (i : Scope c) : motive i :=
  WithTop.recTopCoe (C := fun j => (hj : ↑c ≤ j) → motive ⟨j, hj⟩)
    (fun _ => top) (fun d hd => stage d (WithTop.coe_le_coe.mp hd)) i.idx i.le

theorem exists_of {i : Scope c} (h : i ≠ ⊤) :
    ∃ (d : I) (hd : c ≤ d), i = of d hd := by
  cases i using Scope.cases with
  | top => contradiction
  | stage d hd => exact ⟨d, hd, rfl⟩

end Scope

/-- Bundled tail sequence with prescribed generic value. -/
structure Lift (α : Scope c → Sort u) (x : α ⊤) where
  seq : ∀ i, α i
  eq_top : seq ⊤ = x

namespace Lift

variable {α : Scope c → Sort u} {x : α ⊤}

/-- Clamped sequence. -/
def val (l : Lift α x) : (i : Scope c) → α i :=
  fun i => Scope.cases x (fun d hd => l.seq (.of d hd)) i


theorem val_top (l : Lift α x) : l.val ⊤ = x := rfl

theorem val_eq (l : Lift α x) : l.val = l.seq := by
  funext i
  cases i using Scope.cases with
  | top => exact l.eq_top.symm
  | stage => rfl

end Lift

/-- Lifting with a specified generic value under a sequence constraint.
Destruct gives a `Lift`, whose `.val` has the correct generic value definitionally.
To introduce supply an ordinary function and an equality. -/
def Lifts (α : Scope c → Sort u) (x : α ⊤) (Good : ((i : Scope c) → α i) → Prop) : Prop :=
  ∃ l : Lift α x, Good l.val

theorem Lifts.intro {α : Scope c → Sort u} {x : α ⊤}
    {Good : ((i : Scope c) → α i) → Prop}
    (v : (i : Scope c) → α i) (hx : v ⊤ = x) (hv : Good v) :
    Lifts α x Good :=
  ⟨⟨v, hx⟩, by rw [Lift.val_eq]; exact hv⟩


/-- For sufficiently late cutoffs, relative to previous cutoff c. -/
def From (c : I) (P : (d : I) → c ≤ d → Prop) : Prop :=
  ∀ᶠ d in atTop, ∀ h, P d h

namespace From

variable {P Q : (d : I) → c ≤ d → Prop}

theorem eventually (h : From c P) : ∀ᶠ d in atTop, ∀ hcd, P d hcd := h

theorem of_eventually (h : ∀ᶠ d in atTop, ∀ hcd, P d hcd) : From c P := h

theorem of_forall (h : ∀ d hcd, P d hcd) : From c P :=
  Eventually.of_forall h

theorem «exists» [IsDirectedOrder I] (h : From c P) : ∃ d, ∃ hcd : c ≤ d, P d hcd := by
  let : Nonempty I := ⟨c⟩
  obtain ⟨d, hd, hp⟩ := ((eventually_ge_atTop c).and h.eventually).exists
  exact ⟨d, hd, hp hd⟩

theorem mono (hp : From c P) (h : ∀ d hcd, P d hcd → Q d hcd) : From c Q :=
  hp.eventually.mono fun d hd hcd => h d hcd (hd hcd)

theorem and (hp : From c P) (hq : From c Q) : From c (fun d h => P d h ∧ Q d h) :=
  (hp.eventually.and hq.eventually).mono fun _ hd h => ⟨hd.1 h, hd.2 h⟩

theorem all {J : Sort*} [Finite J] {p : J → (d : I) → c ≤ d → Prop}
    (hp : ∀ j, From c (p j)) : From c (fun d h => ∀ j, p j d h) :=
  (eventually_all.mpr hp).mono fun _ hd h j => hd j h


theorem shift {b : I} (hcb : c ≤ b)
    (h : From b (fun d hbd => P d (hcb.trans hbd))) : From c P :=
  ((eventually_ge_atTop b).and h.eventually).mono fun _ hd _ => hd.2 hd.1

/-- Sequence two spreads; the second can depend on data from the first. -/
theorem bind [IsDirectedOrder I] (hp : From c P)
    (hq : ∀ b hcb, P b hcb → From b (fun d hbd => Q d (hcb.trans hbd))) :
    From c Q := by
  obtain ⟨b, hcb, hb⟩ := hp.exists
  exact shift hcb (hq b hcb hb)

theorem after [IsDirectedOrder I] (h : From c P) :
    ∃ b, ∃ hcb : c ≤ b, ∀ d (hbd : b ≤ d), P d (hcb.trans hbd) := by
  let : Nonempty I := ⟨c⟩
  obtain ⟨b, hb⟩ := eventually_atTop.mp ((eventually_ge_atTop c).and h.eventually)
  exact ⟨b, (hb b le_rfl).1, fun d hbd => (hb d hbd).2 _⟩

/-- Start at any cutoff when there is no previous cutoff. -/
theorem start (c : I) {R : I → Prop} (h : From c (fun d _ => R d)) : ∀ᶠ d in atTop, R d :=
  ((eventually_ge_atTop c).and h.eventually).mono fun _ hd => hd.2 hd.1

end From

end OAI.NumberTheory.Transcendence.Spread
