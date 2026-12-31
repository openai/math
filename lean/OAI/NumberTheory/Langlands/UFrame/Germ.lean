module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Order.Filter.Germ.Basic

/-!
# Dependent ultraproducts

`U.Germ X` consists of total sections, modulo eventual equality. As with
`UFrame.eventually_exists`, the semantics of quantifiers is simplest if every `X i` is
inhabited.

We use the same equivalence relation as `Filter.Product`, but our own API to uniformly
handle dependent and constant families (in particular for transfer of algebra).
-/

@[expose] public section

open Filter

namespace OAI.NumberTheory.Langlands.UFrame

variable {I : Type*} (U : UFrame I)

/-- The ultraproduct type (of total sections modulo eventual equality). -/
def Germ (X : I → Type*) := Quotient (U.f.productSetoid X)

/-- The ultrapower type. -/
abbrev H (α : Type*) := U.Germ (fun _ => α)

variable {X : I → Type*} {Y : I → Type*} {Z : I → Type*} {α : Type*}

/-- The class of a section. -/
def cls (x : ∀ i, X i) : U.Germ X := Quotient.mk _ x

lemma cls_eq {x y : ∀ i, X i} :
    U.cls x = U.cls y ↔ ∀ᶠ i in U.f, x i = y i :=
  Quotient.eq

/-- The diagonal embedding. -/
def std (a : α) : U.H α := U.cls fun _ => a

lemma std_def (a : α) : U.std a = U.cls fun _ => a := rfl

@[simp]
lemma std_inj {a b : α} : U.std a = U.std b ↔ a = b :=
  (U.cls_eq).trans eventually_const

lemma std_injective : Function.Injective (U.std (α := α)) :=
  fun _ _ => U.std_inj.mp

namespace Germ
variable {U}

instance [∀ i, Nonempty (X i)] : Nonempty (U.Germ X) :=
  ⟨U.cls fun _ => Classical.ofNonempty⟩

instance [∀ i, Inhabited (X i)] : Inhabited (U.Germ X) :=
  ⟨U.cls fun _ => default⟩

/-- A representative of a germ. -/
noncomputable def rep (x : U.Germ X) : ∀ i, X i := Quotient.out x

@[simp]
lemma cls_rep (x : U.Germ X) : U.cls x.rep = x := Quotient.out_eq x

lemma eq_cls_rep (x : U.Germ X) : x = U.cls x.rep := x.cls_rep.symm

lemma rep_cls (x : ∀ i, X i) : ∀ᶠ i in U.f, (U.cls x).rep i = x i :=
  U.cls_eq.mp (cls_rep _)

lemma eq_iff {x y : U.Germ X} : x = y ↔ ∀ᶠ i in U.f, x.rep i = y.rep i := by
  rw [← cls_eq, cls_rep, cls_rep]

@[elab_as_elim]
lemma ind {p : U.Germ X → Prop} (x : U.Germ X) (h : ∀ t, p (U.cls t)) : p x :=
  Quotient.inductionOn x h

end Germ

lemma cls_surjective : Function.Surjective (U.cls (X := X)) :=
  fun x => ⟨_, x.cls_rep⟩

namespace Germ
variable {U}

/-- Lift a function through the quotient. -/
def lift {β : Sort*} (f : (∀ i, X i) → β)
    (h : ∀ x y, (∀ᶠ i in U.f, x i = y i) → f x = f y) (x : U.Germ X) : β :=
  Quotient.lift f h x

/-- Lift a binary function through the quotient. -/
def lift₂ {β : Sort*} (f : (∀ i, X i) → (∀ i, Y i) → β)
    (h : ∀ x y x' y', (∀ᶠ i in U.f, x i = x' i) → (∀ᶠ i in U.f, y i = y' i) →
      f x y = f x' y')
    (x : U.Germ X) (y : U.Germ Y) : β :=
  Quotient.lift₂ f h x y

end Germ

/-- Apply an operation pointwise to a germ. -/
def map (g : ∀ i, X i → Y i) : U.Germ X → U.Germ Y :=
  Germ.lift (fun x => U.cls fun i => g i (x i)) fun _ _ h =>
    U.cls_eq.mpr (h.mono fun i hi => congrArg (g i) hi)

@[simp]
lemma map_cls (g : ∀ i, X i → Y i) (x : ∀ i, X i) :
    U.map g (U.cls x) = U.cls fun i => g i (x i) := rfl

/-- Apply a binary operation pointwise to germs. -/
def map₂ (g : ∀ i, X i → Y i → Z i) : U.Germ X → U.Germ Y → U.Germ Z :=
  Germ.lift₂ (fun x y => U.cls fun i => g i (x i) (y i)) fun _ _ _ _ hx hy =>
    U.cls_eq.mpr ((hx.and hy).mono fun i h => congrArg₂ (g i) h.1 h.2)

@[simp]
lemma map₂_cls (g : ∀ i, X i → Y i → Z i) (x : ∀ i, X i) (y : ∀ i, Y i) :
    U.map₂ g (U.cls x) (U.cls y) = U.cls fun i => g i (x i) (y i) := rfl

/-- Apply an internal function (a germ of functions). -/
def Germ.app {U : UFrame I} (f : U.Germ (fun i => X i → Y i)) (x : U.Germ X) : U.Germ Y :=
  U.map₂ (fun _ g t => g t) f x

@[simp]
lemma app_cls (f : ∀ i, X i → Y i) (x : ∀ i, X i) :
    (U.cls f).app (U.cls x) = U.cls fun i => f i (x i) := rfl

/-- Truth of an internal proposition. -/
def Germ.Holds {U : UFrame I} : U.H Prop → Prop :=
  Germ.lift (fun p => ∀ᶠ i in U.f, p i) fun _ _ h =>
    propext (eventually_congr (h.mono fun _ => Iff.of_eq))

@[simp]
lemma holds_cls (p : I → Prop) : (U.cls p).Holds ↔ ∀ᶠ i in U.f, p i := .rfl

/-- Lift an indexed predicate. -/
def Pred (p : ∀ i, X i → Prop) (x : U.Germ X) : Prop := (U.map p x).Holds

@[simp]
lemma pred_cls (p : ∀ i, X i → Prop) (x : ∀ i, X i) :
    U.Pred p (U.cls x) ↔ ∀ᶠ i in U.f, p i (x i) := .rfl

/-- Lift an indexed relation. -/
def Rel (r : ∀ i, X i → Y i → Prop) (x : U.Germ X) (y : U.Germ Y) : Prop :=
  (U.map₂ r x y).Holds

@[simp]
lemma rel_cls (r : ∀ i, X i → Y i → Prop) (x : ∀ i, X i) (y : ∀ i, Y i) :
    U.Rel r (U.cls x) (U.cls y) ↔ ∀ᶠ i in U.f, r i (x i) (y i) := .rfl

end OAI.NumberTheory.Langlands.UFrame
