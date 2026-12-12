module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Calculus
public import OAI.NumberTheory.Transcendence.PeriodBounds.LabelOperators.Basic

/-!
# Residue patterns

Subgroup then quotient on labels (kernel coordinate of a first grading, then quotient
coordinate of a second). E.g. the sampling operation of *Arithmetic estimates* §10.1, after taking the
product. **This data is microscopic**; one pattern at one index.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds
namespace DigitWindows

section
variable [Digit]

/-- Two good charts
`X ↔ L × B`, `B ↔ Y × R`, for the grade at `Y`.
`Alphabet` for the outer types `X Y` not required in this structure.
-/
structure Pattern (X Y : Type) [AddCommGroup X] [AddCommGroup Y] where
  L : Type
  B : Type
  R : Type
  [alphaL : Alphabet L]
  [alphaB : Alphabet B]
  [alphaR : Alphabet R]
  [groupL : AddCommGroup L]
  [groupB : AddCommGroup B]
  [groupR : AddCommGroup R]
  left : X ≃ L × B
  right : B ≃ Y × R
  good_left : GoodChart left
  good_right : GoodChart right

attribute [instance] Pattern.alphaL Pattern.alphaB Pattern.alphaR
  Pattern.groupL Pattern.groupB Pattern.groupR

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

/-- Evaluate on stabilized spaces. -/
def Pattern.eval (p : Pattern X Y) {A : Arena} (x : A X) : A Y :=
  Arena.gradeQ p.right (Arena.gradeK p.left x)

end

/-!
# Finite pp expressions

For any context `Γ` with assigned wire calculi over one scale, and any
collection of terms (leaves), a `PP` term is given by a finite list of leaves
and a pattern for taking a residue of their product. The pattern (a family,
one per index) does **not** depend on the context point.
This syntax comes already flattened, convenient in *Arithmetic estimates* §§5,10.
The closure rules will show it's exactly the closure of leaves under products
and grading (including relabeling); to also allow anchors on arbitrary labels,
include them among the leaves.
-/

open LimitStates

variable {ι : Type} [Digit] {S : Scale ι}
  {X Y : ι → Type}
  [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)]
  [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)]

namespace Pattern

variable [S.Narrow X] (p : ∀ i, Pattern (X i) (Y i))

instance : S.Narrow (fun i => (p i).L) :=
  S.narrow_of_dvd (X := X) <| Filter.Eventually.of_forall fun i => by
    rw [Nat.card_congr (p i).left, Nat.card_prod]
    exact dvd_mul_right ..

instance : S.Narrow (fun i => (p i).B) :=
  S.narrow_of_dvd (X := X) <| Filter.Eventually.of_forall fun i => by
    rw [Nat.card_congr (p i).left, Nat.card_prod]
    exact dvd_mul_left ..

instance : S.Narrow (fun i => (p i).R) :=
  S.narrow_of_dvd (X := fun i => (p i).B) <| Filter.Eventually.of_forall fun i => by
    rw [Nat.card_congr (p i).right, Nat.card_prod]
    exact dvd_mul_left ..

include p in
theorem narrow : S.Narrow Y :=
  S.narrow_of_dvd (X := fun i => (p i).B) <| Filter.Eventually.of_forall fun i => by
    rw [Nat.card_congr (p i).right, Nat.card_prod]
    exact dvd_mul_right ..

end Pattern

variable [S.Narrow X] [S.Narrow Y]

/-- Evaluate in a calculus. -/
def Pattern.lift (C : LabelOperators S) (p : ∀ i, Pattern (X i) (Y i))
    (a : C.Obj X) : C.Obj Y :=
  C.gradeQ (fun i => (p i).right) (fun i => (p i).good_right)
    (C.gradeK (fun i => (p i).left) (fun i => (p i).good_left) a)

variable {Γ : Type*} (C : Γ → LabelOperators S)

/-- Type of predicates on terms in a context with calculus `C`. -/
abbrev Palette :=
  (X : ι → Type) →
    [∀ i, Alphabet (X i)] → [∀ i, AddCommGroup (X i)] → [S.Narrow X] →
    (∀ g, (C g).Obj X) → Prop

/-- Predicate of finite pp expressibility, in flattened form. -/
inductive PP (Leaf : Palette C) (b : ∀ g, (C g).Obj Y) : Prop
| intro (J : Type) [Finite J] (X : J → ι → Type)
    [∀ j i, Alphabet (X j i)] [∀ j i, AddCommGroup (X j i)] [∀ j, S.Narrow (X j)]
    (a : ∀ j g, (C g).Obj (X j))
    (ha : ∀ j, Leaf (X j) (a j))
    (p : ∀ i, Pattern (∀ j, X j i) (Y i))
    (hb : ∀ g, b g = Pattern.lift (C g) p ((C g).packPi (fun j => a j g)))

end DigitWindows
end OAI.NumberTheory.Transcendence.PeriodBounds
