module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Account

/-!
# The rectangular revenue hypothesis

This interface is used for a pair of registers and their slotted product,
even beyond the range of ordinary stations. We express the lower revenue
bound for additive fees. A blend gives the reverse inequality by passing
through rectangles in the raw gear. Therefore decay-free fullness matches
additive fees.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register

open Filter Mirror Epic Crate
open scoped Ac

variable {I : Type} {U : UFrame I} {g : I → Gear} {X Y Z : Wire g}
    {A : Type*} {B : Type*} {C : Type*}

/-- Product price from component projections. -/
def combined (l : C → A) (r : C → B) (a : A → ℝ) (b : B → ℝ) : C → ℝ :=
  fun z => a (l z) + b (r z)

/-- Product on plates. -/
def boxed (f : ∀ i, Mor (X i ⊗ₒ Y i) (Z i))
    (E : Plate g X) (F : Plate g Y) : Plate g Z :=
  fun i => (g i).c.map (f i) ((g i).g.rect (E i) (F i))

variable (p : Register U g A X) (q : Register U g B Y) (s : Register U g C Z)

/-- Fees fitting jointly. -/
structure FitsPair (s : Register U g C Z) (a : A → ℝ) (b : B → ℝ) : Prop where
  nn : 0 ≤ a
  nn' : 0 ≤ b
  depth : ∃ d e, 0 ≤ d ∧ 0 ≤ e ∧ s.crate.Deep (d+e) ∧
    (∀ x, a x ≤ d) ∧ (∀ y, b y ≤ e)

variable (f : ∀ i, Mor (X i ⊗ₒ Y i) (Z i))
    (l : C → A) (r : C → B)

/-- Square proposition: the geometric ingredients for exact fee additivity. -/
structure Square : Prop where
  revenue : ∃ x y, p.Fiscal x ∧ q.Fiscal y ∧ ∀ a b, s.FitsPair a b →
    y * p.crate.value a + x * q.crate.value b ≤ s.crate.value (combined l r a b)
  fiscal : ∃ z, s.Fiscal z
  blend : ∃ proto, p.BlendAt q s f proto (fun x y z => x = l z ∧ y = r z)
  unit : ∀ᶠ i in U.f,
    (p.crate.stall i).unit * (q.crate.stall i).unit = (s.crate.stall i).unit
  iso : ∀ᶠ i in U.f, (f i).IsIso
  depth : ∃ d, 0 < d ∧ s.crate.Deep d

/-- Box property: rectangles match full registers on the payload wire.

The foregoing criterion implies this, as well as equality of revenue. -/
def Boxed : Prop :=
  ∀ {a b}, s.FitsPair a b → ∀ {E F}, p.Full a E → q.Full b F →
    s.Full (combined l r a b) (boxed f E F)

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register
