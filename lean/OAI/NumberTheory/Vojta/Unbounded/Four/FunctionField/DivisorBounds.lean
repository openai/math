module

public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Data.Set.Card

/-!
# Interfaces for function-field API

To separate theorems and dependencies, some central propositions
about places, divisors, Riemann spaces and ramification are specified
here. Downstream code can take `[FunctionFieldTheory]` (or one of the smaller
interfaces) as an argument. Such arguments are discharged using the
theorem in `FunctionField.DivisorTheory`.

In particular `rr_lower`, `rr_high` certify genus and weak RR.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four

open Filter
open scoped IntermediateField

class PlaceTheory : Prop where
  residue {F : Type} [Field F] [Algebra K F] [IsCurve F] (P : Place F)
    {x : F} (hx : P.Reg x) : ∃ a : K, P.Van (x - algebraMap K F a)
  place_of_not_top {F : Type} [Field F] [Algebra K F] [IsCurve F]
    (V : ValuationSubring F) (hne : V ≠ ⊤) (h : ∀ a : K, algebraMap K F a ∈ V) :
    ∃ P : Place F, ∀ x, P.Reg x ↔ x ∈ V

class FinitenessOfSupport : Prop extends PlaceTheory where
  finite {F : Type} [Field F] [Algebra K F] [IsCurve F] (x : F) :
    Set.Finite {P : Place F | P.ord x ≠ 0}

class DivisorTheory : Prop extends FinitenessOfSupport where
  fdeg_eq {F : Type} [Field F] [Algebra K F] [IsCurve F]
    {x : F} (hx : Nonconstant x) : fdeg x = Module.finrank K⟮x⟯ F
  separate {F : Type} [Field F] [Algebra K F] [IsCurve F] (P Q : Place F)
    (hne : P ≠ Q) {t : F} (ht : Nonconstant t) (hp : P.Reg t) (hq : Q.Reg t) :
    ∃ x : F, IsIntegral (Algebra.adjoin K {t}) x ∧ P.res x ≠ Q.res x

class RiemannRochBounds : Prop extends DivisorTheory where
  rr_lower {F : Type} [Field F] [Algebra K F] [IsCurve F] (D : Divisor F) :
    deg D + 1 - (genus F : ℤ) ≤ (ell D : ℤ)
  rr_high (F : Type) [Field F] [Algebra K F] [IsCurve F] :
    ∃ n : ℤ, ∀ D : Divisor F, n ≤ deg D →
      (ell D : ℤ) = deg D + 1 - (genus F : ℤ)

variable {F : Type} [Field F] [Algebra K F]

/-- Points over `a` for the map given by `x`. -/
def fiber (x : F) (a : Option K) : Set (Place F) := {P | P.value x = a}

class FunctionFieldTheory : Prop extends RiemannRochBounds where
  generic_fiber {F : Type} [Field F] [Algebra K F] [IsCurve F]
    {x : F} (hx : Nonconstant x) :
    ∀ᶠ a : K in cofinite, (fiber x (some a)).ncard = fdeg x
  hurwitz {F : Type} [Field F] [Algebra K F] [IsCurve F]
    {x : F} (hx : Nonconstant x) :
    ∃ s : Finset (Option K),
      2 * (fdeg x : ℤ) + 2 * (genus F : ℤ) - 2 ≤
        ∑ a ∈ s, ((fdeg x : ℤ) - ((fiber x a).ncard : ℤ))

export PlaceTheory (place_of_not_top)
export RiemannRochBounds (rr_lower rr_high)
export FunctionFieldTheory (generic_fiber hurwitz)

variable [IsCurve F]

theorem Nonconstant.fdeg_eq [DivisorTheory] {x : F} (hx : Nonconstant x) :
    fdeg x = Module.finrank K⟮x⟯ F := DivisorTheory.fdeg_eq hx

theorem Place.separate [DivisorTheory] (P Q : Place F) (hne : P ≠ Q)
    {t : F} (ht : Nonconstant t) (hp : P.Reg t) (hq : Q.Reg t) :
    ∃ x : F, IsIntegral (Algebra.adjoin K {t}) x ∧ P.res x ≠ Q.res x :=
  DivisorTheory.separate P Q hne ht hp hq

end OAI.NumberTheory.Vojta.Unbounded.Four
