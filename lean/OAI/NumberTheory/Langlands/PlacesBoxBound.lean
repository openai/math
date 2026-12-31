module

public import OAI.NumberTheory.Langlands.Place.Weight

/-!
# Large adelic boxes (interface)

Used for approximation of ordinary matrices in Paper 1. A box of sufficiently
large volume covers the adele quotient and contains a nonzero field element.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands


open Filter

/-- A box that covers and contains a nonzero vector. -/
structure BoxRich {K : Type} [Field K] [NumberField K] (r : Place K → ℝ) : Prop where
  approx (y : ∀ v : Place K, v.Comp) (h : ∀ᶠ v in cofinite, ‖y v‖ ≤ 1) :
    ∃ x : K, ∀ v, ‖algebraMap K _ x - y v‖ ≤ Real.exp (r v)
  nonzero : ∃ x : K, x ≠ 0 ∧ ∀ v : Place K, v.abv x ≤ Real.exp (r v)

/-- Box bound in logarithmic coordinates. -/
class AdeleBoxBound : Prop where
  bound (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ r : Place K → ℝ, (Function.support r).Finite →
      (∀ v : FinPlace K, ∃ x : K, v.toPlace.abv x = Real.exp (r v)) →
      C ≤ ∑' v, v.weight * r v → BoxRich r

end OAI.NumberTheory.Langlands
