module

public import OAI.NumberTheory.Langlands.PlaceAbsoluteValues
public import OAI.NumberTheory.Langlands.PowerSaving

/-!
# Minimum valuation on coefficients
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open _root_.Filter

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

/-- Minimum normalized valuation of x above q is j.
For finite j, this says the largest absolute value above q is q^(-j). -/
def Depth (q : Nat.Primes) (x : E) (j : WithTop ℤ) : Prop :=
  j.recTopCoe (x=0) fun k =>
    (∀ w : FinPlace E, w.p = q → w.toPlace.abv x ≤ (q.val : ℝ)^(-k)) ∧
    (∃ w : FinPlace E, w.p = q ∧ w.toPlace.abv x = (q.val : ℝ)^(-k))

/-- Depth on degree-one places restricted to a set of interest,
up to power-saving exceptions counted on rational primes. -/
def CommonDepth (S : Set (FinPlace F)) (t : FinPlace F → E)
    (j : WithTop ℤ) : Prop :=
  ∀ᶠ v in powerSavingPlaces F, v ∈ S → Depth v.p (t v) j

/-- Unique common depth, top iff a given condition. -/
def DepthResult (S : Set (FinPlace F)) (t : FinPlace F → E) (zero : Prop) : Prop :=
  ∃ j : WithTop ℤ, CommonDepth S t j ∧
    (∀ i, CommonDepth S t i → i = j) ∧
    (j = ⊤ ↔ zero)

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
