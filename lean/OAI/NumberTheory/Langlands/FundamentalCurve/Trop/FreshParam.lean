module

public import Mathlib.RingTheory.Ideal.Span

/-!
# Fresh parameters
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Trop

/-- Every primitive polynomial over the source takes a unit value at the parameter. -/
def FreshParam {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : S) : Prop :=
  ∀ (n : ℕ) (u : Fin n → R), Ideal.span (Set.range u) = ⊤ →
    IsUnit (∑ i, c ^ i.val * f (u i))

end OAI.NumberTheory.Langlands.FundamentalCurve.Trop
