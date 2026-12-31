module

public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Algebra.Algebra.Basic

/-!
# Rings with many units
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Trop

/-- Every primitive polynomial has infinitely many unit values on the ground field.
(Infinitely many parameters giving units, not necessarily infinitely many distinct units.) -/
def ManyUnits (k R : Type) [Field k] [CommRing R] [Algebra k R] : Prop :=
  ∀ (n : ℕ) (u : Fin n → R), Ideal.span (Set.range u) = ⊤ →
    Set.Infinite {c : k | IsUnit (∑ i, c ^ i.val • u i)}

end OAI.NumberTheory.Langlands.FundamentalCurve.Trop
