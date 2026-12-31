module

public import OAI.NumberTheory.Langlands.PriceDefs

/-!
# Integer phases

Predicate on a price with all phases supported on the integers. Typical example:
phase `-j` on degree `j` coefficients. The strict high aisle convention means
that an object in `High k` has lower bound `k+1` (not necessarily strict).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Price

/-- The price has integer phases. -/
def IsIntegral {C : TriCat.{0}} (P : Price C) : Prop :=
  ∀ (k : ℤ) (X : C), P.High k X → P.Ge (k + 1 : ℝ) X

end OAI.NumberTheory.Langlands.Price
