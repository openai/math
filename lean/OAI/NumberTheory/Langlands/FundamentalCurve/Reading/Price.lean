module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MeterBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Price
public import Mathlib.Algebra.Module.LinearMap.Rat

/-! # Total price of a metered reading -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reading

variable {k L B : Type} [Field k] [Ring L] [Algebra k L] [CommRing B] [Algebra k B]

open Classical in
/-- Pricing by total stable height. Equal to `beta m.height` when it vanishes on principals
(as happens under our meter hypotheses); otherwise zero. -/
def price (r : Reading k L B) (m : Meter k L) : Trop.Price k B :=
  if h : ∀ u, r.beta m.height (Trop.prin k u) = 0 then
    ⟨(r.beta m.height).toAddMonoidHom.toRatLinearMap,
      fun h => map_nonneg (r.beta m.height) h, h⟩
  else
    ⟨0, fun _ => le_rfl, fun _ => rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Reading
