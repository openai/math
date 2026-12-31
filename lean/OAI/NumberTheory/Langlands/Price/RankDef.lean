module

public import OAI.NumberTheory.Langlands.PriceDefs

/-!
# Arrow rank

-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Price
open CategoryTheory

/-- The sine rank of the map on the band `(p,p+1]`. Expressed via tail
charges. -/
def rk {C : TriCat.{0}} (P : Price C) (p : ℝ) {X Y : C} (f : X ⟶ Y) : ℝ :=
  P.D p X + P.D (p+1) Y - P.D (p+1) (C.cone f).choose
