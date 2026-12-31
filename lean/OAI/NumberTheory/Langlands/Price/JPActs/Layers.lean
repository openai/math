module
public import OAI.NumberTheory.Langlands.Price.MassDef
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! Exact price amplification. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Price

variable {C : TriCat.{0}} (P : Price C) (w : C → ℝ)

open CategoryTheory

/-- Price and charge compatibility of passive amplification by `v`,
including `v = 0`. -/
structure JPActs (T : C ⥤ C) (v : ℝ) : Prop where
  additive : T.Additive
  exact : TriCat.Exact T
  high {p X} : P.High p X → P.High p (T.obj X)
  low {p X} : P.Low p X → P.Low p (T.obj X)
  Z (X) : P.Z (T.obj X) = (v : ℂ) * P.Z X
  charge (X) : w (T.obj X) = v * w X
  mass (X) : P.mass (T.obj X) = v * P.mass X

end OAI.NumberTheory.Langlands.Price
