module

public import OAI.NumberTheory.Langlands.Price.MassDef

/-!
# Prices with a factor

Allow a zero scale. No exactness requested.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Price
variable {C D : TriCat.{0}}

structure Factor (P : Price C) (Q : Price D) (f : C → D) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  charge (x) : Q.Z (f x) = r * P.Z x
  mass (x) : Q.mass (f x) = r * P.mass x
  high {p x} : P.High p x → Q.High p (f x)
  low {p x} : P.Low p x → Q.Low p (f x)

end OAI.NumberTheory.Langlands.Price

