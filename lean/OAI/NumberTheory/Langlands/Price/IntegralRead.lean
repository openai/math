module

public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.TriAc
public import OAI.NumberTheory.Langlands.Price.MassDef
public import OAI.NumberTheory.Langlands.Price.Integral

/-!
# Integer price: cohomology and tails
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory

variable {C : TriCat.{0}}

/-- Mass in degrees at least k, for use with integer prices. -/
def J (P : Price C) (k : ℤ) (X : C) : ℝ := P.mass (P.lower (-k) X)

/-- Basic properties of a realization of degree-zero cohomology
for an integer price in a measured abelian category. -/
structure Zeroth (P : Price C) {W : Ac.{0}} [Abel W] [Measured W]
    (H : AF C.ac W) : Prop where
  integral : P.IsIntegral
  exact {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z} : C.tri f g →
    ExactA (H.map (C.packMor f)) (H.map (C.packMor g))
  length (X) : len W (H (C.pack X)) = P.mass (P.piece (-1) 0 X)

end OAI.NumberTheory.Langlands.Price
