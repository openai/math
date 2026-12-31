module

public import OAI.NumberTheory.Langlands.PriceDefs
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Products

For the core convolution result we only need an ordinary bifunctor of
triangulated categories, exact in each variable.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory

variable {C D E : TriCat.{0}}

/-- Product compatibility of prices as in P4,
windows:frames. -/
structure Product (P : Price C) (Q : Price D) (R : Price E) (F : C ⥤ D ⥤ E) : Prop where
  left (Y) : TriCat.Exact (F.flip.obj Y)
  right (X) : TriCat.Exact (F.obj X)
  charge (X Y) : R.Z ((F.obj X).obj Y) = P.Z X * Q.Z Y
  ge ⦃a b X Y⦄ : P.Ge a X → Q.Ge b Y → R.Ge (a+b) ((F.obj X).obj Y)
  low ⦃a b X Y⦄ : P.Low a X → Q.Low b Y → R.Low (a+b) ((F.obj X).obj Y)

end OAI.NumberTheory.Langlands.Price
