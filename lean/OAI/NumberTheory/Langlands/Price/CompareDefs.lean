module

public import OAI.NumberTheory.Langlands.PriceDefs

/-!
# Displacement; displays

Small API for bounds comparing two prices by a functor or by identity.

The strict conditions use literal inclusions of aisles; one can also
ask just for closed phase bounds (`Sends`). For a display we ask for
the strict condition. For complete prices as in P4 this agrees with the
closed condition when charge is preserved.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory

variable {C E : TriCat.{0}} (P : Price C)

/-- The image respects closed bounds up to the given error. -/
structure Sends (Q : Price E) (F : C ⥤ E) (d : ℝ) : Prop where
  ge ⦃p X⦄ : P.Ge p X → Q.Ge (p-d) (F.obj X)
  low ⦃p X⦄ : P.Low p X → Q.Low (p+d) (F.obj X)

/-- The image respects cuts up to the given error. -/
structure Strict (Q : Price E) (F : C ⥤ E) (d : ℝ) : Prop where
  high ⦃p X⦄ : P.High p X → Q.High (p-d) (F.obj X)
  low ⦃p X⦄ : P.Low p X → Q.Low (p+d) (F.obj X)

/-- Displacement at most `d`. -/
structure Disp (Q : Price C) (d : ℝ) : Prop where
  high ⦃p X⦄ : P.High p X → Q.High (p-d) X
  low ⦃p X⦄ : P.Low p X → Q.Low (p+d) X

/-- Strictly price-preserving functor. To allow a rescaling/rotation,
apply to a price changed explicitly by the indicated factor. -/
structure Display (Q : Price E) (F : C ⥤ E) : Prop where
  exact : TriCat.Exact F
  charge (X) : Q.Z (F.obj X) = P.Z X
  high ⦃p X⦄ : P.High p X → Q.High p (F.obj X)
  low ⦃p X⦄ : P.Low p X → Q.Low p (F.obj X)

end OAI.NumberTheory.Langlands.Price
