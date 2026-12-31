module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import OAI.NumberTheory.Langlands.PPHom

/-!
# Cylinders on predicate systems

On a tensor additive category of passive wires, a cylinder operation extends predicate
conditions on wires to larger words containing them. We axiomatize just right cylinder.
In addition to the coherence and naturality conditions, this operation is required to
be a PP-homomorphism (tensoring with actual wires is exact). Interchange, expressing
that rectangles commute with images on disjoint wires, is an optional extra condition.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

universe u

variable {C : Ac.{u}} [Tensor C]

/-- Tensor operations on a predicate system. -/
structure TensorPP (P : RawPP C) where
  /-- Impose predicate on the left wire; free on right wire. -/
  cyl (Y : C) {X : C} : P.pred X → P.pred (X ⊗ₒ Y)
  cyl_top (Y : C) {X : C} : cyl Y (⊤ : P.pred X) = ⊤
  cyl_bot (Y : C) {X : C} : cyl Y (⊥ : P.pred X) = ⊥
  cyl_sup (Y : C) {X : C} (A B : P.pred X) : cyl Y (A ⊔ B) = cyl Y A ⊔ cyl Y B
  cyl_inf (Y : C) {X : C} (A B : P.pred X) : cyl Y (A ⊓ B) = cyl Y A ⊓ cyl Y B
  cyl_map (Y : C) {X X' : C} (f : Mor X X') (A : P.pred X) :
    cyl Y (P.map f A) = P.map (f ▷ₐ Y) (cyl Y A)
  cyl_pre (Y : C) {X X' : C} (f : Mor X X') (A : P.pred X') :
    cyl Y (P.pre f A) = P.pre (f ▷ₐ Y) (cyl Y A)
  cyl_nat {X Y Y' : C} (g : Mor Y Y') (A : P.pred X) :
    P.map (X ◁ₐ g) (cyl Y A) ≤ cyl Y' A
  cyl_assoc {X : C} (A : P.pred X) (Y Z : C) :
    P.map (tAssoc X Y Z).hom (cyl Z (cyl Y A)) = cyl (Y ⊗ₒ Z) A
  cyl_unit {X : C} (A : P.pred X) :
    P.map (tRUnit X).hom (cyl (tUnit C) A) = A

namespace TensorPP

variable {P : RawPP C} (T : TensorPP P) {X X' Y : C}

attribute [simp] cyl_top cyl_bot cyl_sup cyl_inf

def cylHom (Y : C) : P.Hom (P.pull (tRight Y)) where
  app := T.cyl Y
  app_top := T.cyl_top _
  app_bot := T.cyl_bot _
  app_sup := T.cyl_sup _
  app_inf := T.cyl_inf _
  app_map := T.cyl_map _
  app_pre := T.cyl_pre _

/-- Impose predicate on right wire; free on left. -/
def lcyl (X : C) (B : P.pred Y) : P.pred (X ⊗ₒ Y) :=
  P.map (tBraid Y X).hom (T.cyl X B)

/-- Rectangle of two predicates. -/
def rect (A : P.pred X) (B : P.pred Y) : P.pred (X ⊗ₒ Y) :=
  T.cyl Y A ⊓ T.lcyl X B

/-- Interchange with images. Necessary and sufficient for biexact tensor product of
intervals. -/
def Interchange : Prop :=
  ∀ {X X' Y : C} (f : Mor X X') (A : P.pred X) (B : P.pred Y),
    P.map (f ▷ₐ Y) (T.rect A B) = T.rect (P.map f A) B

/-- A homomorphism of predicate systems respects cylinders. -/
def Compat {Q : RawPP C} (U : TensorPP Q) (h : P.Hom Q) : Prop :=
  ∀ (Y : C) {X : C} (A : P.pred X), h (T.cyl Y A) = U.cyl Y (h A)

end TensorPP

end OAI.NumberTheory.Langlands
