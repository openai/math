module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-!
# Monoidal structure on a given additive functor

Compared to `TFun` (monoidal functor), `AF.Monoidal` indexes by the prescribed functor.
Useful when stating existence of lifts, keeping definitional equalities.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C D : Ac}

section Sem

variable [SemTensor C] [SemTensor D]

/-- Symmetric semimonoidal structure on an additive functor. -/
structure AF.SemMonoidal (F : AF C D) where
  mul : ∀ X Y, IsoA (F X ⊗ₒ F Y) (F (X ⊗ₒ Y))
  mul_nat : ∀ {X X' Y Y'} (f : Mor X X') (g : Mor Y Y'),
    F.map f ⊗ₐ F.map g ≫ₐ (mul _ _).hom = (mul _ _).hom ≫ₐ F.map (f ⊗ₐ g)
  assoc : ∀ X Y Z,
    (mul X Y).hom ▷ₐ F Z ≫ₐ (mul _ _).hom ≫ₐ F.map (tAssoc X Y Z).hom =
    (tAssoc (F X) (F Y) (F Z)).hom ≫ₐ F X ◁ₐ (mul Y Z).hom ≫ₐ (mul _ _).hom
  braid : ∀ X Y,
    (mul X Y).hom ≫ₐ F.map (tBraid X Y).hom = (tBraid _ _).hom ≫ₐ (mul Y X).hom

@[instance_reducible]
def AF.SemMonoidal.promote {F : AF C D} (s : F.SemMonoidal) : STFun C D :=
  { F, s with }

@[instance_reducible]
def STFun.semMonoidal (F : STFun C D) : F.toAF.SemMonoidal :=
  { F with }

end Sem

variable [Tensor C] [Tensor D]

/-- Symmetric monoidal structure on an additive functor. -/
structure AF.Monoidal (F : AF C D) extends F.SemMonoidal where
  unit : IsoA (tUnit D) (F (tUnit C))
  lunit : ∀ X,
    unit.hom ▷ₐ F X ≫ₐ (mul _ _).hom ≫ₐ F.map (tLUnit X).hom = (tLUnit (F X)).hom
  runit : ∀ X,
    F X ◁ₐ unit.hom ≫ₐ (mul _ _).hom ≫ₐ F.map (tRUnit X).hom = (tRUnit (F X)).hom

@[instance_reducible]
def AF.Monoidal.promote {F : AF C D} (s : F.Monoidal) : TFun C D :=
  { F, s with }

@[instance_reducible]
def TFun.monoidal (F : TFun C D) : F.toAF.Monoidal :=
  { F with }

end OAI.NumberTheory.Langlands
