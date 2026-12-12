module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.GeometricSheets

/-!
# Geometry lemmas interface

Every smooth affine domain over a number field is a
geometrically integral variety over a (possibly larger) number field.

A map from a geometrically integral variety into an affine
smooth variety in characteristic zero factors through a
geometrically integral clopen summand.

This builds on the proof of the return bounds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

structure Rocks : Prop where
  polish {F : Type} [Field F] [CharZero F]
      {E : IntermediateField ℚ F} [FiniteDimensional ℚ E]
      {A : Type} [CommRing A] [IsDomain A] [Algebra E A] [Algebra.Smooth E A]
      (x : A →ₐ[E] F) :
    ∃ (L : IntermediateField ℚ F) (h : E ≤ L) (_ : Algebra L A),
      FiniteDimensional ℚ L ∧ Algebra.Smooth L A ∧ Geometric L A ∧
      (∀ e, algebraMap E A e = algebraMap L A (IntermediateField.inclusion h e)) ∧
      (∀ c, x (algebraMap L A c) = (c : F))
  field {E : Type} [Field E] [CharZero E]
      {A : Type} [CommRing A] [IsDomain A] [Algebra E A] [Algebra.Smooth E A] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra E L) (_ : Algebra L A),
      IsScalarTower E L A ∧ FiniteDimensional E L ∧ Algebra.Smooth L A ∧ Geometric L A
  summand {E A B : Type} [Field E] [CharZero E]
      [CommRing A] [Algebra E A] [Algebra.Smooth E A]
      [CommRing B] [IsDomain B] [Algebra A B] :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra A C),
      IsDomain C ∧ Clopen (algebraMap A C) ∧ Algebra.Etale A C ∧ Nonempty (C →ₐ[A] B)
  factor {E : Type} [Field E] [CharZero E]
      {A B : Type} [CommRing A] [CommRing B] [Algebra E A] [Algebra E B]
      [Algebra.Smooth E A] (f : A →ₐ[E] B) (g : Geometric E B) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra E C)
      (p : A →ₐ[E] C) (q : C →ₐ[E] B),
      Algebra.Smooth E C ∧ Geometric E C ∧
      Clopen p.toRingHom ∧ p.toRingHom.Etale ∧ q.comp p = f

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
