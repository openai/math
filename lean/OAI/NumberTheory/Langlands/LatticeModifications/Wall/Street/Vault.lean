module

public import Mathlib.Algebra.Algebra.Defs
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Generic fraction ring
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street

variable {A : Type} [CommRing A]

lemma fraction (z : A) (r : IsRegular z) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (t : Bˣ),
      algebraMap A B z = t ∧ Function.Injective (algebraMap A B) ∧
      ∀ {C : Type} [CommRing C] (f : A →+* C), IsUnit (f z) →
        ∃ g : B →+* C, g.comp (algebraMap A B) = f := by
  refine ⟨Localization.Away z, inferInstance, inferInstance,
    (IsLocalization.Away.algebraMap_isUnit z).unit, rfl, ?_, ?_⟩
  · apply IsLocalization.injective (M := Submonoid.powers z)
    rintro _ ⟨n,rfl⟩
    exact (r.pow n).mem_nonZeroDivisors
  · intro C _ f h
    exact ⟨IsLocalization.Away.lift z h, RingHom.ext (IsLocalization.Away.lift_eq _ h)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
