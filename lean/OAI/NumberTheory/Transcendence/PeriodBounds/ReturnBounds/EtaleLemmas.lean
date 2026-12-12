module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RootComponents
import OAI.NumberTheory.Transcendence.MixedTate.BG.Ring

/-!
# Étale helpers

Extracted from ReturnBounds.Descent for separation in the cumulative TR.
This builds on the proof of the return bounds.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open scoped TensorProduct

section
variable {R A B : Type} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

lemma etale_cancel [Algebra.Etale R A] [Algebra.Etale R B] (f : A →ₐ[R] B) :
    f.toRingHom.Etale := by
  let := f.toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq fun r => (f.commutes r).symm
  exact Algebra.Etale.of_restrictScalars R A B

omit [Algebra R A] in
lemma etale_injective {g : R →+* A} [IsDomain R] [Nontrivial A] (hg : g.Etale) :
    Function.Injective g := by
  let := g.toAlgebra
  have : Algebra.Etale R A := hg
  exact FaithfulSMul.algebraMap_injective R A

omit [Algebra R A] [Algebra R B] in
lemma Clopen.cancel {f : R →+* A} {g : A →+* B} (h : Clopen (g.comp f)) (he : f.Etale) :
    Clopen g :=
  of_etale (OAI.NumberTheory.Transcendence.MixedTate.BG.et_cancel he h.etale) (by
    intro x
    obtain ⟨y, hy⟩ := h.surj x
    exact ⟨_, hy⟩)

open Algebra.TensorProduct

variable (R A B) in
lemma etale_right [Algebra.Etale R A] :
    (includeRight : B →ₐ[R] A ⊗[R] B).toRingHom.Etale := by
  let : Algebra B (A ⊗[R] B) := rightAlgebra
  exact RingHom.Etale.isStableUnderBaseChange R A B (A ⊗[R] B)
    (RingHom.etale_algebraMap.mpr inferInstance)

end

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
