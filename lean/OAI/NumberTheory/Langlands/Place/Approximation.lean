module

public import OAI.NumberTheory.Langlands.PlacesCompletion
import OAI.NumberTheory.Langlands.PlacesRestrict

/-! Weak approximation. -/

public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.Place

variable {K : Type} [Field K] [NumberField K] {ι : Type}

lemma denseRange_pi [Finite ι] (v : ι → Place K) (hv : Function.Injective v) :
    DenseRange (algebraMap K (Π i, (v i).Comp)) := by
  let f (i : ι) := (algebraMap K (v i).Comp).comp (WithAbs.equiv (v i).abv).toRingHom
  have hc (i : ι) : Isometry (f i) :=
    AddMonoidHomClass.isometry_of_norm (f i) (fun _ => (v i).norm_algebraMap _)
  have hd (i : ι) : DenseRange (f i) :=
    (v i).denseRange.mono (by
      rintro _ ⟨x, rfl⟩
      exact ⟨(WithAbs.equiv _).symm x, rfl⟩)
  exact (DenseRange.piMap hd).comp (AbsoluteValue.denseRange_algebraMap_pi
    (fun i => (v i).isNontrivial)
    (fun _ _ h e => h (hv (eq_of_isEquiv e)))) (.piMap fun i => (hc i).continuous)

end OAI.NumberTheory.Langlands.Place
