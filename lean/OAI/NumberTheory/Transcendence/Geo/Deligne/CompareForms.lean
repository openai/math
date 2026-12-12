module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Comparison
import OAI.NumberTheory.Transcendence.Geo.Log.SecInto
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-! Global forms comparison for smooth affine cells. -/

public section

open CategoryTheory AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence.Cell
open Geo

lemma qiso_cohNat_Ninto {R : Type} [CommRing R] (X : Cell (SchFT R))
    (ha : ∀ a, IsAffine (X.X a).X) : (X.cohNat (Ninto R)).Qiso :=
  X.qiso_cohNat fun _ => Ninto_qiso_affine _

variable [DRComparison] {K : Type} [Field K]

lemma qiso_cohNat_dRforms (X : Cell (SchFT K)) (s : K →+* ℂ)
    (hs : ∀ a, Smooth (X.X a).π) (ha : ∀ a, IsAffine (X.X a).X) :
    (X.cohNat (dRforms K)).Qiso := by
  rw [dRforms, cohNat_comp]
  exact (X.qiso_cohNat_dRunit s hs).comp (X.qiso_cohNat_Ninto ha)

lemma fromForms_bijective (X : Cell (SchFT K)) (s : K →+* ℂ)
    (hs : ∀ a, Smooth (X.X a).π) (ha : ∀ a, IsAffine (X.X a).X) (i : ℤ) :
    Bijective (X.fromForms i) :=
  X.qiso_cohNat_dRforms s hs ha i

end OAI.NumberTheory.Transcendence.Cell
