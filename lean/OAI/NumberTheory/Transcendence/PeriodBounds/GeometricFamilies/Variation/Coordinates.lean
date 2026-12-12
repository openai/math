module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.HorizontalFrames
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import OAI.NumberTheory.Transcendence.Geo.Smooth.RingCriterion

/-!
# Katz on coordinate charts of smooth bases

-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Variation

open IteratedPeriods PeriodRelations.Adelic.Relative.GenericFiber KaehlerDifferential

variable (E A : Type) [CommRing E] [CommRing A] [Algebra E A]

open MvPolynomial Polynomial in
public theorem axes_of_coordinates [Algebra.Smooth E A]
    {ι : Type} [Fintype ι] (t : ι → A)
    (b : Module.Basis ι A Ω[A⁄E]) (hb : ∀ i, b i = D E A (t i)) :
    ∃ a, AxisCoordinates E A t a := by
  classical
  have h : (algebraMap E A).FormalChart t := .of_basis inferInstance b hb
  let B (i : ι) := MvPolynomial {j // j ≠ i} E
  let σ (i : ι) : Polynomial (B i) ≃ₐ[E] MvPolynomial ι E :=
    (optionEquivLeft E _).symm.trans (renameEquiv E (Equiv.optionSubtypeNe i))
  let φ := MvPolynomial.aeval (R := E) t
  let a (i : ι) : Axis A :=
    { B := B i
      poly := φ.toRingHom.comp (σ i).toAlgHom.toRingHom
      ét := RingHom.Etale.stableUnderComposition _ _
        (.of_bijective (σ i).bijective) (h.etale
          (RingHom.finitePresentation_algebraMap.mpr inferInstance)) }

  have const (i : ι) (x : E) :
      (a i).const (algebraMap E (B i) x) = algebraMap E A x :=
    (φ.comp (σ i).toAlgHom).commutes x
  have other (i) (j : {j // j ≠ i}) : (a i).const (MvPolynomial.X j) = t j.val := by
    change φ (σ i (Polynomial.C _)) = _
    simp [B, σ, φ]
  have self (i) : (a i).t = t i := by
    change φ (σ i Polynomial.X) = _
    simp [B, σ, φ]
  exact ⟨a, ⟨b,hb⟩, self, fun i j hj => ⟨_, other i ⟨j, hj⟩⟩,
    fun i => ⟨_, RingHom.ext (const i)⟩⟩

public theorem exists_coordinates [Algebra.IsStandardSmooth E A] :
    ∃ (ι : Type) (_ : Fintype ι) (t : ι → A) (a : ι → Axis A), AxisCoordinates E A t a := by
  classical
  obtain ⟨_,_,_,_,⟨P⟩⟩ := Algebra.IsStandardSmooth.out (R := E) (S := A)
  let := Fintype.ofFinite ↥(Set.range P.map)ᶜ
  exact ⟨_, inferInstance, _, axes_of_coordinates E A _ P.basisKaehler P.basisKaehler_apply⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Variation
