module

public import OAI.NumberTheory.Transcendence.Modularity.CNL.PS
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Regular
import OAI.NumberTheory.Transcendence.Geo.An.PrincipalFlat

/-!
# Regularity of power series rings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CNL

namespace PowerSeriesAux

open PowerSeries

variable (R : Type*) [CommRing R]

lemma ker : Ideal.span {(X : R⟦X⟧)} = RingHom.ker constantCoeff := by
  ext
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, X_dvd_iff]

lemma jac : (X : R⟦X⟧) ∈ Ideal.jacobson ⊥ := by
  rw [Ideal.jacobson_bot]; exact X_mem_jacobson ()

lemma X_eq : algebraMap (Polynomial R) R⟦X⟧ Polynomial.X = X :=
  Polynomial.coe_X

lemma flat [IsNoetherianRing R] : Module.Flat (Polynomial R) R⟦X⟧ := by
  rw [← RingHom.flat_algebraMap_iff]
  refine RingHom.Flat.of_principal Polynomial.X Polynomial.constantCoeff constantCoeff
    Polynomial.constantCoeff_surjective constantCoeff_surj
    (RingHom.ext fun _ => Polynomial.constantCoeff_coe _) ?_ ?_ ?_ ?_ (RingHom.Flat.id R)
  · intro f hf
    exact Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr hf)
  · rw [X_eq, ker]
  · rw [X_eq]; exact X_mul_injective
  · rw [X_eq]; exact jac R

variable [IsRegularLocalRing R]

lemma regular : IsRegularLocalRing R⟦X⟧ := by
  have : IsRegularLocalRing (R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧)}) := by
    rw [ker]
    exact .of_ringEquiv (RingHom.quotientKerEquivOfSurjective constantCoeff_surj).symm
  have := IsRegularLocalRing.isDomain R
  exact .of_quotient_singleton (mem_nonZeroDivisors_iff_ne_zero.mpr X_ne_zero)

end PowerSeriesAux

lemma mvPowerSeries_regular (σ R : Type*) [CommRing R] [IsRegularLocalRing R] [Finite σ] :
    IsRegularLocalRing (MvPowerSeries σ R) := by
  induction σ using Finite.induction_empty_option with
  | of_equiv e ih => exact .of_ringEquiv (MvPowerSeries.renameEquiv R e).toRingEquiv
  | h_empty => exact .of_ringEquiv (emptyPS _ R).symm.toRingEquiv
  | @h_option τ _ ih =>
    have := PowerSeriesAux.regular (MvPowerSeries τ R)
    exact .of_ringEquiv (optionPS _ R).symm.toRingEquiv

end OAI.NumberTheory.Transcendence.Modularity.CNL
