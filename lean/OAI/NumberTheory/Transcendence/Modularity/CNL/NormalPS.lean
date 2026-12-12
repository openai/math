module

public import OAI.NumberTheory.Transcendence.Modularity.CNL.ReducedBaseChange
import OAI.NumberTheory.Transcendence.Modularity.CNL.Regular
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Base change polynomial → power series

For normality computations at cusps. See `NormalBaseChange` for the
criterion and `ReducedBaseChange` for the F-finite step.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CNL

open IsLocalRing

namespace PowerSeriesAux

open PowerSeries

variable (R : Type*) [CommRing R]

variable [IsRegularLocalRing R]

/-- No ramification in codimension one. If every polynomial in `r` were
divisible by the square of a generator, the polynomial contraction would
be derivative-closed. Hence it would contain a nonzero constant by induction
on degree. Yet this cannot happen either, as an irreducible constant stays
irreducible in power series. -/
lemma ram [CharZero R] (r : Ideal R⟦X⟧) [hr : r.IsPrime] (ht : r.height ≤ 1)
    (hn : r.under (Polynomial R) ≠ ⊥) :
    maximalIdeal (Localization.AtPrime r) =
      (r.under (Polynomial R)).map (algebraMap (Polynomial R) _) := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal,
    IsScalarTower.algebraMap_eq (Polynomial R) R⟦X⟧]
  apply le_antisymm _ (by rw [← Ideal.map_map]; exact Ideal.map_mono Ideal.map_comap_le)
  by_contra h
  have := IsRegularLocalRing.isDomain R
  have := regular R
  have := IsRegularLocalRing.uniqueFactorizationMonoid R
  have := IsRegularLocalRing.uniqueFactorizationMonoid R⟦X⟧
  have ne : r ≠ ⊥ := by
    rintro rfl
    exact hn ((RingHom.injective_iff_ker_eq_bot (algebraMap (Polynomial R) R⟦X⟧)).mp (Polynomial.coe_injective R))
  have height : r.height = 1 :=
    ht.antisymm (Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp ne))
  obtain ⟨z,hz,hpz⟩ := hr.exists_mem_prime_of_ne_bot ne
  have gen := Ideal.eq_span_singleton_of_height_eq_one height hz hpz
  have factor (f : Polynomial R) (hf : (f : R⟦X⟧) ∈ r) :
      ∃ w ∈ r, (f : R⟦X⟧) = z * w := by
    obtain ⟨w,he⟩ := Ideal.mem_span_singleton.mp (gen.le hf)
    refine ⟨w, ?_, he⟩
    by_contra hw
    apply h
    rw [Ideal.map_le_iff_le_comap]
    apply gen.le.trans
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    rw [← Ideal.mul_unit_mem_iff_mem _
      (IsLocalization.map_units (M := r.primeCompl) (Localization.AtPrime r) ⟨w,hw⟩)]
    rw [← map_mul, ← he]
    exact Ideal.mem_map_of_mem _ (show f ∈ r.under (Polynomial R) from hf)
  have const : r.comap C = (⊥ : Ideal R) := by
    by_contra hc
    obtain ⟨x,hx,hpx⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot inferInstance hc
    obtain ⟨w,hw,he⟩ := factor (Polynomial.C x) (by rw [Polynomial.coe_C]; exact hx)
    rw [Polynomial.coe_C] at he
    have he' := congrArg constantCoeff he
    rw [constantCoeff_C, map_mul] at he'
    rcases hpx.irreducible.isUnit_or_isUnit he' with u | u
    · exact r.notMem_of_isUnit (isUnit_iff_constantCoeff.mpr u) hz
    · exact r.notMem_of_isUnit (isUnit_iff_constantCoeff.mpr u) hw
  apply hn
  apply le_bot_iff.mp
  intro f
  change (f : R⟦X⟧) ∈ r → f = 0
  induction f using (InvImage.wf Polynomial.degree wellFounded_lt).induction with
  | h f ih =>
    intro hf
    by_contra hf'
    have eq : Polynomial.derivative f = 0 := by
      apply ih _ (Polynomial.degree_derivative_lt hf')
      obtain ⟨w,hw,he⟩ := factor f hf
      rw [← derivative_coe, he, Derivation.leibniz]
      exact add_mem (r.mul_mem_right _ hz) (r.mul_mem_right _ hw)
    rw [Polynomial.eq_C_of_derivative_eq_zero eq, Polynomial.coe_C] at hf
    have hz' : f.coeff 0 = 0 := const.le hf
    exact hf' (by rw [Polynomial.eq_C_of_derivative_eq_zero eq, hz', map_zero])

end PowerSeriesAux

private lemma ff {O D : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [PerfectField (ResidueField O)] [CommRing D] [IsDomain D] (p : ℕ) [hp : Fact p.Prime] [CharP D p]
    (f : O →+* D) (hf : f.FiniteType) : (frobenius D p).Finite := by
  have hc : (p : O) ∈ RingHom.ker f := by rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  have ne : RingHom.ker f ≠ ⊥ := fun e => (Nat.cast_ne_zero (R := O)).mpr hp.out.ne_zero (e.le hc)
  have he := eq_maximalIdeal (Ring.DimensionLEOne.maximalOfPrime ne (RingHom.ker_isPrime _))
  have : CharP (ResidueField O) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (residue O), residue_eq_zero_iff, ← he]
    exact hc)
  let g : ResidueField O →+* D := Ideal.Quotient.lift _ f he.ge
  apply finite_frobenius_of_finiteType D p g
  · exact RingHom.FiniteType.of_comp_finiteType (f := residue O) hf
  · exact .of_surjective _ (frobeniusEquiv _ p).surjective

open PowerSeries PowerSeriesAux
open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
theorem NormalPowerSeries.assemblyStep : NormalPowerSeries where
  normal O {A} _ _ _ _ _ _ _ _ _ h := by
    have := regular O
    have := IsRegularLocalRing.isRegularRing O⟦X⟧
    have := flat O
    apply NormalBaseChange.normal (Polynomial O) O⟦X⟧ A h (ram O)
    intro q _ p hp hq
    have : Fact p.Prime := ⟨hp⟩
    have : CharP (A ⧸ q) p := (CharP.charP_iff_prime_eq_zero hp).mpr
      (by rw [← map_natCast (Ideal.Quotient.mk q), Ideal.Quotient.eq_zero_iff_mem]; exact hq)
    have := IsNoetherianRing.of_finite (Polynomial O) A
    have : IsReduced (O⟦X⟧ ⊗[Polynomial O] (A ⧸ q)) := by
      refine reduced_tensor _ _ p ?_ Polynomial.X (by rw [X_eq]; exact jac O) ?_
      · apply ff p ((algebraMap (Polynomial O) (A ⧸ q)).comp (algebraMap O (Polynomial O)))
        apply RingHom.FiniteType.comp <;> rw [RingHom.finiteType_algebraMap] <;> infer_instance
      · intro n z
        refine ⟨trunc n z, ?_⟩
        rw [map_pow, X_eq, X_pow_dvd_iff]
        intro m hm
        change coeff m ((↑(trunc n z) : O⟦X⟧) - z) = _
        simp [coeff_trunc, hm]
    let e := (Algebra.TensorProduct.tensorQuotientEquiv (R := Polynomial O) O⟦X⟧ A O⟦X⟧ q).symm
    exact isReduced_of_injective e e.injective

end OAI.NumberTheory.Transcendence.Modularity.CNL
