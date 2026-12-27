module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Prescribing all finite valuations

A principal prime gives an element of prescribed nonzero valuation there and
valuation one everywhere else. In a principal ideal domain we can therefore
prescribe the valuations simultaneously, provided only finitely many differ
from one.

The computations with a prime-power generator generalize the lemmas of
`OAI.NumberTheory.CMField.NormOneApproximation`.
-/

public section
open IsDedekindDomain WithZero

namespace OAI.RingTheory.DedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- A generator of the `M`-th power of a prime has order `M` at that prime. -/
lemma intValuation_of_span_eq_prime_pow
    (w : HeightOneSpectrum R) (M : ℕ) (a : R)
    (ha : a ≠ 0) (hspan : w.asIdeal ^ M = Ideal.span {a}) :
    w.intValuation a = WithZero.exp (-(M : ℤ)) := by
  rw [w.intValuation_eq_exp_neg_multiplicity ha, ← hspan,
    multiplicity_pow_self_of_prime w.prime]

/-- Away from that prime, the generator is a unit locally. -/
lemma intValuation_of_span_eq_prime_pow_of_ne
    (w p : HeightOneSpectrum R) (M : ℕ) (a : R)
    (hspan : w.asIdeal ^ M = Ideal.span {a}) (hp : p ≠ w) :
    p.intValuation a = 1 := by
  apply p.intValuation_eq_one_iff.mpr
  intro hmem
  have hdvd : p.asIdeal ∣ w.asIdeal ^ M := by
    rw [hspan, Ideal.dvd_span_singleton]
    exact hmem
  have hle : w.asIdeal ≤ p.asIdeal :=
    Ideal.dvd_iff_le.mp (p.prime.dvd_of_dvd_pow hdvd)
  apply hp
  apply HeightOneSpectrum.asIdeal_injective
  exact ((w.isMaximal).eq_of_le (p.isPrime.ne_top) hle).symm

variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- Realize one prescribed value at a principal prime without changing
any of the other values. -/
theorem exists_valuation_eq_and_eq_one
    (v : HeightOneSpectrum R) [h : v.asIdeal.IsPrincipal] {x : ℤᵐ⁰} (hx : x ≠ 0) :
    ∃ b : Kˣ, v.valuation K b = x ∧ ∀ w ≠ v, w.valuation K b = 1 := by
  obtain ⟨a, ha⟩ := h.principal
  have hn : a ≠ 0 := by
    rintro rfl
    exact v.ne_bot (by simpa using ha)
  have hK := (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hn
  have hs : v.asIdeal ^ 1 = Ideal.span {a} := by simpa using ha
  refine ⟨Units.mk0 ((algebraMap R K) a ^ (-log x)) (zpow_ne_zero _ hK), ?_, ?_⟩
  · simp [HeightOneSpectrum.valuation_of_algebraMap,
      intValuation_of_span_eq_prime_pow v 1 a hn hs, exp_log hx]
  · intro w hw
    simp [HeightOneSpectrum.valuation_of_algebraMap,
      intValuation_of_span_eq_prime_pow_of_ne v w 1 a hs hw]

/-- Every finitely supported assignment of nonzero prime values comes from
a single nonzero element of the fraction field of a principal ideal domain. -/
theorem exists_prescribed_valuations [IsPrincipalIdealRing R]
    (f : HeightOneSpectrum R → ℤᵐ⁰) (hf : ∀ v, f v ≠ 0)
    (hs : (Function.mulSupport f).Finite) :
    ∃ b : Kˣ, ∀ v, v.valuation K b = f v := by
  classical
  choose b hb ho using fun v => exists_valuation_eq_and_eq_one K v (hf v)
  refine ⟨∏ w ∈ hs.toFinset, b w, fun v => ?_⟩
  rw [Units.coe_prod, map_prod, ← hb v]
  refine Finset.prod_eq_single v (fun w _ hw => ho w v hw.symm) (fun h => ?_)
  rw [hb]
  simpa using h

end OAI.RingTheory.DedekindDomain.HeightOneSpectrum
