module

public import OAI.NumberTheory.Padics.RationalApproximation
import OAI.NumberTheory.FinitePrime.PadicCompletion
import OAI.NumberTheory.FinitePrime.PrescribedAbsoluteValues
import Mathlib.Analysis.Normed.Ring.Ultra

/-!
# Simultaneous p-adic approximation over the rationals

Suppose we choose a ball at each rational prime and almost all the balls are ℤₚ.
There is a rational number belonging to every ball. We first prescribe the local
radii with the absolute values of one rational number, then rescale and add
approximants integral outside one prime.
-/

namespace OAI.NumberTheory.Padics

public section

open NumberField Filter Rat.HeightOneSpectrum

scoped instance fact_prime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem eventually_norm_ratCast_eq_one {q : ℚ} (hq : q ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ‖(q : ℚ_[p.val])‖ = 1 := by
  let e : FinitePlace ℚ ≃ Nat.Primes := FinitePlace.equivHeightOneSpectrum.trans primesEquiv
  have h : ∀ᶠ v : FinitePlace ℚ in cofinite, v q = 1 := FinitePlace.hasFiniteMulSupport hq
  filter_upwards [e.symm.injective.tendsto_cofinite.eventually h] with p hp
  rw [← FinitePrime.finitePlace_primesEquiv_symm]
  exact hp

theorem eventually_norm_ratCast_le_one (q : ℚ) :
    ∀ᶠ p : Nat.Primes in cofinite, ‖(q : ℚ_[p.val])‖ ≤ 1 := by
  obtain rfl | hq := eq_or_ne q 0
  · simp
  exact (eventually_norm_ratCast_eq_one hq).mono fun _ h => h.le

theorem exists_rat_forall_norm_sub_le_one (x : (p : Nat.Primes) → ℚ_[p.val])
    (hx : ∀ᶠ p in cofinite, ‖x p‖ ≤ 1) :
    ∃ q : ℚ, ∀ p, ‖(q : ℚ_[p.val]) - x p‖ ≤ 1 := by
  choose r hr using fun p => exists_rat_norm_sub_lt (x p) zero_lt_one
  let s := (eventually_cofinite.mp hx).toFinset
  refine ⟨∑ p ∈ s, r p, fun p => ?_⟩
  have bd (t : Finset Nat.Primes) (h : p ∉ t) :
      ‖∑ a ∈ t, (r a : ℚ_[p.val])‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun a ha =>
      (hr a).2 p (fun e => h ((Subtype.ext e).symm ▸ ha))
  rw [Rat.cast_sum, sub_eq_neg_add]
  by_cases hp : p ∈ s
  · rw [← Finset.add_sum_erase _ _ hp, ← add_assoc]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le (by rw [← sub_eq_neg_add, norm_sub_rev]; exact (hr p).1.le) (bd _ (by simp)))
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (by simpa [s] using hp) (bd _ hp))

theorem exists_ratUnit_prescribed_norms (u : (p : Nat.Primes) → ℚ_[p.val]ˣ)
    (hu : ∀ᶠ p : Nat.Primes in cofinite, ‖(u p : ℚ_[p.val])‖ = 1) :
    ∃ U : ℚˣ, ∀ p : Nat.Primes, ‖((U : ℚ) : ℚ_[p.val])‖ = ‖(u p : ℚ_[p.val])‖ := by
  let e : FinitePrime ℚ ≃ Nat.Primes := primesEquiv
  have : IsPrincipalIdealRing (𝓞 ℚ) :=
    .of_surjective Rat.ringOfIntegersEquiv.symm Rat.ringOfIntegersEquiv.symm.surjective
  let f (v : FinitePrime ℚ) := ‖(u (e v) : ℚ_[e v])‖
  have he (p) : f (e.symm p) = ‖(u p : ℚ_[p])‖ :=
    congrArg (fun q : Nat.Primes => ‖(u q : ℚ_[q])‖) (e.apply_symm_apply p)
  have h (v : FinitePrime ℚ) : ∃ x : v.adicCompletion ℚ, x ≠ 0 ∧ ‖x‖ = f v := by
    obtain ⟨p, rfl⟩ := e.symm.surjective v
    rw [he]
    let s := Padic.adicCompletionEquiv (𝓞 ℚ) p
    exact ⟨s (u p), (map_ne_zero s).mpr (u p).ne_zero, FinitePrime.norm_adicCompletionEquiv p _⟩
  obtain ⟨a, ha⟩ := FinitePrime.exists_prescribed_completion_norms f h
    (e.injective.tendsto_cofinite.eventually hu)
  refine ⟨a, fun p => ?_⟩
  rw [← FinitePrime.finitePlace_primesEquiv_symm, ha]
  exact he p

theorem exists_rat_forall_norm_sub_div_le_one (x : (p : Nat.Primes) → ℚ_[p.val])
    (hx : ∀ᶠ p in cofinite, ‖x p‖ ≤ 1)
    (u : (p : Nat.Primes) → ℚ_[p.val]ˣ)
    (hu : ∀ᶠ p : Nat.Primes in cofinite, ‖(u p : ℚ_[p.val])‖ = 1) :
    ∃ q : ℚ, ∀ p, ‖((q : ℚ_[p.val]) - x p) / (u p : ℚ_[p.val])‖ ≤ 1 := by
  obtain ⟨U, hU⟩ := exists_ratUnit_prescribed_norms u hu
  obtain ⟨q, hq⟩ := exists_rat_forall_norm_sub_le_one (fun p => x p / ((U : ℚ) : ℚ_[p.val])) (by
    filter_upwards [hx, hu] with p h h'
    rwa [norm_div, hU, h', div_one])
  refine ⟨q * (U : ℚ), fun p => ?_⟩
  rw [norm_div, ← hU, ← norm_div, sub_div, Rat.cast_mul,
    mul_div_cancel_right₀ _ (Rat.cast_ne_zero.mpr U.ne_zero)]
  exact hq p

end

end OAI.NumberTheory.Padics
