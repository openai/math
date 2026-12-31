module

public import OAI.NumberTheory.Langlands.Place.Map

import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-!
# Recognizing finite places by embeddings
-/

public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands

variable {K R : Type} [Field K] [NumberField K] [NormedField R]
  [IsUltrametricDist R]

/-- Integers have norm at most one in a nonarchimedean norm. -/
lemma mem_integers_of_integral {x : R} (hx : IsIntegral ℤ x) : x ∈ integers R := by
  have hi : IsIntegral (integers R) x := hx.tower_top
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact y.property

/-- An embedding into an ultrametric extension of the `p`-adics induces a finite place. -/
lemma FinPlace.exists_of_hom (f : K →+* R) (p : Nat.Primes)
    (hp : ‖(p.val : R)‖ = (p.val : ℝ)⁻¹) :
    ∃ v : FinPlace K, v.p = p ∧ ∀ x, ‖f x‖ = v.toPlace.abv x := by
  let g := (f.comp (algebraMap (𝓞 K) K)).codRestrict (integers R)
    (fun x => mem_integers_of_integral (IsIntegral.map f.toIntAlgHom x.2))
  let I := (IsLocalRing.maximalIdeal (integers R)).comap g
  have hm (x : 𝓞 K) : ‖f x‖ < 1 ↔ x ∈ I := (integers.mem_maximalIdeal (x := g x)).symm
  have hpI : (p.val : 𝓞 K) ∈ I := by
    rw [← hm, show ((p.val : 𝓞 K) : K) = ↑p.val from map_natCast (algebraMap (𝓞 K) K) _,
      map_natCast, hp]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)
  let v : FinPlace K := ⟨I, inferInstance, by
    intro h
    rw [h, Ideal.mem_bot] at hpI
    exact Nat.cast_ne_zero.mpr p.property.ne_zero hpI⟩
  have he : v.p = p := Nat.Primes.coe_nat_injective
    ((Nat.prime_dvd_prime_iff_eq v.p.property p.property).mp ((v.natCast_mem _).mp hpI))
  refine ⟨v, he, fun x => ?_⟩
  rw [v.abv_unique ((NormedField.toAbsoluteValue R).comp f.injective) hm]
  · rfl
  · change ‖f (v.p.val : K)‖ = _
    rw [he, map_natCast, hp]

end OAI.NumberTheory.Langlands
