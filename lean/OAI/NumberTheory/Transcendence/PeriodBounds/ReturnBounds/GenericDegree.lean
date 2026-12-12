module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.PrescribedLifts
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Algebra.Polynomial.Basis

/-!
# Generic degree

Some elementary rank consequences. Extra avoidance for packets
(by clearing algebraic coefficients).

This builds on the proof of the return bounds.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open Module

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] [IsDomain R]

omit [IsDomain R] in
lemma injective_finrank_pos (h : 0 < finrank R A) :
    Function.Injective (algebraMap R A) :=
  (injective_iff_map_eq_zero _).mpr fun r hr => by
    by_contra hne
    exact (Cardinal.toNat_pos.mp h).1 (rank_eq_zero_iff.mpr fun a =>
      ⟨r, hne, by rw [Algebra.smul_def, hr, zero_mul]⟩)

lemma algebraic_finrank_pos (h : 0 < finrank R A) : Algebra.IsAlgebraic R A := by
  refine ⟨fun a => ?_⟩
  by_contra ha
  have := (Polynomial.aeval (R := R) a).toLinearMap.rank_le_of_injective
    (transcendental_iff_injective.mp ha)
  exact (Cardinal.toNat_pos.mp h).2.not_ge (by
    simpa [← (Polynomial.basisMonomials R).mk_eq_rank''] using this)

open MvPolynomial

lemma injective_sheetDegree {E : Type} [Field E] [Algebra E A] {σ : Type} {coord : σ → A}
    (h : 0 < sheetDegree E coord) :
    Function.Injective (aeval (R := E) coord) :=
  letI := (aeval (R := E) coord).toAlgebra
  injective_finrank_pos h

theorem ExtraAvoidance.of_prerequisites : ExtraAvoidance := by
  intro σ F _ _ disk H r pkt E _ _ T _ _ _ _ coord deg f hf N _ _ P hp
  obtain ⟨q, hq, d⟩ := exists_dvd_map_of_isAlgebraic (R := ℚ) hp
  let g := aeval coord (map (algebraMap ℚ E) q)
  have hg : g ≠ 0 :=
    (map_ne_zero_iff _ (injective_sheetDegree deg)).mpr
      ((map_ne_zero_iff _ (map_injective _ (algebraMap ℚ E).injective)).mpr hq)
  obtain ⟨s, hs, hs'⟩ := pkt E T coord deg (f*g) (mul_ne_zero hf hg)
  rw [map_mul, mul_ne_zero_iff] at hs'
  refine ⟨s, hs, hs'.1, fun τ ν => ?_⟩
  let i := τ.comp s.point.toRingHom
  have h : eval₂ ν (i ∘ coord) (map (algebraMap ℚ N) q) = i g := by
    unfold g
    rw [aeval_def, eval₂_comp_left, eval₂_map, eval₂_map]
    exact congrArg (fun j => eval₂ j (i ∘ coord) q) (Subsingleton.elim ..)
  exact ne_zero_of_dvd_ne_zero (h.trans_ne ((map_ne_zero τ).mpr hs'.2))
    (map_dvd (eval₂Hom ν (i ∘ coord)) d)

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
