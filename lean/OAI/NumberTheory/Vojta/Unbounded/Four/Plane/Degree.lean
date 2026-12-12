module

public import OAI.NumberTheory.Vojta.Unbounded.Four.Plane.CurveField
public import OAI.NumberTheory.Vojta.Unbounded.Four.MarkCount

/-!
# Degree via pole divisors

A generic projection has pole divisor exactly the max of the pole
divisors of affine coordinates, i.e., the line divisor. Thus the
degree of the line divisor is the field degree over the projection.
For the function field of a plane curve this is the plane degree,
by our computation in projected coordinates. Moreover, satisfying
the plane equation with this line divisor degree is sufficient to
recover the function field up to isomorphism.
-/

public section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.Curve

open Filter

variable {F : Type} [Field F] [Algebra K F] [IsCurve F]

section Poles

variable [FinitenessOfSupport]

private lemma poles_sub (x y : F) : poles (x - y) ≤ poles x ⊔ poles y := by
  simpa only [sub_eq_add_neg, poles_neg] using poles_add_le x (-y)

private lemma poles_mul (a : K) (x : F) : poles (algebraMap K F a * x) ≤ poles x := by
  simpa using poles_mul_le (algebraMap K F a) x

variable (x : Fin 2 → F)

lemma lineDiv_coords : lineDiv (coords x) = poles (x 0) ⊔ poles (x 1) := by
  have hp : 0 ≤ poles (x 0) ⊔ poles (x 1) := (poles_nonneg _).trans le_sup_left
  have hl : 0 ≤ lineDiv (coords x) := by
    simpa [coords] using neg_divs_le_lineDiv (coords x) 0
  apply le_antisymm
  · refine lineDiv_le_iff.mpr fun i ↦ (poles_le_iff hp).mp ?_
    fin_cases i
    · simpa [coords]
    · exact le_sup_left
    · exact le_sup_right
    · exact (poles_sub (-1 - x 0) (x 1)).trans (sup_le
        ((poles_sub _ _).trans (sup_le (by simpa) le_sup_left)) le_sup_right)
  · exact sup_le ((poles_le_iff hl).mpr (neg_divs_le_lineDiv (coords x) 1))
      ((poles_le_iff hl).mpr (neg_divs_le_lineDiv (coords x) 2))

private lemma poles_proj_le (a : K) : poles (proj a x) ≤ lineDiv (coords x) := by
  rw [lineDiv_coords]
  exact (poles_sub _ _).trans (sup_le le_sup_right ((poles_mul _ _).trans le_sup_left))

private lemma le_poles_proj {a b : K} (h : a ≠ b) :
    lineDiv (coords x) ≤ poles (proj a x) ⊔ poles (proj b x) := by
  have h₀ : poles (x 0) ≤ poles (proj a x) ⊔ poles (proj b x) := by
    rw [← poles_C_mul (sub_ne_zero.mpr h.symm) (x 0),
      show algebraMap K F (b - a) * x 0 = proj a x - proj b x by
        rw [map_sub, proj, proj]; ring]
    exact poles_sub _ _
  rw [lineDiv_coords]
  refine sup_le h₀ ?_
  rw [show x 1 = proj a x + algebraMap K F a * x 0 from (sub_add_cancel ..).symm]
  exact (poles_add_le _ _).trans (sup_le le_sup_left ((poles_mul _ _).trans h₀))

lemma generic_poles : ∀ᶠ a in cofinite, poles (proj a x) = lineDiv (coords x) := by
  have h : ∀ᶠ a in cofinite, ∀ P ∈ (lineDiv (coords x)).support,
      lineDiv (coords x) P ≤ poles (proj a x) P := by
    rw [Finset.eventually_all]
    intro P _
    rw [eventually_cofinite]
    refine Set.Subsingleton.finite fun a ha b hb ↦ ?_
    by_contra hab
    have := le_poles_proj x hab P
    rw [Finsupp.sup_apply] at this
    exact (max_lt (not_le.mp ha) (not_le.mp hb)).not_ge this
  filter_upwards [h] with a ha
  refine le_antisymm (poles_proj_le x a) fun P ↦ ?_
  by_cases hP : P ∈ (lineDiv (coords x)).support
  · exact ha P hP
  rw [Finsupp.notMem_support_iff.mp hP]
  exact poles_nonneg _ P

end Poles

variable [DivisorTheory] (s : Curve)

lemma deg_lineDiv : deg (lineDiv s.f) = s.m := by
  obtain ⟨a, hp, hd⟩ := ((generic_poles s.χ).and s.generic_shear_degree).exists
  have hn := nonconstant_iff_transcendental.mpr (transcendental_proj hd)
  rw [f, ← hp, deg_poles, hn.fdeg_eq, finrank_proj hd]

lemma exists_equiv {x : Fin 2 → F} (he : MvPolynomial.aeval x s.poly = 0)
    (hd : deg (lineDiv (coords x)) = s.m) :
    ∃ e : s.Fn ≃ₐ[K] F, e ∘ s.χ = x := by
  obtain ⟨a, hp, ha⟩ := ((generic_poles x).and s.generic_shear_degree).exists
  rw [← hp, deg_poles, Nat.cast_inj] at hd
  have hn : Nonconstant (proj a x) := fdeg_pos_iff.mp (hd.symm ▸ s.m_pos)
  exact equiv_proj ha hn.transcendental he (hn.fdeg_eq.symm.trans hd)

end OAI.NumberTheory.Vojta.Unbounded.Four.Curve
