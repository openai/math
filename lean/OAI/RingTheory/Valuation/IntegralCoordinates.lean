module

public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Data.Fintype.Lattice

/-!
# Integral representatives of projective points

A nonzero finite tuple over a valued field can be scaled to have entries
in the valuation ring with one entry equal to one. We normalize at an entry
of largest value in the multiplicative convention.
-/

namespace OAI.RingTheory.Valuation

public section

variable {K R ι : Type*} [Field K] [CommRing R] [Algebra R K] [Finite ι] {x : ι → K}

theorem exists_integral_coordinates {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation K Γ₀} (h : v.Integers R) (hx : x ≠ 0) :
    ∃ (u : Kˣ) (y : ι → R), algebraMap R K ∘ y = u • x ∧ ∃ j, y j = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, hj⟩ := Finite.exists_max (fun k => v (x k))
  have hp := (v.pos_iff.mpr hi).trans_le (hj i)
  have hn := v.pos_iff.mp hp
  have he (k : ι) : ∃ a : R, algebraMap R K a = (x j)⁻¹ * x k :=
    h.exists_of_le_one (by rw [map_mul, map_inv₀, inv_mul_le_one₀ hp]; exact hj k)
  choose y hy using he
  refine ⟨Units.mk0 (x j)⁻¹ (inv_ne_zero hn), y, funext hy, j, h.hom_inj ?_⟩
  rw [hy, map_one, inv_mul_cancel₀ hn]

variable (R) in
theorem exists_integral_coordinates_of_isFractionRing [IsDomain R] [ValuationRing R]
    [IsFractionRing R K] (hx : x ≠ 0) :
    ∃ (u : Kˣ) (y : ι → R), algebraMap R K ∘ y = u • x ∧ ∃ j, y j = 1 :=
  exists_integral_coordinates (ValuationRing.integers R K) hx

end

end OAI.RingTheory.Valuation
