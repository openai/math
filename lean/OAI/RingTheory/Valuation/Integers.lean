module

public import Mathlib.RingTheory.Valuation.Integers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Canonical

/-!
# Reading ideal membership and local homomorphisms from a valuation

The value of an element of a valuation ring determines which ideals contain it.
For a normalized surjective discrete valuation we also characterize uniformizers.

These criteria generalize the finite-place calculations in the abelian BSD
formalization.
-/

public section

open IsLocalRing WithZero

namespace OAI.RingTheory.Valuation

section

variable {Γ R S K L : Type*} [LinearOrderedCommGroupWithZero Γ]
  [CommRing R] [CommRing S] [Field K] [Field L] [Algebra R K] [Algebra S L]

/-- An ideal of a valuation ring is determined by the values of its elements. -/
theorem map_comap_of_forall_exists_value_eq {w : Valuation L Γ} (hw : w.Integers S)
    (i : R →+* S)
    (h : ∀ y : S, ∃ x : R, w (algebraMap S L (i x)) = w (algebraMap S L y))
    (J : Ideal S) : (J.comap i).map i = J := by
  refine le_antisymm Ideal.map_comap_le fun y hy => ?_
  obtain ⟨x, hx⟩ := h y
  have hm : x ∈ J.comap i := J.mem_of_dvd (hw.dvd_of_le hx.le) hy
  exact ((J.comap i).map i).mem_of_dvd (hw.dvd_of_le hx.ge) (Ideal.mem_map_of_mem i hm)

variable {v : Valuation K Γ}

theorem mem_maximalIdeal_iff [IsLocalRing R] (hv : v.Integers R) {x : R} :
    x ∈ maximalIdeal R ↔ v (algebraMap R K x) < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, hv.isUnit_iff_valuation_eq_one]
  exact ne_iff_lt_iff_le.mpr (hv.map_le_one x)

theorem isLocalHom_of_value_eq {w : Valuation L Γ} (hv : v.Integers R) (hw : w.Integers S)
    (i : R →+* S) (h : ∀ x : R, w (algebraMap S L (i x)) = v (algebraMap R K x)) :
    IsLocalHom i where
  map_nonunit x hu := hv.isUnit_iff_valuation_eq_one.mpr
    ((h x).symm.trans (hw.isUnit_iff_valuation_eq_one.mp hu))

end

variable {R F : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field F] [Algebra R F]

/-- For a surjective integer-valued valuation, a uniformizer is precisely an
element of valuation −1 (multiplicative convention `exp (-1)`). -/
theorem irreducible_iff_eq_exp_neg_one {w : Valuation F ℤᵐ⁰}
    (h : w.Integers R) (s : Function.Surjective w) (x : R) :
    Irreducible x ↔ w (algebraMap R F x) = exp (-1) := by
  have mem (y : R) : y ∈ maximalIdeal R ↔ w (algebraMap R F y) ≤ exp (-1) := by
    rw [mem_maximalIdeal_iff h, ← lt_mul_exp_iff_le exp_ne_zero,
      ← exp_add, neg_add_cancel, exp_zero]
  constructor
  · intro hx
    apply le_antisymm ((mem x).mp hx.not_isUnit)
    obtain ⟨a, ha⟩ := s (exp (-1))
    obtain ⟨y, rfl⟩ := h.exists_of_le_one (by rw [ha, ← exp_zero]; exact exp_le_exp.mpr (by decide))
    rw [← ha, ← h.dvd_iff_le, ← Ideal.mem_span_singleton, ← hx.maximalIdeal_eq,
      mem, ha]
  · intro hx
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
    ext y
    rw [mem, Ideal.mem_span_singleton, h.dvd_iff_le, hx]

end OAI.RingTheory.Valuation

end
