module

public import OAI.NumberTheory.Transcendence.Arith.Diophantine.Bounds
public import OAI.NumberTheory.Transcendence.Arith.Exponent.Defs
import Mathlib.Algebra.MvPolynomial.Equiv
import OAI.NumberTheory.Transcendence.Arith.Exponent.First

/-!
# Mahler exponents from finite type
-/

public section

namespace OAI.NumberTheory.Transcendence.Arith

open MvPolynomial

theorem HasFiniteIntMeasure.univariate
    {K : Type*} [NormedField K] [Algebra ℤ K] {x : K}
    (hx : HasFiniteIntMeasure (fun _ : Unit ↦ x)) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 2 ≤ H → ∀ f : Polynomial ℤ,
      f.natDegree ≤ d → f.supNorm ≤ H → Polynomial.aeval x f ≠ 0 →
        H ^ (-C) ≤ ‖Polynomial.aeval x f‖ := by
  obtain ⟨C, hC, h⟩ := hx d
  refine ⟨C, hC, fun H hH f hd hs ↦ ?_⟩
  let g := (uniqueAlgEquiv ℤ Unit).symm f
  have he : aeval (fun _ ↦ x) g = Polynomial.aeval x f :=
    eval₂_const_uniqueAlgEquiv_symm
  rw [← he]
  refine h H hH g ?_ ?_
  · refine Finset.sup_le fun i hi ↦ ?_
    rw [mem_support_iff, coeff_uniqueAlgEquiv_symm] at hi
    rw [Finsupp.sum_unique (fun _ ↦ rfl)]
    exact (Polynomial.le_natDegree_of_ne_zero hi).trans hd
  · intro i
    rw [coeff_uniqueAlgEquiv_symm]
    exact (f.le_supNorm _).trans hs

theorem HasFiniteIntMeasure.mahlerExponent_lt_top
    {x : ℂ} (hx : HasFiniteIntMeasure (fun _ : Unit ↦ x)) (d : ℕ) :
    mahlerExponent x d < ⊤ := by
  obtain ⟨C, _, hC⟩ := hx.univariate d
  refine lt_of_le_of_lt ?_ (EReal.coe_lt_top C)
  by_contra! h
  obtain ⟨f, ⟨hd, hn⟩, hs, hlt⟩ :=
    exists_of_lt_ordinaryExponent h (mahler_levels x d) 2
  exact hlt.not_ge (hC f.supNorm hs.le f hd le_rfl hn)

end OAI.NumberTheory.Transcendence.Arith
