module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RootSpecialization

/-!
# Tautological equations

Properties in the formalism of the root cover.
Also comparing discriminant to resultant.

This builds on the proof of the return bounds.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open MvPolynomial Equations

variable {σ : Type}

lemma trivialEquation_irreducible (j : σ) :
    Irreducible (X none - X (some j) : MvPolynomial (Option σ) ℤ) := by
  rw [← MulEquiv.irreducible_iff (f := optionEquivLeft ℤ σ)]
  simpa using Polynomial.irreducible_X_sub_C (X j : MvPolynomial σ ℤ)

lemma trivialEquation_size (j : σ) :
    SizeBound 1 (X none - X (some j) : MvPolynomial (Option σ) ℤ) := by
  classical
  let p : MvPolynomial (Option σ) ℤ := X none - X (some j)
  have h : (p.totalDegree : ℝ) ≤ 1 := by
    exact_mod_cast (totalDegree_sub _ _).trans (by simp)
  refine ⟨h, fun d => le_trans (b := 1) ?_ (Real.one_le_exp (sub_nonneg.mpr h))⟩
  rw [coeff_sub, coeff_X, coeff_X]
  split_ifs <;> norm_num

namespace Equations

variable {ι : Type} {idx : σ → ι}

lemma selected_properties (e : Equations idx) (j : σ) :
    Irreducible (e.P (idx j)) ∧ SizeBound 1 (e.P (idx j)) ∧
    e.deg (idx j) = 1 ∧ e.lead (idx j) = 1 ∧ e.res (idx j) = 1 := by
  rw [e.selected]
  refine ⟨trivialEquation_irreducible j, trivialEquation_size j, ?_⟩
  simp [deg, lead, res, univar, e.selected]

variable [Fintype ι] {e : Equations idx} {R : Type} [CommRing R]
variable {A : σ → R} {b : ι → R}

lemma Solves.deg_pos [Nontrivial R] (h : e.Solves A b) (i : ι) : 0 < e.deg i := by
  rw [← h.good.natDegree i]
  by_contra! h0
  have heq := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)
  have hz : (e.poly i A).eval (b i) = 0 := by rw [eval_poly, h.value]
  rw [heq, Polynomial.eval_C] at hz
  exact h.good.poly_ne i (by rw [heq, hz, map_zero])

lemma good_discr_iff (h : ∀ i, 0 < e.deg i) : e.Good A ↔
    ∀ i, IsUnit (aeval A (e.lead i)) ∧ IsUnit (aeval A ((e.univar i).discr)) := by
  rw [good_iff]
  refine forall_congr' fun i => ?_
  rw [res, Polynomial.natDegree_derivative,
    Polynomial.resultant_deriv (Polynomial.natDegree_pos_iff_degree_pos.mp (h i))]
  rw [map_mul, map_mul, map_pow, map_neg, map_one]
  simp [lead, isUnit_one.neg.pow]

end Equations

/-- Reading size via the maximum coefficient norm. -/
lemma max_coeff_norm {P : MvPolynomial σ ℤ} (hne : P ≠ 0) :
    ∃ c : ℝ, IsGreatest (Set.range fun d => ‖P.coeff d‖) c ∧ 1 ≤ c ∧
      (∀ B, CoeffBound B P ↔ Real.log c ≤ B) ∧
      (∀ B, SizeBound B P ↔ P.totalDegree + Real.log c ≤ B) := by
  have hs : P.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using hne)
  obtain ⟨d, hd, hm⟩ := P.support.exists_max_image (fun d => ‖P.coeff d‖) hs
  let c := ‖P.coeff d‖
  have hc : 1 ≤ c := by
    dsimp [c]
    rw [Int.norm_eq_abs]
    exact_mod_cast Int.one_le_abs (mem_support_iff.mp hd)
  have m i : ‖P.coeff i‖ ≤ c := by
    by_cases h : P.coeff i = 0
    · rw [h, norm_zero]; exact le_trans zero_le_one hc
    exact hm i (mem_support_iff.mpr h)
  have coeffs B : CoeffBound B P ↔ Real.log c ≤ B := by
    rw [Real.log_le_iff_le_exp (by linarith : 0 < c)]
    exact ⟨fun h => h d, fun h i => le_trans (m i) h⟩
  refine ⟨c, ⟨⟨d,rfl⟩, ?_⟩, hc, coeffs, ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact m i
  · intro B
    rw [SizeBound, coeffs]
    constructor
    · rintro ⟨-, h⟩
      linarith
    · intro h
      constructor <;> linarith [Real.log_nonneg hc]

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
