module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Data.Finsupp.Lex

/-!
# A Gauss lemma for integral elements

For polynomials `p`, `q` over a field, every product of two coefficients
(one from `p` and one from `q`) is integral over any subring containing the
coefficients of `p*q`.
-/

namespace SAV.Projectivize

open MvPolynomial

variable {σ K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

private lemma coeff_max [LinearOrder σ] (v : Valuation K Γ)
    (p : MvPolynomial σ K) (hp : p ≠ 0) :
    ∃ a, 0 < v (p.coeff a) ∧
      (∀ i, v (p.coeff i) ≤ v (p.coeff a)) ∧
      ∀ i, toLex a < toLex i → v (p.coeff i) < v (p.coeff a) := by
  obtain ⟨a, ha, h⟩ := p.support.exists_max_image
    (fun i => toLex (v (p.coeff i), toLex i)) (support_nonempty.mpr hp)
  have hpos := v.pos_iff.mpr (mem_support_iff.mp ha)
  have h' (i) : v (p.coeff i) < v (p.coeff a) ∨
      v (p.coeff i) = v (p.coeff a) ∧ toLex i ≤ toLex a := by
    by_cases hi : p.coeff i = 0
    · rw [hi, map_zero]; exact .inl hpos
    exact Prod.Lex.toLex_le_toLex.mp (h i (mem_support_iff.mpr hi))
  exact ⟨a, hpos, fun i => (h' i).elim le_of_lt (fun e => e.1.le),
    fun i hi => (h' i).resolve_right (fun e => hi.not_ge e.2)⟩

private lemma coeff_prod_le_one (v : Valuation K Γ)
    (p q : MvPolynomial σ K) (h : ∀ k, v ((p*q).coeff k) ≤ 1) (m n : σ →₀ ℕ) :
    v (p.coeff m * q.coeff n) ≤ 1 := by
  classical
  letI : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  rcases eq_or_ne p 0 with rfl|hp
  · simp
  rcases eq_or_ne q 0 with rfl|hq
  · simp
  obtain ⟨a, ha, ha₁, ha₂⟩ := coeff_max v p hp
  obtain ⟨b, hb, hb₁, hb₂⟩ := coeff_max v q hq
  have lead : v ((p*q).coeff (a+b)) = v (p.coeff a * q.coeff b) := by
    rw [coeff_mul]
    apply v.map_sum_eq_of_lt (j := (a,b)) (by simp)
    rintro ⟨i, j⟩ hij
    simp only [Finset.mem_sdiff, Finset.mem_antidiagonal, Finset.mem_singleton] at hij
    have e : toLex i + toLex j = toLex a + toLex b := congrArg toLex hij.1
    simp only [map_mul]
    rcases lt_trichotomy (toLex a) (toLex i) with hi|hi|hi
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl (hb₁ j))
        (mul_lt_mul_of_pos_right (ha₂ i hi) hb)
    · rw [hi] at e
      exact (hij.2 (Prod.ext (toLex.injective hi.symm)
        (toLex.injective (add_left_cancel e)))).elim
    · have hj : toLex b < toLex j := lt_of_not_ge fun hj =>
        (add_lt_add_of_lt_of_le hi hj).ne e
      exact lt_of_le_of_lt (mul_le_mul' (ha₁ i) le_rfl)
        (mul_lt_mul_of_pos_left (hb₂ j hj) ha)
  specialize h (a+b)
  rw [lead, map_mul] at h
  rw [map_mul]
  exact (mul_le_mul' (ha₁ m) (hb₁ n)).trans h

public lemma coeff_prod_integral (R : Subring K) (p q : MvPolynomial σ K)
    (h : ∀ k, (p*q).coeff k ∈ R) (m n : σ →₀ ℕ) :
    IsIntegral R (p.coeff m * q.coeff n) := by
  change _ ∈ (integralClosure R K).toSubring
  have e := iInf_valuationSubring_superset (s := (R : Set K))
  rw [Subring.closure_eq] at e
  rw [← e, Subring.mem_iInf]
  rintro ⟨V, hV⟩
  exact (V.valuation_le_one_iff _).mp (coeff_prod_le_one _ p q
    (fun k => (V.valuation_le_one_iff _).mpr (hV (h k))) m n)

end SAV.Projectivize
