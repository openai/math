module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Realizing elementary symmetric values
-/

public section

open Finset Polynomial

namespace OAI.NumberTheory.Langlands.Satake

open scoped NNReal

lemma exists_esymm (n : ℕ) (c : ℕ → ℂ) (h : c 0 = 1) {B : ℝ}
    (hb : ∀ k ≤ n, ‖c k‖ ≤ B) :
    ∃ A : Multiset ℂ, A.card = n ∧ (∀ k ≤ n, A.esymm k = c k) ∧
      (∀ z ∈ A, ‖z‖ ≤ B + 1) := by
  let p : ℂ[X] := ∑ i ∈ range (n+1), monomial i ((-1) ^ (n-i) * c (n-i))
  have hc (k) : p.coeff k = if k ≤ n then (-1) ^ (n-k) * c (n-k) else 0 := by
    simp [p, coeff_monomial]
  have ht : p.coeff n = 1 := by simp [hc, h]
  have hd : p.natDegree = n := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [ht]; exact one_ne_zero)
    exact natDegree_le_iff_coeff_eq_zero.mpr fun k hk => (hc _).trans (ite_eq_right hk.not_ge)
  have hm : p.Monic := by rw [Monic, leadingCoeff, hd, ht]
  have hs := IsAlgClosed.splits p
  refine ⟨p.roots, hs.natDegree_eq_card_roots.symm.trans hd, ?_, ?_⟩
  · intro k hk
    have he := (coeff_eq_esymm_roots_of_splits hs (show n-k ≤ _ by omega)).symm
    rw [hm.leadingCoeff, one_mul, hd, hc, ite_eq_left (Nat.sub_le ..), Nat.sub_sub_self hk] at he
    exact mul_left_cancel₀ (by simp) he
  · intro z hz
    let b : ℝ≥0 := ⟨B,(norm_nonneg _).trans (hb n le_rfl)⟩
    change ‖z‖₊ ≤ b + 1
    refine (((mem_roots hm.ne_zero).mp hz).norm_lt_cauchyBound hm.ne_zero).le.trans ?_
    rw [cauchyBound, hm.leadingCoeff, nnnorm_one, div_one, hd]
    refine add_le_add_left (Finset.sup_le ?_) _
    intro k hk
    rw [hc, ite_eq_left (mem_range.mp hk).le]
    simp
    exact hb _ (Nat.sub_le ..)

end OAI.NumberTheory.Langlands.Satake
