module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayCompose
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Exhibit
import OAI.Combinatorics.Langlands.GapSup

/-!
# Slightly changing the prices
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Combinatorics.Langlands

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    {X : C} {ι : Type*} [Fintype ι]

lemma relax_fee (x : Sb X) {a b δ : ℝ} (hδ : 0 ≤ δ) (h : b ≤ a + δ) :
    gap (spend a x) (spend b x) ≤ δ * thick x := by
  refine (gap_anti_right (spend_anti h x) _).trans ?_
  have h' := through_diff (s := x) le_rfl (le_add_of_nonneg_right (a := a) hδ)
  unfold through gap at h'
  rw [inf_eq_right.mpr (spend_le ..), inf_eq_right.mpr (spend_le ..)] at h'
  rw [gap, inf_eq_right.mpr (spend_anti (by linarith) x)]
  linarith

lemma relax_book (x : ι → Sb X) {a b : ι → ℝ} {δ} (hδ : 0 ≤ δ)
    (h : ∀ i, b i ≤ a i + δ) :
    gap (Finset.univ.sup fun i => spend (a i) (x i))
        (Finset.univ.sup fun i => spend (b i) (x i)) ≤ δ * ∑ i, thick (x i) := by
  rw [Finset.mul_sum]
  exact (gap_sup ..).trans (Finset.sum_le_sum fun i _ => relax_fee _ hδ (h i))

variable [SemTensor C] {s : ι → Sb X} {H m tol : ℝ} {l l' u u' : ι → ℝ}


lemma Pays.relax (h : Pays H s m l u tol) (hm : 0 ≤ m) {δ} (hδ : 0 ≤ δ)
    (hl : ∀ i, l' i ≤ l i + δ) (hu : ∀ i, u i ≤ u' i + δ) :
    Pays H s m l' u' (tol + m*δ) := by
  intro B r r'
  refine (mul_le_mul_of_nonneg_left ((gap_triangle ..).trans
    (add_le_add (relax_book r' hδ hu)
      ((gap_triangle ..).trans (add_le_add le_rfl (relax_book r hδ hl))))) hm).trans ?_
  rw [mul_add,mul_add]
  refine (add_le_add le_rfl (add_le_add (h B r r') le_rfl)).trans ?_
  rw [Finset.sum_add_distrib]
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
