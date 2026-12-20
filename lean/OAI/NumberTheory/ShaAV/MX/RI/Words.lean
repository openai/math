module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Words for monomials

We use the redundant indexing by words rather than multiindices for
homogeneous forms. It suits the coefficient bound in the right inverse:
a product corresponds to concatenation, requiring **no sum** in the
expression for each coefficient.
-/

public section

namespace SAV.MX

open MvPolynomial

variable {ι R : Type*} [CommSemiring R] {n : ℕ}

/-- Associate some word to a monomial. -/
lemma exists_word (R : Type*) [CommSemiring R] {d : ι →₀ ℕ} (hd : d.degree = n) :
    ∃ w : Fin n → ι, monomial d (1 : R) = ∏ i, X (w i) := by
  classical
  let e : Fin n ≃ (Σ j : d.support, Fin (d j)) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_sigma]
      simp only [Fintype.card_fin, Finset.sum_coe_sort]
      simpa [Finsupp.degree_apply] using hd.symm)
  refine ⟨fun i ↦ (e i).1, ?_⟩
  rw [monomial_eq, map_one, one_mul]
  symm
  refine (e.prod_comp (fun j ↦ X (j.1 : ι))).trans ?_
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Finset.prod_coe_sort d.support (fun j ↦ X j ^ d j)

/-- Write a homogeneous polynomial using words, without cost in the coefficients. -/
lemma exists_words [Fintype ι] {f : MvPolynomial ι R}
    (P : R → Prop) (h0 : P 0) (h : f.IsHomogeneous n) (hc : ∀ d, P (f.coeff d)) :
    ∃ c : (Fin n → ι) → R, (∀ w, P (c w)) ∧ f = ∑ w, c w • ∏ i, X (w i) := by
  classical
  cases subsingleton_or_nontrivial R
  · exact ⟨fun _ ↦ 0, fun _ ↦ h0, Subsingleton.elim _ _⟩
  have hd (d : f.support) : Finsupp.degree d.1 = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact h (mem_support_iff.mp d.2)
  choose W hW using fun d ↦ exists_word R (hd d)
  have hi : Function.Injective W := by
    intro d d' h
    refine Subtype.ext (monomial_left_injective (one_ne_zero (α := R)) ?_)
    dsimp only
    rw [hW, hW, h]
  let c := Function.extend W (fun d ↦ f.coeff d) (fun _ ↦ 0)
  have cW (d) : c (W d) = f.coeff d := hi.extend_apply _ _ _
  have cz w (hw : w ∉ Set.range W) : c w = 0 := Function.extend_apply' _ _ _ hw
  refine ⟨c, fun w ↦ ?_, f.as_sum.trans ?_⟩
  · by_cases hw : w ∈ Set.range W
    · obtain ⟨d, rfl⟩ := hw
      rw [cW]; exact hc _
    · rw [cz w hw]; exact h0
  · rw [← Finset.sum_coe_sort]
    refine Fintype.sum_of_injective W hi _ _ (fun w hw ↦ ?_) (fun d ↦ ?_)
    · rw [cz w hw, zero_smul]
    · rw [cW, ← hW, ← map_smul, smul_eq_mul, mul_one]

end SAV.MX
