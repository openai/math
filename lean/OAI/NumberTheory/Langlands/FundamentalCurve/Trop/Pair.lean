module

public import OAI.NumberTheory.Langlands.FundamentalCurve.TropBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Normal

/-!
# Pencil bounds
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Trop

open WithZero

variable (k : Type) {R : Type} [Field k] [CommRing R] [Algebra k R]

lemma pair_add_le_sup (x y : R) :
    pair k (x + y) ≤ pair k x ⊔ pair k y := by
  refine le_of_exp fun t => ?_
  rw [exp_eval_pair, eval_sup, exp_sup, exp_eval_pair, exp_eval_pair]
  exact sup_le (le_sup_left.trans le_sup_left)
    ((t.val.map_add _ _).trans (sup_le_sup le_sup_right le_sup_right))

lemma pair_add_le (x y : R) :
    pair k (x + y) ≤ pair k x + pair k y :=
  (pair_add_le_sup _ _ _).trans (sup_le (le_add_of_nonneg_right (pair_nonneg _ _))
    (le_add_of_nonneg_left (pair_nonneg _ _)))

lemma pair_mul_le (x y : R) :
    pair k (x * y) ≤ pair k x + pair k y := by
  refine le_of_exp fun t => ?_
  rw [map_add, exp_add, exp_eval_pair, exp_eval_pair, exp_eval_pair, map_mul]
  exact sup_le (one_le_mul_of_one_le_of_one_le le_sup_left le_sup_left)
    (mul_le_mul' le_sup_right le_sup_right)

lemma pair_pow (x : R) (n : ℕ) :
    pair k (x ^ n) = n • pair k x := by
  refine ext_exp fun t => ?_
  rw [exp_eval_pair, map_pow, map_nsmul, exp_nsmul, exp_eval_pair]
  rcases le_total 1 (t.val x) with h | h
  · rw [sup_eq_right.mpr (one_le_pow_of_one_le' h _), sup_eq_right.mpr h]
  · rw [sup_eq_left.mpr h, one_pow]
    exact sup_eq_left.mpr (pow_le_one' h _)

@[simp] lemma pair_neg (x : R) : pair k (-x) = pair k x := by
  refine ext_exp fun t => ?_
  rw [exp_eval_pair, exp_eval_pair, t.val.map_neg]

lemma pair_add_algebraMap (x : R) (c : k) :
    pair k (x + algebraMap k R c) = pair k x := by
  apply le_antisymm
  · simpa using pair_add_le k x (algebraMap k R c)
  · simpa using pair_add_le k (x + algebraMap k R c) (-(algebraMap k R c))

lemma abs_prin (u : Rˣ) :
    |prin k u| = pair k (u : R) + pair k (↑u⁻¹ : R) := by
  rw [pair_unit, pair_unit, prin_inv, sup_add, zero_add, add_sup, add_zero, add_neg_cancel]
  rw [sup_comm 0, sup_sup_sup_comm, sup_idem, sup_comm (-_)]
  exact (sup_of_le_left (abs_nonneg (prin k u))).symm

lemma of_tuple_le {ι : Type*} [Finite ι] {v : ι → R} {h} {D : Trop k R}
    (hD : ∀ i, pair k (v i) ≤ D) :
    of_tuple k v h ≤ D := by
  let := Fintype.ofFinite ι
  refine le_of_exp fun t => ?_
  rw [exp_eval_of_tuple]
  refine Finset.sup_le fun i _ => le_trans ?_
    (exp_le_exp.mpr (le_iff.mp (hD i) t))
  rw [exp_eval_pair]
  exact le_sup_right

lemma of_tuple_le_sum {ι : Type*} [Fintype ι] (v : ι → R) (h) :
    of_tuple k v h ≤ ∑ i, pair k (v i) :=
  of_tuple_le k fun i => Finset.single_le_sum (f := fun j => pair k (v j))
    (fun _ _ => pair_nonneg _ _) (Finset.mem_univ i)

variable {k}

private lemma complement (Y : System k R) : ∃ Z, 1 ≤ Z * Y := by
  obtain ⟨n, u, hu⟩ := Y.exists_fin
  have h : (1 : R) ∈ Ideal.span (Set.range u) := by rw [Y.span_full hu]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp h
  simp only [smul_eq_mul] at hc
  have hc' : Ideal.span (Set.range c) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hc]
    exact Submodule.sum_mem _ fun i _ => Ideal.mul_mem_right _ _
      (Ideal.subset_span (Set.mem_range_self i))
  refine ⟨System.of_tuple k c hc', ?_⟩
  rw [System.one_le, System.sub_mul, System.sub_of_tuple, ← hu, ← hc]
  exact Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul
    (Submodule.subset_span (Set.mem_range_self i)) (Submodule.subset_span (Set.mem_range_self i))

lemma exists_abs_le_sum_pair (D : Trop k R) :
    ∃ (n : ℕ) (u : Fin n → R), |D| ≤ ∑ i, pair k (u i) := by
  obtain ⟨d, hd, X, Y, e⟩ := exists_scaled |D|
  obtain ⟨Z, hZ⟩ := complement Y
  obtain ⟨n, u, hu⟩ := (Z * X).exists_fin
  have huv : Z * X = System.of_tuple k u ((Z * X).span_full hu) :=
    System.sub_injective hu.symm
  refine ⟨n, u, ?_⟩
  calc
    |D| ≤ d • |D| := by
      simpa using nsmul_le_nsmul_left (abs_nonneg D) (show 1 ≤ d from hd)
    _ ≤ (Z * X).term := by
      rw [e, System.term_mul, sub_le_iff_le_add, add_right_comm, ← System.term_mul]
      exact le_add_of_nonneg_left (by simpa using System.term_mono hZ)
    _ ≤ _ := by rw [huv, System.term_of_tuple]; exact of_tuple_le_sum ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Trop
