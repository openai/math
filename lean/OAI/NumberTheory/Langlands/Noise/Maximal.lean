module

public import OAI.NumberTheory.Langlands.FinLaw.TV

/-!
# Maximal coupling
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise

open FinLaw

variable {α : Type*}

/-- Joint law from a nonnegative matrix with given row and column sums. -/
lemma joint_of_table [Fintype α] {β : Type*} [Fintype β] (p : FinLaw α) (q : FinLaw β)
    (m : α → β → ℝ) (hn : ∀ x y, 0 ≤ m x y) (hr : ∀ x, ∑ y, m x y = p x)
    (hc : ∀ y, ∑ x, m x y = q y) :
    ∃ r : FinLaw (α × β), r.map Prod.fst = p ∧ r.map Prod.snd = q ∧
      ∀ x y, r (x,y) = m x y := by
  have h : ∑ z : α × β, m z.1 z.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [hr, sum_one_univ]
  refine ⟨ofFintype _ (fun _ => hn _ _) h, ext_expect fun f => ?_,
    ext_expect fun f => ?_, fun _ _ => rfl⟩
  · rw [expect_map, expect_univ, Fintype.sum_prod_type, expect_univ]
    simp only [ofFintype_apply, ← Finset.sum_mul, hr]
  · rw [expect_map, expect_univ, Fintype.sum_prod_type_right, expect_univ]
    simp only [ofFintype_apply, ← Finset.sum_mul, hc]

/-- A coupling with disagreement equal to total variation. -/
lemma maximalCoupling [Finite α] (p q : FinLaw α) :
    ∃ r : FinLaw (α × α), r.map Prod.fst = p ∧ r.map Prod.snd = q ∧
      r.prob {z | z.1 ≠ z.2} = p.tv q := by
  classical
  let := Fintype.ofFinite α
  by_cases h : p = q
  · subst q
    exact ⟨p.map (fun x => (x,x)), by simp [map_map], by simp [map_map],
      by simp [prob_map]⟩
  have hne : p.tv q ≠ 0 := dist_ne_zero.mpr h
  let u x := max (p x - q x) 0
  let v x := max (q x - p x) 0
  have hu : ∑ x, u x = p.tv q := (tv_of_subset p q (Finset.subset_univ _)).symm
  have hv : ∑ x, v x = p.tv q := by rw [tv_comm, tv_of_subset q p (Finset.subset_univ _)]
  let a x y := u x * v y * (p.tv q)⁻¹
  have ha x y : 0 ≤ a x y :=
    mul_nonneg (mul_nonneg (le_max_right ..) (le_max_right ..))
      (inv_nonneg.mpr (tv_nonneg ..))
  have har x : ∑ y, a x y = u x := by
    unfold a
    rw [← Finset.sum_mul, ← Finset.mul_sum, hv, mul_inv_cancel_right₀ hne]
  have hac y : ∑ x, a x y = v y := by
    unfold a
    rw [← Finset.sum_mul, ← Finset.sum_mul, hu, mul_comm _ (v y), mul_inv_cancel_right₀ hne]
  have idn (b c : ℝ) : min b c + max (b-c) 0 = b := by
    rcases le_total b c with h|h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), add_sub_cancel]
  let m x y := (if x = y then min (p x) (q y) else 0) + a x y
  have hn x y : 0 ≤ m x y :=
    add_nonneg (by
      split
      · exact le_min (p.nonneg _) (q.nonneg _)
      · exact le_rfl) (ha x y)
  have hr x : ∑ y, m x y = p x := by
    unfold m
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), har]
    exact idn _ _
  have hc y : ∑ x, m x y = q y := by
    unfold m
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), hac, min_comm]
    exact idn _ _
  obtain ⟨r,hp,hq,hm⟩ := joint_of_table p q m hn hr hc
  have lower := r.tv_map_map_le Prod.fst Prod.snd
  rw [hp, hq] at lower
  refine ⟨r,hp,hq, le_antisymm ?_ lower⟩
  rw [prob_eq_expect, expect_univ, Fintype.sum_prod_type, ← hu]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← har]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [hm]
  simp only [Set.mem_ofPred]
  split
  · rename_i hxy
    simp [m, hxy]
  · rw [mul_zero]
    exact ha x y

end OAI.NumberTheory.Langlands.Noise
