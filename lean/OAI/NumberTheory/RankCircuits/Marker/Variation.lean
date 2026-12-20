module
public import OAI.NumberTheory.RankCircuits.Marker.Score

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Igneous
open NSA Growth

@[internal] def variation (x : ScoreVec) : ℝˢ := ★(∑ i, |x i|)

@[simp] theorem variation_zero : variation 0 = 0 := by standardize; simp
@[simp] theorem variation_neg (x) : variation (-x) = variation x := by standardize; simp

theorem variation_single (i z) : variation (hsingle i z) = |z| := by
  standardize
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  simp

theorem variation_add (x y) : variation (x+y) ≤ variation x + variation y := by
  standardize
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => abs_add_le ..)

theorem variation_sub (x y) : variation (x-y) ≤ variation x + variation y := by
  rw [sub_eq_add_neg]
  exact (variation_add ..).trans_eq (by rw [variation_neg])

@[scoped trop_trigger variation]
theorem variation_nonneg (x) : 0 ≤ variation x := by standardize; exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem entry_le_variation (x) (i : Marker) : |x i| ≤ variation x := by
  standardize; exact Finset.single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem hvnorm_le_mass (x : ScoreVec) {c} (h : ∀ i, |x i| ≤ c) :
    hvnorm x ^ 2 ≤ variation x * c := by
  rw [hvnorm_sq]
  standardize with h
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  calc x i * x i
    _ = |x i| * |x i| := (abs_mul_abs_self _).symm
    _ ≤ |x i| * c := mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem hvnorm_le_variation (x : ScoreVec) : hvnorm x ≤ variation x :=
  le_of_sq_le_sq (by rw [sq (variation x)]; exact hvnorm_le_mass x (entry_le_variation _))
    (variation_nonneg _)

theorem variation_le (x : ScoreVec) {c} (h : ∀ i, |x i| ≤ c) :
    variation x ≤ voice x * c := by
  standardize with h
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => x i ≠ 0)]
  refine add_le_of_le_of_nonpos ?_ ?_
  · exact (Finset.sum_le_sum (fun i _ => h i.val)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card])
  apply Finset.sum_nonpos
  intro i _
  rw [not_ne_iff.mp i.property, abs_zero]

theorem ScoreOK.norm {k a x} (h : ScoreOK k a x) :
    hvnorm x ^ 2 ≤ voice x * noteCap ^ 2 := by
  rw [sq noteCap,← mul_assoc]
  exact (hvnorm_le_mass x h.2.2.2).trans (mul_le_mul_of_nonneg_right
    (variation_le x h.2.2.2) (by trop))

end Igneous
end OAI.NumberTheory.RankCircuits
