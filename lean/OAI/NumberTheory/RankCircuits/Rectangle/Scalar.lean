/- Changed for OAI.NumberTheory.EllipticRank: station refactoring. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Tariff

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Params
open Classical
variable (z : Params)

@[simp] theorem scalar_one : z.scalar 1 = 1 := by standardize; rw [one_smul]
@[simp] theorem scalar_zero : z.scalar 0 = 0 := by standardize; rw [zero_smul]
theorem scalar_add (x y) : z.scalar (x+y) = z.scalar x + z.scalar y := by standardize; rw [add_smul]
theorem scalar_neg (x) : z.scalar (-x) = -(z.scalar x) := by standardize; rw [neg_smul]

theorem scalar_mul (x y) : z.scalar (x*y) = z.scalar x * z.scalar y := by
  have f := z.finite
  standardize with f
  let := @Fintype.ofFinite _ f
  rw [smul_mul_assoc, one_mul, smul_smul]

theorem scalar_mul_matrix (x A) : z.scalar x * A = x • A := by
  have f := z.finite
  standardize with f
  let := @Fintype.ofFinite _ f
  rw [smul_mul_assoc, one_mul]

theorem matrix_mul_scalar (A x) : A * z.scalar x = x • A := by
  have f := z.finite
  standardize with f
  let := @Fintype.ofFinite _ f
  rw [Matrix.mul_smul, mul_one]

theorem scalar_comm (x A) : z.scalar x * A = A * z.scalar x := by
  rw [scalar_mul_matrix, matrix_mul_scalar]

theorem full_scalar {x} (h : x ≠ 0) : z.Full (z.scalar x) := by
  have f := z.finite
  standardize with f h
  let := @Fintype.ofFinite _ f
  intro a b hab
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hab
  exact smul_right_injective _ h hab

theorem vert_scalar_mul (x A) : z.vert (z.scalar x) * A = x • A := by
  have f := z.finite
  standardize with f
  let := @Fintype.ofFinite _ f
  funext σ
  simp

theorem scalar_commB (x A) : z.vert (z.scalar x) * A = A * z.vert (z.scalar x) := by
  rw [vert_scalar_mul]
  have f := z.finite
  standardize with f
  let := @Fintype.ofFinite _ f
  funext σ
  simp

@[simp] theorem ok_scalar_iff (x) : z.OK (z.scalar x) ↔ NF.Whole x := by
  refine ⟨?_, z.ok_scalar⟩
  have i := z.nonempty
  standardize with i
  obtain ⟨j⟩ := i
  intro h; simpa using h j j

theorem ht_scalar_eq (x) : z.ht (z.scalar x) = NF.home x / z.n := by
  refine le_antisymm (z.ht_scalar x) ?_
  have i := z.nonempty; have f := z.finite
  standardize with i f
  obtain ⟨j⟩ := i
  let := @Fintype.ofFinite _ f
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [house_le]
  refine ⟨rowHt_nonneg _, fun σ => ?_⟩
  apply le_trans _ (le_rowHt _ σ j)
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ h; simp [Ne.symm h]
  · simp

theorem clearB (A) :
    ∃ b : z.k.K, b ≠ 0 ∧ NF.Whole b ∧ z.OkB (b • A) ∧
      NF.home b / z.n ≤ z.priceB A + 1/z.n ∧
      z.htB (b • A) ≤ z.priceB A + 1/z.n := by
  have f := z.finite
  standardize with f
  let := f
  obtain ⟨b, hb⟩ := commonPrice_exists (lt_add_one (commonPrice A))
  refine ⟨b,(hb 1).ne,(hb 1).whole,fun i => (hb i).integral,?_,?_⟩
  · rw [← add_div]
    exact div_le_div_of_nonneg_right (hb 1).house (by positivity)
  · rw [← add_div]
    exact div_le_div_of_nonneg_right (ciSup_le (fun i => (hb i).row)) (by positivity)

theorem clear (A) :
    ∃ b : z.k.K, b ≠ 0 ∧ NF.Whole b ∧ z.OK (b • A) ∧
      NF.home b / z.n ≤ z.price A + 1/z.n ∧
      z.ht (b • A) ≤ z.price A + 1/z.n := by
  have hv (b : z.k.K) : b • z.vert A = z.vert (b • A) := by standardize; rfl
  simpa only [hv, priceB_vert, okB_vert, htB_vert] using z.clearB (z.vert A)

theorem clear_scalar (x) :
    ∃ b : z.k.K, b ≠ 0 ∧ NF.Whole b ∧ NF.Whole (b*x) ∧
      NF.home b / z.n ≤ z.price (z.scalar x) + 1/z.n ∧
      NF.home (b*x) / z.n ≤ z.price (z.scalar x) + 1/z.n := by
  have h (b) : b • z.scalar x = z.scalar (b*x) := by rw [scalar_mul, scalar_mul_matrix]
  simpa only [h, ok_scalar_iff, ht_scalar_eq] using z.clear (z.scalar x)

@[trop_trigger NF.home] theorem home_nonneg {k : NF} (x : k.K) : 0 ≤ NF.home x := by
  standardize; exact house_nonneg _

end Params
end OAI.NumberTheory.RankCircuits.Square
