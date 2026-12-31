module

public import OAI.NumberTheory.Langlands.MGL.LocalDefs
public import OAI.NumberTheory.Langlands.MGL.MatrixGroupBasic

import OAI.NumberTheory.Langlands.LocalIwasawa
import OAI.NumberTheory.Langlands.MGL.LastRow

/-!
# Row size in local fields

Row norm, self-duality, last-row orbit, Hadamard determinant inequality.
The norm is Euclidean at archimedean places, and the sup norm elsewhere.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.MGL

open Matrix

variable {n : ℕ} {K : Type} [NontriviallyNormedField K]

lemma rowSize_nonneg (x : Fin n → K) : 0 ≤ rowSize x := by
  unfold rowSize; split
  · exact Real.sqrt_nonneg _
  · exact norm_nonneg _

@[simp] lemma rowSize_zero : rowSize (0 : Fin n → K) = 0 := by simp [rowSize]

lemma norm_pi_le_rowSize (x : Fin n → K) : ‖x‖ ≤ rowSize x :=
  (pi_norm_le_iff_of_nonneg (rowSize_nonneg _)).mpr (norm_le_rowSize x)

lemma rowSize_pos {x : Fin n → K} (hx : x ≠ 0) : 0 < rowSize x :=
  (norm_pos_iff.mpr hx).trans_le (norm_pi_le_rowSize _)

@[simp] lemma rowSize_eq_zero {x : Fin n → K} : rowSize x = 0 ↔ x = 0 :=
  ⟨fun h => by_contra fun hx => (rowSize_pos hx).ne' h, fun h => h ▸ rowSize_zero⟩

lemma rowSize_smul (a : K) (x : Fin n → K) :
    rowSize (a • x) = ‖a‖ * rowSize x := by
  unfold rowSize; split
  · simp only [Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  · exact norm_smul a x

lemma rowSize_le_of_coord {x y : Fin n → K} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, ‖x i‖ ≤ c * ‖y i‖) :
    rowSize x ≤ c * rowSize y := by
  unfold rowSize; split
  · rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
      (pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans (mul_pow ..).le)
  · exact (pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg _))).mpr fun i =>
      (h i).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) hc)

lemma rowSize_eLast (hn : n ≠ 0) : rowSize (eLast n K) = 1 := by
  cases n with
  | zero => contradiction
  | succ n => simp [eLast_succ]

lemma rowSize_lastRow_le_one (k : maxK n K) : rowSize (lastRow k.val) ≤ 1 := by
  rw [lastRow, mem_maxK.mp k.prop]
  by_cases hn : n = 0
  · subst n; rw [Subsingleton.elim (eLast 0 K) 0, rowSize_zero]; exact zero_le_one
  · rw [rowSize_eLast hn]

variable [LocalFld K]

/-- Every vector is proportional to a last row of a standard compact element. -/
lemma exists_smul_lastRow (x : Fin n → K) :
    ∃ (k : maxK n K) (a : K), x = a • lastRow k.val ∧ rowSize x = ‖a‖ := by
  by_cases hx : x = 0
  · exact ⟨1, 0, by simp [hx], by simp [hx]⟩
  cases n with
  | zero => exact (hx (Subsingleton.elim _ _)).elim
  | succ n =>
    obtain ⟨g, rfl⟩ := exists_lastRow hx
    obtain ⟨b, k, rfl⟩ := iwasawa_borel g
    let a := b.val.val (Fin.last n) (Fin.last n)
    have e : lastRow b.val = a • eLast (n+1) K := by
      funext j
      rw [lastRow_apply, Pi.smul_apply, smul_eq_mul, eLast_succ]
      rcases (Fin.le_last j).eq_or_lt with rfl | hj
      · rw [Pi.single_eq_same, mul_one]
      · rw [mem_borel.mp b.prop hj, Pi.single_eq_of_ne hj.ne, mul_zero]
    rw [lastRow_mul, e, smul_vecMul, rowSize_smul, mem_maxK.mp k.prop,
      rowSize_eLast (Nat.succ_ne_zero _), mul_one]
    exact ⟨k, a, rfl, rfl⟩

lemma norm_dotProduct_le (x y : Fin n → K) :
    ‖x ⬝ᵥ y‖ ≤ rowSize x * rowSize y := by
  obtain ⟨k, a, e, ha⟩ := exists_smul_lastRow x
  rw [ha, e, smul_dotProduct, norm_smul, lastRow, ← dotProduct_mulVec, ← vecMul_transpose]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hy : rowSize (y ᵥ* k.val.valᵀ) = rowSize y :=
    mem_maxK.mp (transpose_mem_maxK k.prop) _
  rw [← hy]
  cases n with
  | zero =>
    rw [Subsingleton.elim (eLast 0 K) 0, zero_dotProduct, norm_zero]
    exact rowSize_nonneg _
  | succ n =>
    rw [eLast_succ, single_dotProduct, one_mul]
    exact norm_le_rowSize ..

lemma exists_rowSize_eq_norm_dotProduct (x : Fin n → K) :
    ∃ y, rowSize y ≤ 1 ∧ rowSize x = ‖x ⬝ᵥ y‖ := by
  by_cases hx : n = 0
  · subst n
    rw [Subsingleton.elim x 0]
    exact ⟨0, rowSize_zero.trans_le zero_le_one, by simp⟩
  obtain ⟨k, a, e, ha⟩ := exists_smul_lastRow x
  refine ⟨k.val⁻¹.val *ᵥ eLast n K, ?_, ?_⟩
  · rw [← vecMul_transpose]
    exact rowSize_lastRow_le_one
      ⟨_, transpose_mem_maxK ((maxK _ _).inv_mem k.prop)⟩
  rw [ha, e, smul_dotProduct, dotProduct_mulVec, ← lastRow_mul, mul_inv_cancel, lastRow_one]
  cases n with
  | zero => contradiction
  | succ n => simp [eLast_succ]

lemma rowSize_add_le (x y : Fin n → K) : rowSize (x + y) ≤ rowSize x + rowSize y := by
  obtain ⟨z, hz, e⟩ := exists_rowSize_eq_norm_dotProduct (x + y)
  rw [e, add_dotProduct]
  refine (norm_add_le ..).trans ?_
  apply add_le_add <;>
    exact (norm_dotProduct_le ..).trans (mul_le_of_le_one_right (rowSize_nonneg _) hz)

lemma rowSize_sum_le {ι : Type*} (s : Finset ι) (x : ι → Fin n → K) :
    rowSize (∑ i ∈ s, x i) ≤ ∑ i ∈ s, rowSize (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (rowSize_add_le ..).trans (add_le_add le_rfl ih)

/-- Hadamard inequality. -/
lemma norm_det_le_prod_rowSize (A : Matrix (Fin n) (Fin n) K) :
    ‖A.det‖ ≤ ∏ i, rowSize (A i) := by
  by_cases h : A.det = 0
  · rw [h, norm_zero]; exact Finset.prod_nonneg fun _ _ => rowSize_nonneg _
  obtain ⟨g, rfl⟩ : IsUnit A := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h)
  obtain ⟨b, k, rfl⟩ := iwasawa_borel g
  rw [Units.val_mul, det_mul, norm_mul, norm_det_of_mem_maxK k.prop, mul_one,
    det_of_isUpperTriangular (mem_borel.mp b.prop), norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  change _ ≤ rowSize ((b.val.val i) ᵥ* k.val.val)
  rw [mem_maxK.mp k.prop]
  exact norm_le_rowSize ..

end OAI.NumberTheory.Langlands.MGL
