module
public import OAI.NumberTheory.RankCircuits.Marker.Plumb

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Igneous
open NSA Growth Matrix

@[internal] def pad (x : Marker ⟶ᵢ ℝˢ) : Col ⟶ᵢ ℝˢ := ★(Sum.elim x 0)

@[simp] theorem pad_mark (x i) : pad x (markCol i) = x i := by standardize; rfl

@[simp] theorem pad_bit (x i) : pad x (bitCol i) = 0 := by standardize; rfl

@[simp] theorem pad_add (x y) : pad (x+y) = pad x + pad y := by
  standardize
  funext i; cases i <;> simp

@[simp] theorem pad_smul (a : ℝˢ) (x) : pad (a • x) = a • pad x := by
  standardize
  funext i; cases i <;> simp

@[simp] theorem pad_single (i s) : pad (hsingle i s) = hsingle (markCol i) s := by
  standardize
  funext j; cases j <;> simp [Pi.single_apply]

@[simp] theorem hvnorm_pad (x) : hvnorm (pad x) = hvnorm x := by
  have h : hdot (pad x) (pad x) = hdot x x := by
    standardize; simp [dotProduct,Fintype.sum_sum_type]
  exact sq_eq_sq₀ (hvnorm_nonneg _) (hvnorm_nonneg _) |>.mp (by simpa [hvnorm_sq])

@[simp] theorem wide_pad (u x) :
    hmvec (hm (wide u)) (pad x) = pad (hmvec (hm u) x) := by
  standardize
  rw [panels_val,fromBlocks_mulVec]
  simp

@[simp] theorem wide_trans_pad (u x) :
    hmvec (htrans (hm (wide u))) (pad x) = pad (hmvec (htrans (hm u)) x) := by
  standardize
  rw [panels_val,fromBlocks_transpose,fromBlocks_mulVec]
  simp

theorem wide_trans_bit (u b s) :
    hmvec (htrans (hm (wide u))) (hsingle (bitCol b) s) = hsingle (bitCol b) s := by
  standardize
  rw [panels_val, mulVec_single]
  funext i; cases i <;> simp [Pi.single_apply, Matrix.one_apply, eq_comm]

end Igneous
end OAI.NumberTheory.RankCircuits
