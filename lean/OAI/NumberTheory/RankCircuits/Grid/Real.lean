module

public import OAI.NumberTheory.RankCircuits.Grid.GL
public import OAI.NumberTheory.RankCircuits.Grid.Norm
public import OAI.NumberTheory.RankCircuits.NSA.Real
public import OAI.NumberTheory.RankCircuits.Frames.Cast

/-!
# Real matrix operations internally
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
open Matrix

universe u v w

variable {I J K : Obj}

@[internal] def hzv (x : I ⟶ᵢ ℤˢ) : I ⟶ᵢ ℝˢ := ★(Frames.zv x)
@[internal] def hzm (A : HMatrix I J ℤ) : HMatrix I J ℝ := ★(Frames.zm A)

section Cast

@[simp] theorem hzv_apply (x : I ⟶ᵢ ℤˢ) (i : I) : hzv x i = (x i : ℝˢ) := by
  standardize; rfl
@[simp] theorem hzm_apply (A : HMatrix I J ℤ) (i : I) (j : J) :
    hzm A i j = (A i j : ℝˢ) := by standardize; rfl

@[simp] theorem hzv_zero : hzv (0 : I ⟶ᵢ ℤˢ) = 0 := by standardize; simp
@[simp] theorem hzv_add (x y : I ⟶ᵢ ℤˢ) : hzv (x+y) = hzv x + hzv y := by standardize; simp
@[simp] theorem hzv_sub (x y : I ⟶ᵢ ℤˢ) : hzv (x-y) = hzv x - hzv y := by standardize; simp
@[simp] theorem hzv_smul (x : I ⟶ᵢ ℤˢ) (k : ℤˢ) : hzv (k • x) = (k:ℝˢ) • hzv x := by
  standardize; exact Frames.zv_zsmul ..

theorem hzv_hmvec [HIdx J] (A : HMatrix I J ℤ) (x : J ⟶ᵢ ℤˢ) :
    hzv (hmvec A x) = hmvec (hzm A) (hzv x) := by standardize; exact Frames.zv_mulVec ..

theorem hzm_mul [HIdx J] (A : HMatrix I J ℤ) (B : HMatrix J K ℤ) :
    hzm (A*B) = hzm A * hzm B := by
  standardize; ext; simp [Matrix.mul_apply]

variable [HIdx I]
@[internal] def hzg (g : HGL I ℤ) : HGL I ℝ := ★ᵢ[I](Frames.zg g)

theorem hm_hzg (g : HGL I ℤ) : hm (hzg g) = hzm (hm g) := by standardize; rfl
theorem hzg_mul (g k : HGL I ℤ) : hzg (g*k) = hzg g * hzg k := by standardize; simp
@[simp] theorem hzg_inv (g : HGL I ℤ) : hzg g⁻¹ = (hzg g)⁻¹ := by standardize; simp

end Cast

variable [HIdx I] [HIdx J] [HIdx K]
open scoped Matrix.Norms.Frobenius

/-- Frobenius norm. -/
@[internal] def hfrob (A : HMatrix I J ℝ) : ℝˢ := ★ᵢ[I,J](‖A‖)

/-- Euclidean norm on vectors. -/
@[internal] def hvnorm (x : I ⟶ᵢ ℝˢ) : ℝˢ := ★ᵢ[I](Grid.vnorm x)

theorem hfrob_nonneg (A : HMatrix I J ℝ) : 0 ≤ hfrob A := by standardize; exact norm_nonneg _
theorem hvnorm_nonneg (x : I ⟶ᵢ ℝˢ) : 0 ≤ hvnorm x := by
  standardize; exact Grid.vnorm_nonneg _

@[simp] theorem hfrob_zero : hfrob (0 : HMatrix I J ℝ) = 0 := by standardize; simp

@[simp] theorem hvnorm_zero : hvnorm (0 : I ⟶ᵢ ℝˢ) = 0 := by
  standardize; simp [Grid.vnorm]
@[simp] theorem hfrob_neg (A : HMatrix I J ℝ) : hfrob (-A) = hfrob A := by standardize; simp
@[simp] theorem hvnorm_neg (x : I ⟶ᵢ ℝˢ) : hvnorm (-x) = hvnorm x := by
  standardize; exact Grid.vnorm_neg _
@[simp] theorem hfrob_htrans (A : HMatrix I J ℝ) : hfrob (htrans A) = hfrob A := by
  standardize; exact frobenius_norm_transpose _

theorem hfrob_add (A B : HMatrix I J ℝ) : hfrob (A+B) ≤ hfrob A + hfrob B := by
  standardize; exact norm_add_le ..
theorem hvnorm_add (x y : I ⟶ᵢ ℝˢ) : hvnorm (x+y) ≤ hvnorm x + hvnorm y := by
  standardize; exact Grid.vnorm_add ..

theorem hfrob_smul (a : ℝˢ) (A : HMatrix I J ℝ) :
    hfrob (a • A) = |a| * hfrob A := by standardize; exact norm_smul ..
theorem hvnorm_smul (a : ℝˢ) (x : I ⟶ᵢ ℝˢ) :
    hvnorm (a • x) = |a| * hvnorm x := by standardize; exact Grid.vnorm_smul ..

theorem hfrob_mul (A : HMatrix I J ℝ) (B : HMatrix J K ℝ) :
    hfrob (A*B) ≤ hfrob A * hfrob B := by standardize; exact frobenius_norm_mul ..
theorem hvnorm_hmvec (A : HMatrix I J ℝ) (x : J ⟶ᵢ ℝˢ) :
    hvnorm (hmvec A x) ≤ hfrob A * hvnorm x := by
  standardize; exact Grid.vnorm_mulVec ..

theorem hvnorm_sq (x : I ⟶ᵢ ℝˢ) :
    hvnorm x ^ 2 = hdot x x := by standardize; exact Grid.vnorm_sq _
theorem abs_hdot_le (x y : I ⟶ᵢ ℝˢ) : |hdot x y| ≤ hvnorm x * hvnorm y := by
  standardize; exact Grid.abs_dot_le ..

theorem hvnorm_hrow (A : HMatrix I J ℝ) (i : I) : hvnorm (hrow A i) ≤ hfrob A := by
  standardize; exact Grid.row_le_frob ..
theorem hvnorm_hcol (A : HMatrix I J ℝ) (j : J) : hvnorm (hcol A j) ≤ hfrob A := by
  standardize; exact (Grid.row_le_frob Aᵀ j).trans_eq (frobenius_norm_transpose _)

theorem entry_le_hfrob (A : HMatrix I J ℝ) (i : I) (j : J) : |A i j| ≤ hfrob A := by
  standardize; exact Grid.entry_le_frob ..
theorem entry_le_hvnorm (x : I ⟶ᵢ ℝˢ) (i : I) : |x i| ≤ hvnorm x := by
  standardize; exact Grid.entry_le_vnorm ..

theorem hvnorm_hsingle (i : I) (a : ℝˢ) : hvnorm (hsingle i a) = |a| := by
  standardize; exact Grid.vnorm_single ..
theorem hfrob_one : hfrob (1 : HMatrix I I ℝ) = hsqrt (hcard I) := by
  standardize
  rw [Grid.frob_one,Nat.card_eq_fintype_card]

theorem hvnorm_bound (x : I ⟶ᵢ ℝˢ) {b : ℝˢ} (hb : 0 ≤ b) (h : ∀ i, |x i| ≤ b) :
    hvnorm x ≤ hsqrt (hcard I) * b := by
  standardize with h hb
  rw [Nat.card_eq_fintype_card]
  exact Grid.vnorm_bound _ _ hb h

theorem hfrob_bound (A : HMatrix I J ℝ) {b : ℝˢ} (hb : 0 ≤ b) (h : ∀ i j, |A i j| ≤ b) :
    hfrob A ≤ hsqrt (hcard I) * hsqrt (hcard J) * b := by
  standardize with h hb
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Grid.frob_bound _ _ hb h

end OAI.NumberTheory.RankCircuits.NSA
