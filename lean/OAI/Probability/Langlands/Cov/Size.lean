module

public import OAI.Probability.Langlands.Cov.Shear
public import OAI.Probability.Langlands.Cov.Order

/-!
# Size estimates
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Cov

open NumberTheory.Langlands

open scoped _root_.Matrix Matrix.Norms.Frobenius

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "mat" => Matrix ι ι ℂ

theorem entry_le (A : Matrix ι κ ℂ) (i j) : ‖A i j‖ ≤ ‖A‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [Matrix.frobenius_norm_sq]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ by positivity) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j ↦ ‖A i j‖^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)

section

variable {m n : Type*} [Fintype m] [Fintype n]
  (A : Matrix ι m ℂ) (B : Matrix ι n ℂ) (C : Matrix κ m ℂ) (D : Matrix κ n ℂ)

theorem norm_blocks_sq :
    ‖Matrix.fromBlocks A B C D‖^2 = ‖A‖^2 + ‖B‖^2 + ‖C‖^2 + ‖D‖^2 := by
  simp [Matrix.frobenius_norm_sq, Fintype.sum_sum_type, Finset.sum_add_distrib,
    add_comm, add_left_comm, add_assoc]

theorem norm_blocks_le :
    ‖Matrix.fromBlocks A B C D‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_blocks_sq]
  rw [← sub_nonneg]
  ring_nf
  positivity

end

variable [DecidableEq ι] [DecidableEq κ]

theorem norm_mat_one : ‖(1 : mat)‖ = √(Fintype.card ι) := by
  change ‖(1 : Herm ι)‖ = _
  nth_rw 1 [← Real.sqrt_sq (norm_nonneg (1 : Herm ι))]
  rw [norm_one_sq]

/-- Frame of bounded size, both directions. -/
structure Short (r : ℝ) (F : Frame ι) : Prop where
  norm_le : ‖(F : mat)‖ ≤ r
  inv_le : ‖((F⁻¹ : Frame ι) : mat)‖ ≤ r

variable {r s : ℝ} {F G : Frame ι}

namespace Short

theorem nonneg (h : Short r F) : 0 ≤ r := (norm_nonneg _).trans h.norm_le

theorem mono (h : Short r F) (hrs : r ≤ s) : Short s F :=
  ⟨h.norm_le.trans hrs, h.inv_le.trans hrs⟩

theorem inv (h : Short r F) : Short r F⁻¹ := ⟨h.inv_le, h.norm_le⟩

theorem one : Short (√(Fintype.card ι)) (1 : Frame ι) :=
  ⟨norm_mat_one.le, norm_mat_one.le⟩

theorem dim_le (h : Short r F) : √(Fintype.card ι) ≤ r := by
  have hle := mul_le_mul h.norm_le h.inv_le (norm_nonneg _) h.nonneg
  refine Real.sqrt_le_iff.mpr ⟨h.nonneg, ?_⟩
  rw [sq]
  apply le_trans _ hle
  rw [← Matrix.frobenius_norm_conjTranspose (F : mat)]
  apply le_trans _ (real_inner_le_norm ..)
  rw [Matrix.real_inner_eq_re_trace, Matrix.conjTranspose_conjTranspose, Units.mul_inv]
  simp

theorem mul (h : Short r F) (k : Short s G) : Short (r*s) (F*G) := by
  constructor
  · exact (norm_mul_le ..).trans (mul_le_mul h.norm_le k.norm_le (norm_nonneg _) h.nonneg)
  · rw [mul_inv_rev, mul_comm r]
    exact (norm_mul_le ..).trans (mul_le_mul k.inv_le h.inv_le (norm_nonneg _) k.nonneg)

theorem dual (h : Short r F) : Short r (dual F) := by
  constructor
  · exact (Matrix.frobenius_norm_conjTranspose _).le.trans h.inv_le
  · exact (Matrix.frobenius_norm_conjTranspose _).le.trans h.norm_le

theorem prod (h : Short r F) {H : Frame κ} (k : Short s H) : Short (r+s) (F.prod H) := by
  constructor
  · rw [Frame.coe_prod]
    apply (norm_blocks_le ..).trans
    simpa using add_le_add h.norm_le k.norm_le
  · rw [Frame.inv_prod, Frame.coe_prod]
    apply (norm_blocks_le ..).trans
    simpa using add_le_add h.inv_le k.inv_le

theorem lower (C : Matrix κ ι ℂ) :
    Short (√(Fintype.card ι) + ‖C‖ + √(Fintype.card κ)) (lower C) := by
  constructor
  · rw [coe_lower]
    exact (norm_blocks_le ..).trans (by simp [norm_mat_one])
  · rw [inv_lower, coe_lower]
    exact (norm_blocks_le ..).trans (by simp [norm_mat_one])

theorem upper (C : Matrix ι κ ℂ) :
    Short (√(Fintype.card ι) + ‖C‖ + √(Fintype.card κ)) (upper C) := by
  constructor
  · rw [coe_upper]
    exact (norm_blocks_le ..).trans (by simp [norm_mat_one])
  · rw [inv_upper, coe_upper]
    exact (norm_blocks_le ..).trans (by simp [norm_mat_one])

end Short

/-- Covariance of bounded size. -/
structure SmallPt (r : ℝ) (Q : Point ι) : Prop where
  norm_le : ‖Q.val‖ ≤ r
  inv_le : ‖Q.val⁻¹‖ ≤ r

variable {Q : Point ι}

namespace SmallPt

theorem nonneg (h : SmallPt r Q) : 0 ≤ r := (norm_nonneg _).trans h.norm_le

theorem mono (h : SmallPt r Q) (hrs : r ≤ s) : SmallPt s Q :=
  ⟨h.norm_le.trans hrs, h.inv_le.trans hrs⟩

theorem inv (h : SmallPt r Q) : SmallPt r Q⁻¹ :=
  ⟨h.inv_le, by rw [← Point.val_inv, inv_inv]; exact h.norm_le⟩

theorem one : SmallPt (√(Fintype.card ι)) (1 : Point ι) :=
  ⟨norm_mat_one.le, by simp [norm_mat_one]⟩

theorem unit (h : SmallPt r Q) : Short r Q.unit :=
  ⟨h.norm_le, by rw [Matrix.GeneralLinearGroup.coe_inv]; exact h.inv_le⟩

theorem dim_le (h : SmallPt r Q) : √(Fintype.card ι) ≤ r := h.unit.dim_le

theorem prod (h : SmallPt r Q) {R : Point κ} (k : SmallPt s R) :
    SmallPt (r+s) (Q.prod R) := by
  constructor
  · rw [Point.val_prod]
    exact (norm_blocks_le ..).trans (by simpa using add_le_add h.norm_le k.norm_le)
  · rw [← Point.val_inv, inv_prod, Point.val_prod]
    exact (norm_blocks_le ..).trans (by simpa using add_le_add h.inv_le k.inv_le)

private theorem smul_aux (h : SmallPt r Q) (k : Short s F) :
    ‖(F • Q).val‖ ≤ r*s^2 := by
  rw [Point.val_smul]
  apply (norm_mul_le ..).trans
  rw [Matrix.frobenius_norm_conjTranspose, sq, ← mul_assoc, mul_comm r]
  apply mul_le_mul _ k.norm_le (norm_nonneg _) (mul_nonneg k.nonneg h.nonneg)
  exact (norm_mul_le ..).trans (mul_le_mul k.norm_le h.norm_le (norm_nonneg _) k.nonneg)

theorem smul (h : SmallPt r Q) (k : Short s F) : SmallPt (r*s^2) (F • Q) :=
  ⟨smul_aux h k, by rw [← Point.val_inv, inv_smul_point]; exact smul_aux h.inv k.dual⟩

private theorem short_aux (h : SmallPt r (F • (1 : Point ι))) : ‖(F : mat)‖ ≤ r := by
  apply le_of_sq_le_sq _ h.nonneg
  have h₁ := mul_le_mul (norm_mat_one.le.trans h.dim_le) h.norm_le (norm_nonneg _) h.nonneg
  rw [← sq] at h₁
  apply le_trans _ ((real_inner_le_norm ..).trans h₁)
  rw [← real_inner_self_eq_norm_sq]
  rw [Matrix.real_inner_eq_re_trace, Matrix.trace_mul_comm]
  simp [Matrix.real_inner_eq_re_trace]

theorem short (h : SmallPt r (F • (1 : Point ι))) : Short r F := by
  refine ⟨short_aux h, ?_⟩
  rw [← Matrix.frobenius_norm_conjTranspose]
  apply short_aux (F := dual F)
  simpa [inv_smul_point] using h.inv

theorem frame (h : SmallPt r Q) : Short r Q.frame :=
  short (by rw [Point.frame_smul_one]; exact h)

theorem scale (h : SmallPt r Q) {t : ℝ} (ht : |t| ≤ s) :
    SmallPt (Real.exp (2*s)*r) (scale t Q) := by
  constructor
  · rw [val_scale, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [(abs_le.mp ht).2]))
      h.norm_le (norm_nonneg _) (Real.exp_pos _).le
  · rw [← Point.val_inv, inv_scale, val_scale, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [(abs_le.mp ht).1]))
      h.inv_le (norm_nonneg _) (Real.exp_pos _).le

private theorem abs_diag_aux {x : ι → ℝ} (h : SmallPt (Real.exp r) (diag x)) (i) :
    x i ≤ r/2 := by
  have h₁ := (entry_le _ i i).trans h.norm_le
  simp only [val_diag, Matrix.diagonal_apply_eq, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp] at h₁
  linarith

theorem abs_diag {x : ι → ℝ} (h : SmallPt (Real.exp r) (diag x)) (i) :
    |x i| ≤ r/2 :=
  abs_le.mpr ⟨neg_le.mp (abs_diag_aux (inv_diag x ▸ h.inv) i), abs_diag_aux h i⟩

end SmallPt
end OAI.Probability.Langlands.Cov
