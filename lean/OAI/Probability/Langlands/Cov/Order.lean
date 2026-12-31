module

public import OAI.Probability.Langlands.Cov.Scale
public import Mathlib.Analysis.Matrix.Order

/-!
# Order on covariances

Strict inequality in this order excludes equality; use `.PosDef` of
the difference for the interior relation.
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Cov

open scoped Matrix MatrixOrder ComplexOrder
open Filter

variable {ι κ : Type*}

instance : PartialOrder (Point ι) := .lift Point.val fun _ _ h ↦ Point.ext h

variable {P Q : Point ι} {s t : ℝ}

theorem le_iff_val_le : P ≤ Q ↔ P.val ≤ Q.val := Iff.rfl

theorem le_iff : P ≤ Q ↔ (Q.val - P.val).PosSemidef := Matrix.le_iff

theorem Point.sub_mono (h : P ≤ Q) (i : κ ↪ ι) : P.sub i ≤ Q.sub i :=
  le_iff.mpr ((le_iff.mp h).submatrix i)

theorem scale_mono (h : P ≤ Q) : scale t P ≤ scale t Q := by
  rw [le_iff, val_scale, val_scale, ← smul_sub]
  exact (le_iff.mp h).smul (Real.exp_pos _).le

@[simp] theorem scale_le_scale_iff : scale t P ≤ scale t Q ↔ P ≤ Q :=
  ⟨fun h ↦ by simpa using scale_mono (t := -t) h, scale_mono⟩

theorem scale_mono_left (h : s ≤ t) : scale s P ≤ scale t P := by
  rw [le_iff, val_scale, val_scale, ← sub_smul]
  exact P.posDef.posSemidef.smul
    (sub_nonneg.mpr (Real.exp_le_exp.mpr (by gcongr)))

theorem scale_posDef (h : s < t) : ((scale t P).val - (scale s P).val).PosDef := by
  rw [val_scale, val_scale, ← sub_smul]
  exact P.posDef.smul (sub_pos.mpr (Real.exp_lt_exp.mpr (by gcongr)))

variable [DecidableEq ι]

@[simp]
theorem diag_le_diag {x y : ι → ℝ} : diag x ≤ diag y ↔ x ≤ y := by
  simp only [le_iff, val_diag, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff, sub_nonneg,
    Complex.real_le_real, Real.exp_le_exp]
  simp [Pi.le_def]

theorem diag_posDef {x y : ι → ℝ} :
    ((diag y).val - (diag x).val).PosDef ↔ ∀ i, x i < y i := by
  simp only [val_diag, Matrix.diagonal_sub, Matrix.posDef_diagonal_iff, sub_pos,
    Complex.real_lt_real, Real.exp_lt_exp]
  simp

variable [Fintype ι]

theorem smul_mono (F : Frame ι) (h : P ≤ Q) : F • P ≤ F • Q := by
  rw [le_iff, Point.val_smul, Point.val_smul, ← sub_mul, ← mul_sub]
  exact (le_iff.mp h).mul_mul_conjTranspose_same _

@[simp] theorem smul_le_smul_iff (F : Frame ι) : F • P ≤ F • Q ↔ P ≤ Q :=
  ⟨fun h ↦ by simpa using smul_mono F⁻¹ h, smul_mono F⟩

theorem smul_posDef (F : Frame ι) (h : (Q.val - P.val).PosDef) :
    ((F • Q).val - (F • P).val).PosDef := by
  rw [Point.val_smul, Point.val_smul, ← sub_mul, ← mul_sub]
  exact h.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit F.isUnit)

theorem smul_posDef_iff (F : Frame ι) :
    ((F • Q).val - (F • P).val).PosDef ↔ (Q.val - P.val).PosDef :=
  ⟨fun h ↦ by simpa using smul_posDef F⁻¹ h, smul_posDef F⟩

@[simp] theorem inv_diag (x : ι → ℝ) : (diag x)⁻¹ = diag (-x) := by
  apply log_injective
  rw [log_inv, log_diag, log_diag]
  simpa using Herm.smul_diag x (-1)

theorem simultaneous_diag (P Q : Point ι) :
    ∃ (F : Frame ι) (x y : ι → ℝ), F • diag x = P ∧ F • diag y = Q := by
  obtain ⟨F,y,h,h'⟩ := simultaneous P Q
  exact ⟨F,0,y,by rw [diag_zero,h],h'⟩

@[simp] theorem inv_le_inv_iff : P⁻¹ ≤ Q⁻¹ ↔ Q ≤ P := by
  obtain ⟨F,x,y,rfl,rfl⟩ := simultaneous_diag P Q
  simp [inv_smul_point]

theorem logVol_mono (h : P ≤ Q) : logVol P ≤ logVol Q := by
  obtain ⟨F,x,y,rfl,rfl⟩ := simultaneous_diag P Q
  rw [smul_le_smul_iff, diag_le_diag] at h
  rw [logVol_smul, logVol_smul, logVol_diag, logVol_diag]
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ h i)

theorem line_mono (h : P ≤ Q) : Monotone (line P Q) := by
  obtain ⟨F,x,y,rfl,rfl⟩ := simultaneous_diag P Q
  rw [smul_le_smul_iff, diag_le_diag] at h
  intro s t hst
  rw [line_smul, line_smul, smul_le_smul_iff, line_diag, line_diag, diag_le_diag]
  exact add_le_add le_rfl (smul_le_smul_of_nonneg_right hst (sub_nonneg.mpr h))

theorem le_scale_dist (P Q : Point ι) : Q ≤ scale (dist P Q) P := by
  obtain ⟨F,x,y,rfl,rfl⟩ := simultaneous_diag P Q
  rw [dist_smul, scale_smul, smul_le_smul_iff, scale_diag, diag_le_diag]
  intro i
  apply sub_le_iff_le_add.mp
  apply le_of_sq_le_sq _ (Point.dist_nonneg ..)
  rw [dist_diag_sq]
  exact Finset.single_le_sum (f := fun i ↦ (y i - x i)^2)
    (fun i _ ↦ sq_nonneg _) (Finset.mem_univ _)

theorem dist_le_of_le_scale {d : ℝ} (hd : 0 ≤ d)
    (h : Q ≤ scale d P) (h' : P ≤ scale d Q) :
    dist P Q ≤ d * √(Fintype.card ι) := by
  obtain ⟨F,x,y,rfl,rfl⟩ := simultaneous_diag P Q
  rw [scale_smul, smul_le_smul_iff, scale_diag, diag_le_diag] at h h'
  rw [dist_smul]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [dist_diag_sq, mul_pow, Real.sq_sqrt (by positivity)]
  convert Finset.sum_le_sum (s := Finset.univ) (g := fun _ : ι ↦ d^2) (fun i _ ↦ ?_) using 1
  · simp [mul_comm]
  · exact sq_le_sq' (by linarith [h' i]) (by linarith [h i])

theorem eventually_le_line (R : Point ι) (h : (Q.val - P.val).PosDef) :
    ∀ᶠ t : ℝ in atTop, R ≤ line P Q t := by
  let r := dist P R
  suffices h' : ∀ᶠ t : ℝ in atTop, scale r P ≤ line P Q t from
    h'.mono fun _ ↦ (le_scale_dist P R).trans
  generalize r = d
  obtain ⟨F,x,y,rfl,rfl⟩ := simultaneous_diag P Q
  rw [smul_posDef_iff, diag_posDef] at h
  simp only [line_smul, scale_smul, smul_le_smul_iff, scale_diag, line_diag, diag_le_diag,
    Pi.le_def, eventually_all]
  intro i
  filter_upwards [eventually_ge_atTop (d / (y i - x i))] with t ht
  rw [add_comm d]
  exact add_le_add le_rfl ((div_le_iff₀ (sub_pos.mpr (h i))).mp ht)

theorem line_posDef (h : (Q.val - P.val).PosDef) (hst : s < t) :
    ((line P Q t).val - (line P Q s).val).PosDef := by
  obtain ⟨F,x,y,rfl,rfl⟩ := simultaneous_diag P Q
  rw [smul_posDef_iff, diag_posDef] at h
  rw [line_smul, line_smul, smul_posDef_iff, line_diag, line_diag, diag_posDef]
  intro i
  exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_right hst (sub_pos.mpr (h i)))

variable [DecidableEq κ] [Fintype κ]

theorem prod_diag (x : ι → ℝ) (y : κ → ℝ) :
    (diag x).prod (diag y) = diag (Sum.elim x y) := by
  ext (i|i) (j|j) <;> simp [Matrix.diagonal_apply]

theorem prod_le_prod_iff {R S : Point κ} :
    P.prod R ≤ Q.prod S ↔ P ≤ Q ∧ R ≤ S := by
  obtain ⟨F,x,y,rfl,rfl⟩ := simultaneous_diag P Q
  obtain ⟨G,a,b,rfl,rfl⟩ := simultaneous_diag R S
  rw [← prod_smul_prod, ← prod_smul_prod, prod_diag, prod_diag]
  simp [Pi.le_def, Sum.forall]

end OAI.Probability.Langlands.Cov
