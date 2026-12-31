module

public import OAI.Probability.Langlands.Cov.Shear
public import OAI.Probability.Langlands.Cov.Topology

/-!
# Split a covariance by shear
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Cov

open scoped Matrix Topology
open Filter

variable {ι κ : Type*}

namespace Point

variable (Q : Point (ι ⊕ κ))

/-- First marginal. -/
def fst : Point ι := Q.sub .inl

/-- Second marginal. -/
def snd : Point κ := Q.sub .inr

theorem val_fst : Q.fst.val = Q.val.toBlocks₁₁ := rfl
theorem val_snd : Q.snd.val = Q.val.toBlocks₂₂ := rfl

variable [Fintype ι] [Fintype κ]

@[simp] theorem fst_prod (P : Point ι) (R : Point κ) : (P.prod R).fst = P :=
  Point.ext rfl

@[simp] theorem snd_prod (P : Point ι) (R : Point κ) : (P.prod R).snd = R :=
  Point.ext rfl

omit [Fintype ι] [Fintype κ] in
theorem offdiag : Q.val.toBlocks₁₂ = Q.val.toBlocks₂₁ᴴ := by
  conv_lhs => rw [← Q.conjTranspose_val]
  rfl

theorem eq_prod (h : Q.val.toBlocks₂₁ = 0) : Q = Q.fst.prod Q.snd :=
  Point.ext <| by
    simpa [val_fst, val_snd, Q.offdiag, h] using (Matrix.fromBlocks_toBlocks Q.val).symm

end Point

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

@[simp]
theorem fst_lower (Q : Point (ι ⊕ κ)) (C : Matrix κ ι ℂ) :
    (lower C • Q).fst = Q.fst := by
  apply Point.ext
  rw [Point.val_fst, Point.val_smul, ← Matrix.fromBlocks_toBlocks Q.val, coe_lower,
    Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Point.val_fst]

theorem offdiag_lower (Q : Point (ι ⊕ κ)) (C : Matrix κ ι ℂ) :
    (lower C • Q).val.toBlocks₂₁ = C * Q.fst.val + Q.val.toBlocks₂₁ := by
  rw [Point.val_smul, ← Matrix.fromBlocks_toBlocks Q.val, coe_lower,
    Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Point.val_fst]

theorem exists_lower_prod (Q : Point (ι ⊕ κ)) :
    ∃ (C : Matrix κ ι ℂ) (P : Point ι) (R : Point κ), Q = lower C • P.prod R := by
  let C := Q.val.toBlocks₂₁ * Q.fst.val⁻¹
  have h : ((lower C)⁻¹ • Q).val.toBlocks₂₁ = 0 := by
    rw [inv_lower, offdiag_lower, Matrix.neg_mul]
    simp [C, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ Q.fst.isUnit_det]
  exact ⟨C, _, _, inv_smul_eq_iff.mp (Point.eq_prod _ h)⟩

@[fun_prop] theorem continuous_lower : Continuous (lower (ι := ι) (κ := κ)) := by
  rw [Frame.isEmbedding_val.continuous_iff]
  simp only [Function.comp_def, coe_lower]
  fun_prop

@[fun_prop] theorem continuous_upper : Continuous (upper (ι := ι) (κ := κ)) := by
  rw [Frame.isEmbedding_val.continuous_iff]
  simp only [Function.comp_def, coe_upper]
  fun_prop

/-- Scalar frame. -/
def scaling (t : ℝ) : Frame ι where
  val := Real.exp t • 1
  inv := Real.exp (-t) • 1
  val_inv := by simp [smul_smul, ← Real.exp_add]
  inv_val := by simp [smul_smul, ← Real.exp_add]

@[simp] theorem coe_scaling (t : ℝ) :
    ((scaling t : Frame ι) : Matrix ι ι ℂ) = Real.exp t • 1 := rfl

@[simp] theorem inv_scaling (t : ℝ) : (scaling t : Frame ι)⁻¹ = scaling (-t) := Units.ext rfl

@[simp] theorem scaling_smul (t : ℝ) (Q : Point ι) : (scaling t : Frame ι) • Q = scale t Q :=
  Point.ext (by simp [smul_smul, two_mul, Real.exp_add])

theorem dist_lower_prod_scale (C : Matrix κ ι ℂ) (P : Point ι) (R : Point κ) (t : ℝ) :
    dist (lower C • P.prod (scale t R)) (P.prod (scale t R)) =
      dist (lower (Real.exp (-t) • C) • P.prod R) (P.prod R) := by
  have : P.prod (scale t R) = Frame.prod (1 : Frame ι) (scaling t : Frame κ) • P.prod R := by simp
  rw [this, ← mul_smul, lower_mul_prod, mul_smul, dist_smul, inv_scaling]
  simp

theorem dist_upper_prod_scale (C : Matrix ι κ ℂ) (P : Point ι) (R : Point κ) (t : ℝ) :
    dist (upper C • P.prod (scale t R)) (P.prod (scale t R)) =
      dist (upper (Real.exp t • C) • P.prod R) (P.prod R) := by
  have : P.prod (scale t R) = Frame.prod (1 : Frame ι) (scaling t : Frame κ) • P.prod R := by simp
  rw [this, ← mul_smul, upper_mul_prod, mul_smul, dist_smul]
  simp

theorem tendsto_lower_prod_scale (C : Matrix κ ι ℂ) (P : Point ι) (R : Point κ) :
    Tendsto (fun t ↦ dist (lower C • P.prod (scale t R)) (P.prod (scale t R))) atTop (𝓝 0) := by
  simp_rw [dist_lower_prod_scale]
  have h : Continuous (fun s : ℝ ↦ dist (lower (s • C) • P.prod R) (P.prod R)) := by fun_prop
  simpa [Function.comp_def] using
    (h.tendsto 0).comp (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)

theorem tendsto_upper_prod_scale (C : Matrix ι κ ℂ) (P : Point ι) (R : Point κ) :
    Tendsto (fun t ↦ dist (upper C • P.prod (scale t R)) (P.prod (scale t R))) atBot (𝓝 0) := by
  simp_rw [dist_upper_prod_scale]
  have h : Continuous (fun s : ℝ ↦ dist (upper (s • C) • P.prod R) (P.prod R)) := by fun_prop
  simpa [Function.comp_def] using (h.tendsto 0).comp Real.tendsto_exp_atBot

end OAI.Probability.Langlands.Cov
