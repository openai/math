module

public import OAI.Probability.Langlands.Cov.Row
public import OAI.Probability.Langlands.Cov.Scale
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Heating and cooling rays

Heat a row system `A`: log standard deviations run with velocity -1
on those row directions in whitened coordinates. Cooling a column system
is dual.
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Cov

open scoped Matrix ComplexOrder

variable {ι κ ν : Type*} [Fintype ι] [DecidableEq ι]
variable (F : Frame ι) (Q : Point ι)
local notation "Mat" => Matrix ι ι ℂ

theorem dist_ray (H : Herm ι) (s t : ℝ) :
    dist (ray F H s) (ray F H t) = |s-t| * ‖H‖ := by
  simpa [ray, pow] using dist_pow (exp H) s t

theorem line_ray (H : Herm ι) (s t u : ℝ) :
    line (ray F H s) (ray F H t) u = ray F H (s + (t-s)*u) := by
  simpa [ray, pow] using congrArg (F • ·) (line_pow (exp H) s t u)

theorem logVol_ray (H : Herm ι) (s : ℝ) :
    logVol (ray F H s) = logVol (F • (1 : Point ι)) + s * H.tr := by
  simp [ray, logVol_smul, ← Herm.inner_one, real_inner_smul_left]

theorem val_exp_idempotent (H : Herm ι) (h : IsIdempotentElem H.val) (t : ℝ) :
    (exp (t • H)).val = 1 + (Real.exp (2*t) - 1) • H.val := by
  rw [val_exp, Herm.val_smul, smul_smul, Real.exp_eq_exp_ℝ]
  generalize 2*t = s
  rw [NormedSpace.exp_eq_tsum ℝ (𝔸 := Mat)]
  apply HasSum.tsum_eq
  rw [← hasSum_nat_add_iff' 1]
  have hs := ((hasSum_nat_add_iff' 1).mpr (NormedSpace.expSeries_div_hasSum_exp s)).smul_const H.val
  simpa [smul_pow, h.pow_succ_eq, smul_smul, div_eq_inv_mul] using hs

variable [Fintype κ] [Fintype ν]
variable (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)

/-- Heating row system `A` from `Q`. -/
def hot (Q : Point ι) (A : Matrix κ ι ℂ) (t : ℝ) : Point ι :=
  ray Q.frame (-proj (A * (Q.frame : Mat))) t

/-- Cooling column system `B` from `Q`. -/
def cold (Q : Point ι) (B : Matrix ι κ ℂ) (t : ℝ) : Point ι :=
  (hot Q⁻¹ Bᴴ t)⁻¹

@[simp] theorem hot_zero : hot Q A 0 = Q := by simp [hot]
@[simp] theorem cold_zero : cold Q B 0 = Q := by simp [cold]

theorem line_hot (s t u : ℝ) :
    line (hot Q A s) (hot Q A t) u = hot Q A (s + (t-s)*u) := line_ray ..

theorem line_cold (s t u : ℝ) :
    line (cold Q B s) (cold Q B t) u = cold Q B (s + (t-s)*u) := by
  simp [cold, line_hot]

theorem dist_hot_sq (s t : ℝ) :
    dist (hot Q A s) (hot Q A t)^2 = (s-t)^2 * A.rank := by
  simp [hot, dist_ray, mul_pow, rank_mul_frame, -Point.coe_frame]

theorem dist_cold_sq (s t : ℝ) :
    dist (cold Q B s) (cold Q B t)^2 = (s-t)^2 * B.rank := by
  simp [cold, dist_hot_sq, Matrix.rank_conjTranspose]

theorem logVol_hot (s : ℝ) :
    logVol (hot Q A s) = logVol Q - s * A.rank := by
  rw [hot, logVol_ray, Point.frame_smul_one, ← Herm.inner_one, inner_neg_left,
    Herm.inner_one, tr_proj, rank_mul_frame]
  ring

variable {A} in
theorem SameRows.hot_eq {A' : Matrix ν ι ℂ} (h : SameRows A A') (Q : Point ι) (t : ℝ) :
    hot Q A t = hot Q A' t := by
  rw [hot, hot, (h.mul_right _).proj_eq]

theorem logVol_cold (s : ℝ) :
    logVol (cold Q B s) = logVol Q + s * B.rank := by
  rw [cold, logVol_inv, logVol_hot, logVol_inv, Matrix.rank_conjTranspose]
  ring

theorem inv_hot (t : ℝ) : (hot Q A t)⁻¹ = cold Q⁻¹ Aᴴ t := by simp [cold]
theorem inv_cold (t : ℝ) : (cold Q B t)⁻¹ = hot Q⁻¹ Bᴴ t := by simp [cold]

private theorem precision_aux [DecidableEq κ]
    (hF : F • (1 : Point ι) = Q) (ha : A.rank = Fintype.card κ) (t : ℝ) :
    (ray F (-proj (A * (F : Mat))) t)⁻¹.val =
      Q.val⁻¹ + (Real.exp (2*t) - 1) •
        (Aᴴ * (A * Q.val * Aᴴ)⁻¹ * A) := by
  let f := (F : Mat)
  let g := (dual F : Mat)
  have hg : f * gᴴ = 1 := by
    unfold f g
    rw [coe_dual, Matrix.conjTranspose_conjTranspose, ← Matrix.GeneralLinearGroup.coe_inv]
    exact Units.mul_inv _
  have hg' : g * fᴴ = 1 := by simpa using congrArg Matrix.conjTranspose hg
  have q : f * fᴴ = Q.val := by rw [← hF, Point.val_smul, Point.val_one, mul_one]
  have q' : g * gᴴ = Q.val⁻¹ := by
    change _ = Q⁻¹.val
    rw [← hF, inv_smul_point, inv_one_point, Point.val_smul, Point.val_one, mul_one]
  have r : (A * f).rank = Fintype.card κ := (rank_mul_frame A F).trans ha
  rw [inv_ray, neg_neg, ray, Point.val_smul,
      val_exp_idempotent _ (rowProj_proj _).idempotent, proj_formula r,
      mul_add, mul_one, add_mul, q', Matrix.mul_smul, Matrix.smul_mul]
  have e₁ : g * (A * f)ᴴ = Aᴴ := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, hg', Matrix.one_mul]
  have e₂ : A * f * gᴴ = A := by rw [Matrix.mul_assoc, hg, Matrix.mul_one]
  have e₃ : A * f * (A * f)ᴴ = A * Q.val * Aᴴ := by
    rw [← q, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [e₃, ← Matrix.mul_assoc g, ← Matrix.mul_assoc g, e₁, Matrix.mul_assoc _ _ gᴴ, e₂]

theorem hot_formula [DecidableEq κ] (ha : A.rank = Fintype.card κ) (t : ℝ) :
    (hot Q A t).val⁻¹ =
      Q.val⁻¹ + (Real.exp (2*t) - 1) • (Aᴴ * (A * Q.val * Aᴴ)⁻¹ * A) :=
  precision_aux _ _ _ Q.frame_smul_one ha t

theorem cold_formula [DecidableEq κ] (hb : B.rank = Fintype.card κ) (t : ℝ) :
    (cold Q B t).val =
      Q.val + (Real.exp (2*t) - 1) • (B * (Bᴴ * Q.val⁻¹ * B)⁻¹ * Bᴴ) := by
  rw [cold, Point.val_inv, hot_formula _ _ (by rw [Matrix.rank_conjTranspose, hb]),
    Matrix.conjTranspose_conjTranspose, ← Point.val_inv, ← Point.val_inv, inv_inv]

theorem hot_frame (t : ℝ) :
    hot (F • (1 : Point ι)) A t = ray F (-proj (A * (F : Mat))) t := by
  obtain ⟨A',h⟩ := exists_sameRows A
  have hr : A'.rank = Fintype.card (Fin A.rank) := by rw [Fintype.card_fin, ← h.rank_eq]
  rw [h.hot_eq, (h.mul_right (F : Mat)).proj_eq]
  apply inv_injective
  apply Point.ext
  rw [precision_aux _ _ _ rfl hr, Point.val_inv, hot_formula _ _ hr]

theorem cold_frame (t : ℝ) :
    cold (F • (1 : Point ι)) B t = ray F (proj (((F : Mat)⁻¹ * B)ᴴ)) t := by
  rw [cold, inv_smul_point, inv_one_point, hot_frame, inv_ray, dual_dual, neg_neg,
    Matrix.conjTranspose_mul, coe_dual]

theorem hot_smul (t : ℝ) :
    hot (F • Q) A t = F • hot Q (A * (F : Mat)) t := by
  rw [← Q.frame_smul_one, ← mul_smul, hot_frame, hot_frame, ray, ray, ← mul_smul,
    Matrix.mul_assoc]
  rfl

theorem cold_smul (t : ℝ) :
    cold (F • Q) B t = F • cold Q ((F : Mat)⁻¹ * B) t := by
  rw [cold, inv_smul_point, hot_smul, inv_smul_point, dual_dual, cold, coe_dual,
    Matrix.conjTranspose_mul]

end OAI.Probability.Langlands.Cov
