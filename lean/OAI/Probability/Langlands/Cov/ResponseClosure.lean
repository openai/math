module

public import OAI.Probability.Langlands.Cov.ResponseAPI
import OAI.Probability.Langlands.Cov.Monotone
import OAI.Probability.Langlands.Cov.Derivative
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Response theorem

Deduce matrix compression bounds from directional compression.
-/

noncomputable section

namespace OAI.Probability.Langlands.Cov

open scoped Matrix ComplexOrder
open Filter

variable {ι κ : Type} [Fintype ι] [Fintype κ]


private theorem row_square (R : Matrix Unit ι ℂ) :
    Rᴴ * R = (R * Rᴴ).trace • (proj R).val := by
  obtain ⟨hr,L,hL⟩ := rowProj_proj R
  have hl : (proj R).val * Rᴴ = Rᴴ := by simpa using congrArg Matrix.conjTranspose hr
  have he : R * Rᴴ = (R * Rᴴ).trace • 1 := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.trace]
  calc
    _ = (L * (R * Rᴴ)) * R := by rw [← Matrix.mul_assoc L, ← hL, hl]
    _ = _ := by
      conv_lhs => rw [he, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← hL]

private theorem trace_herm_mul (X Y : Herm ι) :
    (inner ℝ X Y : ℂ) = (X.val * Y.val).trace := by
  rw [Herm.inner_eq_trace, ← Complex.conj_eq_iff_re, starRingEnd_apply, ← Matrix.trace_conjTranspose]
  rw [Matrix.conjTranspose_mul, Herm.conjTranspose_val, Herm.conjTranspose_val,
    Matrix.trace_mul_comm]

private theorem compressed_positive (X : Herm ι) (A : Matrix κ ι ℂ)
    (h : ∀ (H : Herm ι), H.val * H.val = H.val →
      (∃ B : Matrix ι κ ℂ, B * A = H.val) → 0 ≤ inner ℝ X H) :
    (A * X.val * Aᴴ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian, Matrix.mul_assoc], fun v ↦ ?_⟩
  let C : Matrix κ Unit ℂ := Matrix.of (fun i _ ↦ v i)
  let R := Cᴴ * A
  have eq (Y : Matrix κ κ ℂ) :
      star v ⬝ᵥ Y *ᵥ v = (Cᴴ * (Y * C)).trace := by
    simp [Matrix.mulVec, dotProduct, Matrix.trace, Matrix.mul_apply, C]
  have eq' : Cᴴ * ((A * X.val * Aᴴ) * C) = R * (X.val * Rᴴ) := by
    simp [R, Matrix.mul_assoc]
  rw [eq, eq', Matrix.trace_mul_comm, Matrix.mul_assoc, row_square, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, ← trace_herm_mul]
  refine mul_nonneg (Matrix.posSemidef_self_mul_conjTranspose R).trace_nonneg
    ?_
  rw [← Complex.ofReal_zero, Complex.real_le_real]
  apply h _ (rowProj_proj R).idempotent
  obtain ⟨L,hL⟩ := (rowProj_proj R).2
  exact ⟨L * Cᴴ, (Matrix.mul_assoc ..).trans hL.symm⟩

variable [DecidableEq ι] [DecidableEq κ]
variable {f : Point ι → ℝ} {d t : ℝ} {g : Point (ι ⊕ κ) → ℝ}
local notation "mat" => Matrix ι ι ℂ

private theorem test_deriv (hf : HasLever f d) (F : Frame ι) (H : Herm ι) (b : ℝ)
    (h : ∀ s : ℝ, 0 ≤ s → f (ray F H s) - f (F • (1 : Point ι)) ≤ s*b) :
    inner ℝ (response f F) H ≤ b := by
  have hd : HasDerivAt (fun s ↦ f (ray F H s)) (inner ℝ (response f F) H) 0 := by
    have h₁ := (hf.hasGradient F).hasFDerivAt
    rw [← zero_smul ℝ H] at h₁
    rw [← InnerProductSpace.toDual_apply_apply]
    apply h₁.comp_hasDerivAt (f := fun s ↦ s • H)
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const H
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [smul_eq_mul, zero_add, ray_zero]
  exact (inv_mul_le_iff₀ (show 0 < s from hs)).mpr (h s (le_of_lt hs))

private theorem lower_est (hf : HasLever f d) (hg : Dummy f t g)
    {C : Matrix κ ι ℂ} (ht : HotBound g t (Matrix.fromCols C 1)) (F : Frame ι) :
    let A := C * (F : mat)
    (A * (response f F - t • 1).val * Aᴴ).PosSemidef := by
  apply compressed_positive
  intro H hh hw
  have hi := test_deriv hf F (-H) (-t * H.tr) (fun s hs ↦
    (hg.compress_hot ht F H hh hw hs).trans (by apply le_of_eq; ring))
  rw [inner_neg_right] at hi
  rw [inner_sub_left, real_inner_smul_left, real_inner_comm H 1, Herm.inner_one]
  linarith

private theorem upper_est (hf : HasLever f d) (hg : Dummy f t g)
    {C : Matrix ι κ ℂ} (ht : ColdBound g t (Matrix.fromRows C 1)) (F : Frame ι) :
    let A := (F : mat)⁻¹ * C
    (Aᴴ * (t • 1 - response f F).val * A).PosSemidef := by
  intro A
  convert compressed_positive _ Aᴴ _ using 1
  · rw [Matrix.conjTranspose_conjTranspose]
  intro H hh hw
  rw [inner_sub_left, real_inner_smul_left, real_inner_comm H 1, Herm.inner_one, sub_nonneg]
  exact test_deriv hf F H _ (fun s hs ↦
    (hg.compress_cold ht F H hh hw hs).trans (by apply le_of_eq; ring))

private theorem bounds (hf : HasLever f d) (F : Frame ι) :
    (response f F).val.PosSemidef ∧ (d • 1 - response f F).val.PosSemidef := by
  obtain ⟨_,_,g,h,hg,hh,_,hc,_,_,hd,_⟩ := id hf
  constructor
  · apply (Matrix.IsUnit.posSemidef_star_right_conjugate_iff F.isUnit).mp
    simpa only [one_mul, zero_smul, sub_zero, Matrix.star_eq_conjTranspose] using
      lower_est hf hg hc F
  · apply (Matrix.IsUnit.posSemidef_star_left_conjugate_iff (F⁻¹).isUnit).mp
    simpa only [mul_one, Matrix.GeneralLinearGroup.coe_inv, Matrix.star_eq_conjTranspose] using
      upper_est hf hh hd F

public theorem responseTheorems : ResponseTheorems where
  hasGradient := HasLever.hasGradient
  bounds := bounds
  lower hf hg ht := lower_est hf hg ht
  upper hf hg ht := upper_est hf hg ht

end OAI.Probability.Langlands.Cov
