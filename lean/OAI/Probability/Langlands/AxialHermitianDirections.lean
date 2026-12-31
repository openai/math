module

public import OAI.Probability.Langlands.CovarianceOuterProducts
public import OAI.Probability.Langlands.Cov.Invariance
import OAI.Probability.Langlands.Cov.Hot
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Axial Hermitian directions
-/

@[expose] public section

noncomputable section
open scoped Matrix InnerProductSpace

namespace OAI.Probability.Langlands

variable {ι : Type*} [Fintype ι]

namespace Herm
open Cov

lemma span_square : Submodule.span ℝ (Set.range (square (ι := ι))) = ⊤ := by
  classical
  rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro H h
  rw [Submodule.mem_bot]
  apply Herm.ext
  apply (Matrix.toLpLin 2 2).injective
  rw [val_zero, map_zero]
  have hs : (Matrix.toLpLin 2 2 H.val).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr H.2
  refine hs.inner_map_self_eq_zero.mp fun x ↦ ?_
  rw [hs, ← hs.coe_re_inner_self_apply]
  have hh := h (square x) (Submodule.subset_span (Set.mem_range_self _))
  rw [real_inner_comm, inner_square] at hh
  exact Complex.ofReal_eq_zero.mpr hh

lemma axial_span {e : Vec ι} (he : ‖e‖ = 1) (H : Herm ι) :
    H - ⟪square e, H⟫_ℝ • square e ∈
      Submodule.span ℝ {M | ∃ y z, ⟪e, y⟫_ℂ = 0 ∧ cross y z = M} := by
  let S := Submodule.span ℝ {M | ∃ y z, ⟪e, y⟫_ℂ = 0 ∧ cross y z = M}
  change _ ∈ S
  have h : H ∈ Submodule.span ℝ (Set.range square) := by rw [span_square]; exact Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨x, rfl⟩ := hx
    rw [inner_square_square, ← square_smul]
    let y := x - ⟪e, x⟫_ℂ • e
    have hy : ⟪e, y⟫_ℂ = 0 := by
      unfold y
      rw [inner_sub_right, inner_smul_right,
        inner_self_eq_one_of_norm_eq_one he, mul_one, sub_self]
    nth_rw 1 [show x = y + ⟪e, x⟫_ℂ • e from (sub_add_cancel ..).symm]
    rw [square_add, add_right_comm, add_sub_cancel_right]
    apply S.add_mem
    · rw [← S.smul_mem_iff (show (2 : ℝ) ≠ 0 by norm_num), ← cross_self]
      exact Submodule.subset_span ⟨_, _, hy, rfl⟩
    · exact Submodule.subset_span ⟨_, _, hy, rfl⟩
  | zero => simp
  | add M N _ _ h k =>
    rw [inner_add_right, add_smul, add_sub_add_comm]
    exact S.add_mem h k
  | smul c M _ h =>
    rw [real_inner_smul_right, mul_smul, ← smul_sub]
    exact S.smul_mem _ h

lemma idempotent_square {e : Vec ι} (he : ‖e‖ = 1) :
    IsIdempotentElem (square e).val := by
  classical
  rw [IsIdempotentElem]
  apply (Matrix.toLpLin 2 2).injective
  refine LinearMap.ext fun x ↦ ?_
  rw [Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply, square_apply,
    square_apply, inner_smul_right, inner_self_eq_one_of_norm_eq_one he, mul_one]

lemma square_mul_square {x y : Vec ι} (h : ⟪x, y⟫_ℂ = 0) :
    (square x).val * (square y).val = 0 := by
  classical
  apply (Matrix.toLpLin 2 2).injective
  refine LinearMap.ext fun z ↦ ?_
  rw [Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply, square_apply,
    square_apply, inner_smul_right, h]
  simp

lemma val_square_ev [DecidableEq ι] (F : Frame ι) (x : Vec ι) :
    (square (ev F x)).val = F.val * (square x).val * F.valᴴ := by
  rw [val_square, ofLp_ev, val_square, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.star_mulVec]

end Herm

namespace Cov
variable [DecidableEq ι]

lemma exp_square_val {e : Vec ι} (he : ‖e‖ = 1) (t : ℝ) :
    (exp (t • Herm.square e)).val =
      1 + (Real.exp (2*t) - 1) • (Herm.square e).val :=
  val_exp_idempotent _ (Herm.idempotent_square he) t

lemma val_exp_square_frame {e : Vec ι} (he : ‖e‖ = 1) (t : ℝ) :
    (exp (t • Herm.square e)).frame.val =
      1 + (Real.exp t - 1) • (Herm.square e).val := by
  rw [Point.coe_frame, root, pow, log_exp, smul_smul, exp_square_val he]
  ring_nf

lemma ev_exp_square_frame_apply {e : Vec ι} (he : ‖e‖ = 1) (t : ℝ) (x : Vec ι) :
    ev (exp (t • Herm.square e)).frame x =
      x + (Real.exp t - 1) • ⟪e, x⟫_ℂ • e := by
  rw [ev, val_exp_square_frame he, map_add, ← Complex.coe_smul, map_smul,
    Matrix.toLpLin_one, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
    Herm.square_apply, Complex.coe_smul]

lemma ev_exp_square_frame_self {e : Vec ι} (he : ‖e‖ = 1) (t : ℝ) :
    ev (exp (t • Herm.square e)).frame e = Real.exp t • e := by
  rw [ev_exp_square_frame_apply he, inner_self_eq_one_of_norm_eq_one he, one_smul,
    sub_smul, one_smul, add_sub_cancel]

lemma ev_exp_square_frame_orth {e x : Vec ι} (he : ‖e‖ = 1) (hx : ⟪e, x⟫_ℂ = 0) (t : ℝ) :
    ev (exp (t • Herm.square e)).frame x = x := by
  rw [ev_exp_square_frame_apply he, hx, zero_smul, smul_zero, add_zero]

lemma rotate_square {U : Frame ι} (h : U • (1 : Point ι) = (1 : Point ι)) (x : Vec ι) (t : ℝ) :
    U • exp (t • Herm.square x) = exp (t • Herm.square (ev U x)) := by
  apply log_injective
  apply Herm.ext
  rw [log_of_fix_one _ h, log_exp, log_exp, Herm.val_smul, Herm.val_smul,
    Matrix.mul_smul, Matrix.smul_mul, Herm.val_square_ev]

lemma exists_ev_of_isometry (e : Vec ι →ₗᵢ[ℂ] Vec ι) :
    ∃ U : Frame ι, U • (1 : Point ι) = (1 : Point ι) ∧ ev U = e.toLinearMap := by
  obtain ⟨M, h⟩ := Matrix.toEuclideanLin.surjective e.toLinearMap
  have hl : Mᴴ * M = 1 := by
    apply (Matrix.toLpLin 2 2).injective
    rw [Matrix.toLpLin_mul 2 2 2, Matrix.toLpLin_one]
    change Mᴴ.toEuclideanLin ∘ₗ M.toEuclideanLin = LinearMap.id
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, h]
    refine LinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    exact e.inner_map_map ..
  have hr := mul_eq_one_comm.mp hl
  refine ⟨⟨M, Mᴴ, hr, hl⟩, Point.ext ?_, h⟩
  rw [Point.val_smul, Point.val_one, mul_one]
  exact hr

lemma exists_rotate {x y : Vec ι} (h : ‖x‖ = ‖y‖) :
    ∃ U : Frame ι, U • (1 : Point ι) = (1 : Point ι) ∧ ev U x = y := by
  by_cases hx : x = 0
  · rw [hx, norm_zero, eq_comm, norm_eq_zero] at h
    exact ⟨1, one_smul .., by simp [hx, h]⟩
  let f := LinearEquiv.toSpanNonzeroSingleton ℂ _ x hx
  let e : (ℂ ∙ x) →ₗᵢ[ℂ] Vec ι :=
    ⟨f.symm.toLinearMap.smulRight y, by
      intro v
      obtain ⟨c, rfl⟩ := f.surjective v
      change ‖f.symm (f c) • y‖ = ‖c • x‖
      rw [f.symm_apply_apply, norm_smul, norm_smul, h]⟩
  obtain ⟨U, hU, he⟩ := exists_ev_of_isometry e.extend
  refine ⟨U, hU, ?_⟩
  have ha : (f 1 : Vec ι) = x := one_smul ℂ _
  rw [← ha, he]
  refine (e.extend_apply _).trans ?_
  change f.symm (f 1) • y = y
  rw [f.symm_apply_apply, one_smul]

lemma star_of_fix_one {U : Frame ι} (h : U • (1 : Point ι) = (1 : Point ι)) :
    star U = U⁻¹ := by
  refine inv_eq_of_mul_eq_one_right (Units.ext ?_) |>.symm
  have k := congrArg Point.val h
  rw [Point.val_smul, Point.val_one, mul_one] at k
  exact k

end Cov

end OAI.Probability.Langlands
