module

public import OAI.Yamabe.Surgery.ToricCorner.FormsCoefficients
public import OAI.Yamabe.Surgery.CoframeWedgeCalculus

namespace OAI

@[expose] public section

noncomputable section
open scoped Matrix
namespace Yamabe.Surgery.ToricCorner.FrameCalculus

open Manifolds

variable {d : MetricCoefficients}

lemma beta_frame (hg : d.IsPositive) :
    d.z0 ⋏ᵢ d.z1 = Real.sqrt d.matrix.det • (d.firstForm ⋏ᵢ d.secondForm) := by
  rw [z0_frame hg, z1_frame hg, hg.sqrt_det]
  blade

lemma frame_beta (hg : d.IsPositive) :
    d.firstForm ⋏ᵢ d.secondForm = (Real.sqrt d.matrix.det)⁻¹ • (d.z0 ⋏ᵢ d.z1) := by
  rw [beta_frame hg, inv_smul_smul₀ (Real.sqrt_pos.mpr hg.det_pos).ne']

lemma dpdp_frame (hg : d.IsPositive) :
    dp₀ ⋏ᵣ dp₁ = (Real.sqrt d.matrix.det)⁻¹ • (rePart d.firstForm ⋏ᵣ rePart d.secondForm) := by
  rw [eq_inv_smul_iff₀ (Real.sqrt_pos.mpr hg.det_pos).ne', hg.sqrt_det, MetricCoefficients.firstForm, MetricCoefficients.secondForm]
  blade

namespace IsChange

variable {A : Mat} {M : CornerTangent →L[ℝ] CornerTangent} (h : IsChange A M)
include h

lemma dpdp_pull : Alternating.pull M (dp₀ ⋏ᵣ dp₁) = A.det • (dp₀ ⋏ᵣ dp₁) := by
  rw [Alternating.pull_scalarWedge, h.dp₀_pull, h.dp₁_pull, Matrix.det_fin_two]
  blade

lemma zz_pull (d : MetricCoefficients) :
    (d.pull A).z0 ⋏ᵢ (d.pull A).z1 = A.det • Alternating.pull M (d.z0 ⋏ᵢ d.z1) := by
  rw [h.z0_pull, h.z1_pull, pull_complexWedge, Matrix.det_fin_two]
  blade

lemma beta_pull (hg : d.IsPositive) :
    (d.pull A).firstForm ⋏ᵢ (d.pull A).secondForm =
    (A.det / |A.det|) • Alternating.pull M (d.firstForm ⋏ᵢ d.secondForm) := by
  rw [frame_beta (hg.pull h.unit), h.zz_pull, frame_beta hg, Alternating.pull_smul,
    MetricCoefficients.pull_det, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    mul_inv_rev, smul_smul, smul_smul]
  congr 1
  ring

lemma curlPiece_pull (d : MetricCoefficients) (b : Vec) :
    (d.pull A).curlPiece (A.det • (Aᵀ *ᵥ b)) =
    (A.det / |A.det|) • Alternating.pull M (d.curlPiece b) := by
  rw [MetricCoefficients.curlPiece, MetricCoefficients.curlPiece, Alternating.pull_smul, Alternating.pull_scalarWedge,
    h.dpdp_pull, Alternating.scalarWedge_smul_left, h.curl_tail_pull, Alternating.scalarWedge_smul_right,
    MetricCoefficients.pull_det, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    mul_inv_rev, smul_smul, smul_smul (Real.sqrt d.matrix.det)⁻¹, smul_smul]
  congr 1
  ring

lemma nPiece_pull (hg : d.IsPositive) (a b : Vec) :
    (d.pull A).nPiece (Aᵀ *ᵥ a) (A.det • (Aᵀ *ᵥ b)) =
    (A.det / |A.det|) • Alternating.pull M (d.nPiece a b) := by
  rw [MetricCoefficients.nPiece, MetricCoefficients.nPiece, h.pform_pull, h.beta_pull hg, h.curlPiece_pull,
    Alternating.scalarWedge_smul_right, Alternating.pull_add, Alternating.pull_scalarWedge, smul_add]

end IsChange

lemma reflect_curlPiece (d : MetricCoefficients) (b : Vec) :
    Alternating.pull reflect (d.curlPiece b) = conjPart (d.curlPiece b) := by
  rw [MetricCoefficients.curlPiece, Alternating.pull_smul, Alternating.pull_scalarWedge, Alternating.pull_scalarWedge,
    reflect_dp₀, reflect_dp₁, Alternating.pull_sub, Alternating.pull_smul, Alternating.pull_smul,
    reflect_z0, reflect_z1,
    conjPart_smul_real, conjPart_swedge, conjPart_sub,
    conjPart_smul_real, conjPart_smul_real]

lemma reflect_nPiece (d : MetricCoefficients) (a b : Vec) :
    Alternating.pull reflect (d.nPiece a b) = conjPart (d.nPiece a b) := by
  rw [MetricCoefficients.nPiece, Alternating.pull_add, reflect_curlPiece, Alternating.pull_scalarWedge, reflect_pform,
    pull_complexWedge, reflect_frameE, reflect_frameF,
    conjPart_add, conjPart_swedge, conjPart_complexWedge]

end Yamabe.Surgery.ToricCorner.FrameCalculus

end

end

end OAI
