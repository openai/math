module

public import OAI.Yamabe.Surgery.ToricCorner.FormsExterior
public import OAI.Yamabe.Surgery.CalibrationBounds
public import OAI.Yamabe.Surgery.ToricCorner.FormsCalibrationIdentities
public import OAI.Yamabe.Surgery.CalibrationAlmostKahlerData
import OAI.Yamabe.Surgery.CalibrationTorsion

namespace OAI

@[expose] public section

noncomputable section
open scoped Matrix
namespace Yamabe.Surgery.ToricCorner.FrameCalculus

open Manifolds

variable {f : Vec → MetricCoefficients} {p : Vec}

lemma e_bound (f : Vec → MetricCoefficients) (p : Vec) :
    UnitBallBound (signedCalibration f p).metric 1 (f p).firstForm :=
  UnitBallBound.complexGram_left (f p).firstForm (f p).secondForm

lemma f_bound (f : Vec → MetricCoefficients) (p : Vec) :
    UnitBallBound (signedCalibration f p).metric 1 (f p).secondForm :=
  UnitBallBound.complexGram_right (f p).firstForm (f p).secondForm

lemma pform_bound (h : (f p).IsPositive) (a : Vec) :
    UnitBallBound (signedCalibration f p).metric (2 * (f p).angularNorm a) (pform a) := by
  rw [pform_frame h]
  exact (((e_bound f p).rePart.smul _).add ((f_bound f p).rePart.smul _)).mono
    (by rw [mul_one, mul_one, two_mul]; exact add_le_add (h.first_le_angularNorm a) (h.second_le_angularNorm a))

lemma tail_bound (h : (f p).IsPositive) (b : Vec) :
    UnitBallBound (signedCalibration f p).metric (2 * (f p).angularNorm b)
      ((Real.sqrt (f p).matrix.det)⁻¹ • (b 0 • (f p).z1 - b 1 • (f p).z0)) := by
  rw [curl_tail_frame h]
  exact (((f_bound f p).smul _).sub ((e_bound f p).smul _)).mono
    (by rw [mul_one, mul_one, two_mul]; exact add_le_add (h.first_le_angularNorm b) (h.second_le_angularNorm b))

lemma curl_bound (h : (f p).IsPositive) :
    UnitBallBound (signedCalibration f p).metric (12 * normalizedCurl f p) ((f p).curlPiece (curlVec f p)) := by
  rw [MetricCoefficients.curlPiece, ← Alternating.scalarWedge_smul_right, dpdp_frame h]
  apply ((((e_bound f p).rePart.swedge (f_bound f p).rePart).smul _).swedge (tail_bound h _)).mono
  rw [abs_of_nonneg (by positivity), normalizedCurl]
  apply le_of_eq
  norm_num [Nat.choose]
  ring

lemma p_beta_bound (h : (f p).IsPositive) (a : Vec) :
    UnitBallBound (signedCalibration f p).metric (12 * (f p).angularNorm a)
      (pform a ⋏ᵣ ((f p).firstForm ⋏ᵢ (f p).secondForm)) := by
  apply ((pform_bound h a).swedge ((e_bound f p).complexWedge (f_bound f p))).mono
  apply le_of_eq
  norm_num [Nat.choose]
  ring

lemma n_bound (h : (f p).IsPositive) :
    UnitBallBound (signedCalibration f p).metric (12 * (normalizedCurl f p + defectNorm f p)) ((f p).nPiece (defectVec f p) (curlVec f p)) := by
  rw [mul_add, add_comm]
  exact (p_beta_bound h (defectVec f p)).add (curl_bound h)

lemma bare_bound (h : (f p).IsPositive) :
    UnitBallBound (signedCalibration f p).metric (12 * (normalizedCurl f p + defectNorm f p + logWeightGradientNorm f p))
      ((f p).nPiece (defectVec f p) (curlVec f p) -
       (pform (slopeVec f p) ⋏ᵣ ((f p).firstForm ⋏ᵢ (f p).secondForm))) := by
  rw [mul_add]
  exact (n_bound h).sub (p_beta_bound h (slopeVec f p))

end Yamabe.Surgery.ToricCorner.FrameCalculus

end
end
end OAI

namespace OAI

public section

open scoped Matrix
namespace Yamabe.Surgery.ToricCorner

open FrameCalculus

private lemma scale {x : ℝ} (h : 0 ≤ 12 * x) : 2 * (12 * x) ≤ 10000 * x := by linarith

private lemma recipe (f : Vec → MetricCoefficients) (p : Vec) :
    signedCalibration f p =
      SignedCalibration.ofFrame (f p).firstForm (f p).secondForm (f p).weight (pform (slopeVec f p))
        ((f p).nPiece (defectVec f p) (curlVec f p)) := rfl

variable {f : Vec → MetricCoefficients} {p : Vec}

theorem signedCalibration_tau_p (h : (f p).IsPositive) :
    (signedCalibration f p).torsion.p ≤ 10000 * normalizedCurl f p := by
  have hb := curl_bound h
  refine le_trans (SignedCalibration.torsion_p_le (recipe f p) (complex (pform (defectVec f p))) ?_) (scale hb.nonneg)
  rw [complexWedge_complex_left, MetricCoefficients.nPiece, add_sub_cancel_left]
  exact hb

theorem signedCalibration_tau_norm (h : (f p).IsPositive) :
    (signedCalibration f p).torsion.norm ≤ 10000 * (normalizedCurl f p + defectNorm f p) := by
  have hb := n_bound h
  exact (SignedCalibration.torsion_norm_le (recipe f p) hb).trans (scale hb.nonneg)

theorem signedCalibration_tau_bare (h : (f p).IsPositive) :
    (signedCalibration f p).torsion.bare ≤ 10000 * (normalizedCurl f p + defectNorm f p + logWeightGradientNorm f p) := by
  have hb := bare_bound h
  exact (SignedCalibration.torsion_bare_le (recipe f p) hb).trans (scale hb.nonneg)

end Yamabe.Surgery.ToricCorner

end
end OAI
