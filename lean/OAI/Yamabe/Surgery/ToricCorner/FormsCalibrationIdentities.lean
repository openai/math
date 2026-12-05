module

public import OAI.Yamabe.Surgery.ToricCorner.FormsCalibration
public import OAI.Yamabe.Surgery.BlockPointAreaProduct
import OAI.Yamabe.Surgery.ToricCorner.FormsExterior
import OAI.Yamabe.Surgery.CoframeWedgeGeometry
import OAI.Yamabe.Surgery.CalibrationBasic

namespace OAI

public section

open scoped Matrix
namespace Yamabe.Surgery.ToricCorner

open FrameCalculus

open Manifolds ProductGeometry Filter Topology

variable {f : Vec → MetricCoefficients} {p : Vec} {A : Mat}

private lemma area_eval (h : (f p).IsPositive) (v : Fin 2 → CornerTangent) :
    (signedCalibration f p).area v = momentumComponent (v 0) ⬝ᵥ angularComponent (v 1) - momentumComponent (v 1) ⬝ᵥ angularComponent (v 0) := by
  change complexArea (f p).firstForm v + complexArea (f p).secondForm v = _
  rw [complexArea_apply, complexArea_apply]
  exact area_piece h (fun _ => v 0) (fun _ => v 1)

theorem signedCalibration_area (h : (f p).IsPositive) :
    (signedCalibration f p).area = productArea Cyl.area Cyl.area := by
  ext1 v
  rw [area_eval h, productArea_apply, Cyl.area, Alternating.scalarWedge_one_one, Alternating.scalarWedge_one_one]
  simp only [dotProduct, Fin.sum_univ_two]
  rw [add_sub_add_comm]
  rfl

theorem signedCalibration_g (h : (f p).IsPositive) (v w : CornerTangent) :
    (signedCalibration f p).metric v w = momentumComponent v ⬝ᵥ ((f p).matrix *ᵥ momentumComponent w) + angularComponent v ⬝ᵥ ((f p).matrix⁻¹ *ᵥ angularComponent w) := by
  change complexGram (f p).firstForm v w + complexGram (f p).secondForm v w = _
  rw [complexGram_apply, complexGram_apply]
  exact metric_piece h (fun _ => v) (fun _ => w)

theorem signedCalibration_g_fst (h : (f p).IsPositive) (v : ℝ × ℝ) :
    (signedCalibration f p).metric (v,0) (v,0) = (f p).matrix 0 0 * v.1 ^ 2 + (f p).matrix⁻¹ 0 0 * v.2 ^ 2 := by
  rw [signedCalibration_g h]
  simp [momentumComponent, angularComponent, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem signedCalibration_g_snd (h : (f p).IsPositive) (v : ℝ × ℝ) :
    (signedCalibration f p).metric (0,v) (0,v) = (f p).matrix 1 1 * v.1 ^ 2 + (f p).matrix⁻¹ 1 1 * v.2 ^ 2 := by
  rw [signedCalibration_g h]
  simp [momentumComponent, angularComponent, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem signedCalibration_pull (hA : A.det ≠ 0) (hf : DifferentiableAt ℝ f (A *ᵥ p))
    (hg : (f (A *ᵥ p)).IsPositive) (M : CornerTangent →L[ℝ] CornerTangent)
    (hm : ∀ v, momentumComponent (M v) = A *ᵥ momentumComponent v)
    (ht : ∀ v, Aᵀ *ᵥ angularComponent (M v) = angularComponent v) :
    signedCalibration (pullCoord A f) p = (signedCalibration f (A *ᵥ p)).pull M := by
  have h : IsChange A M := ⟨hA,hm,ht⟩
  have hg' : (pullCoord A f p).IsPositive := hg.pull hA
  refine SignedCalibration.ext ?_ (hg.pull_weight hA) ?_ ?_ ?_
  · refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    change (signedCalibration (pullCoord A f) p).metric v w = (signedCalibration f (A *ᵥ p)).metric (M v) (M w)
    rw [signedCalibration_g hg', signedCalibration_g hg, h.tp_tp, h.tq_tq]
    rfl
  · change pform (slopeVec (pullCoord A f) p) = Alternating.pull M (pform (slopeVec f (A *ᵥ p)))
    rw [slopeVec_pull hA hf hg, h.pform_pull]
  · ext1 v
    change (signedCalibration (pullCoord A f) p).area v = (signedCalibration f (A *ᵥ p)).area (fun i => M (v i))
    rw [area_eval hg', area_eval hg, h.tp_tq, h.tp_tq]
  · simp only [signedCalibration, SignedCalibration.pull, SignedCalibration.phaseClass_ofFrame, image_pull_phaseOrbit]
    rw [defectVec_pull hf, curlVec_pull hf, pullCoord, h.beta_pull hg, h.nPiece_pull hg]
    have hz : ‖((A.det / |A.det| : ℝ) : ℂ)‖ = 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_abs,
        div_self (abs_ne_zero.mpr hA)]
    rw [← Complex.coe_smul, ← Complex.coe_smul (A.det / |A.det|)]
    exact phaseOrbit_smul _ _ hz

private lemma signedCalibration_reflect (f : Vec → MetricCoefficients) (p : Vec) :
    (signedCalibration f p).pull reflect = (signedCalibration f p).flip := by
  simp only [signedCalibration, SignedCalibration.pull_ofFrame, SignedCalibration.flip_ofFrame, reflect_frameE, reflect_frameF,
    reflect_pform, reflect_nPiece]

theorem signedCalibration_flip_pull (hA : A.det ≠ 0) (hf : DifferentiableAt ℝ f (A *ᵥ p))
    (hg : (f (A *ᵥ p)).IsPositive) (M : CornerTangent →L[ℝ] CornerTangent)
    (hm : ∀ v, momentumComponent (M v) = A *ᵥ momentumComponent v)
    (ht : ∀ v, Aᵀ *ᵥ angularComponent (M v) = -angularComponent v) :
    signedCalibration (pullCoord A f) p = ((signedCalibration f (A *ᵥ p)).pull M).flip := by
  rw [signedCalibration_pull hA hf hg (reflect ∘L M), SignedCalibration.pull_comp, signedCalibration_reflect, SignedCalibration.pull_flip]
  · simpa only [ContinuousLinearMap.comp_apply, tp_reflect]
  · intro v
    rw [ContinuousLinearMap.comp_apply, tq_reflect, Matrix.mulVec_neg, ht, neg_neg]

end Yamabe.Surgery.ToricCorner

end
end OAI
