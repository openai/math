module

public import OAI.Yamabe.TorusCap.Boundary.CollarGaugeTraceData
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Sobolev.Domain
import OAI.Yamabe.TorusCap.Boundary.CollarGaugeOutputJets
import OAI.Yamabe.Manifolds.Smooth.LinearMaps

namespace OAI

set_option autoImplicit false
public section

noncomputable section
namespace Yamabe.TorusCap.Boundary.Collar
open RestrictionCalculus
open Yamabe.Manifolds Yamabe.Monopole

open Gauge Sobolev OAI.Yamabe.Boundary

venues X EX
include EX
variable [CompactSpace X] [DimensionLEFour EX]

variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} {q : Equation X}
variable {m : ℕ} [HighOrder m] {i : ℕ}

variable (ht : t.Regular) (hB : B.Compatible t)
include ht hB

section

omit [MeasurableSpace X] [BorelSpace X]

theorem regGerm_outputLocal (x : OutputSpace B.bundle m) : Jet.SobolevGerm m t.side
    (outputLocal t B x) :=
  regGerm_of_rep ht (hB.push SpinGaugeGroup.out) x packOut
    (Filter.Eventually.of_forall (congrFun (outputLocal_rep x)))

theorem outputJets_coef (hi : i < m) (x : OutputSpace B.bundle m) :
    (outputJets t B m i x).coef = Jet.coeff t.side (outputLocal t B x) i :=
  outputJets_spec ht hB hi x

theorem outputJets_eval_zero (x : OutputSpace B.bundle m) :
    (outputJets t B m 0 x).eval = (fun y => outputLocal t B x (0,y)) :=
  eval_of_coef (regGerm_outputLocal ht hB x) (outputJets_coef ht hB level_pos x)

theorem outputJets_surjective :
    Function.Surjective
      (fun x => fun i : Fin m => outputJets t B m i x) :=
  surjective_mapped_jets ht (hB.push SpinGaugeGroup.out) Function.surjective_id packOut
    (fun x i => outputJets_eq ht hB i.isLt x)

theorem regGerm_lieLocal (x : B.bundle.gaugeAlgebraBundle.SobolevSections m) :
    Jet.SobolevGerm m t.side (lieLocal t B x) :=
  FramedBundle.regGerm ht (hB.push SpinGaugeGroup.adGauge) x

theorem lieJets_coef (hi : i < m) (x : B.bundle.gaugeAlgebraBundle.SobolevSections m) :
    (lieJets t B m i x).coef = Jet.coeff t.side (lieLocal t B x) i :=
  FramedBundle.coef_normalJet ht (hB.push SpinGaugeGroup.adGauge) hi x

theorem lieJets_eval_zero (x : B.bundle.gaugeAlgebraBundle.SobolevSections m) :
    (lieJets t B m 0 x).eval = (fun y => lieLocal t B x (0,y)) :=
  eval_of_coef (regGerm_lieLocal ht hB x) (lieJets_coef ht hB level_pos x)

theorem lieJets_surjective :
    Function.Surjective
      (fun x => fun i : Fin m => lieJets t B m i x) :=
  surjective_jets ht (hB.push SpinGaugeGroup.adGauge)

theorem lieTrace_eval (x : B.bundle.gaugeAlgebraBundle.SobolevSections m) :
    (lieTrace t B m x).eval = liePointwiseTrace t B x :=
  lieJets_eval_zero ht hB x

theorem lieTrace_surjective : Function.Surjective (lieTrace t B m) :=
  FramedBundle.surjective_boundaryTrace ht (hB.push SpinGaugeGroup.adGauge)

theorem regGerm_cutMatrix (x : SobolevGaugeGroup B.bundle m) : Jet.SobolevGerm m t.side
    (cutMatrix t B x) := by
  rw [cutMatrix_rep]
  exact FramedBundle.regGerm ht (hB.push box) x.matrix

theorem gaugeJets_coef (hi : i < m) (x : SobolevGaugeGroup B.bundle m) :
    (gaugeJets t B m i x).coef = Jet.coeff t.side (cutMatrix t B x) i :=
  gaugeJets_spec ht hB hi x

theorem gaugeJets_eval_zero (x : SobolevGaugeGroup B.bundle m) :
    (gaugeJets t B m 0 x).eval = (fun y => (SpinGaugeGroup.pos (gaugePointwiseTrace t B x y) : Spinor →L[ℝ] Spinor)) :=
  eval_of_coef (regGerm_cutMatrix ht hB x) (gaugeJets_coef ht hB level_pos x)

theorem smooth_gaugeJets (hi : i < m) : Smooth ⊤ (gaugeJets t B m i) := by
  rw [gaugeJets_eq ht hB hi]
  exact SobolevGaugeGroup.smooth_matrix.clm ((B.push box).normalJet t m i)

end

end Yamabe.TorusCap.Boundary.Collar

end
end
end OAI
