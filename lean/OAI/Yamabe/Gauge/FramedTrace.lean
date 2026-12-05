module
public import OAI.Yamabe.Gauge.TraceHomomorphism
public import OAI.Yamabe.TorusCap.Boundary.CollarGaugeTraceData
import OAI.Yamabe.TorusCap.Boundary.CollarGaugeTrace
import OAI.Yamabe.TorusCap.Boundary.CollarCut

namespace OAI

/-! # Gauge trace along a framing -/

public section
noncomputable section
namespace Yamabe.Gauge

open Manifolds Sobolev Monopole TorusCap.Boundary.Collar
open scoped Yamabe.NormedInstances

sobModels X E
variable [CompactSpace X]
variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} [Fact (B.bundle.Regular ⊤)]
variable (ht : t.Regular) (hb : B.Compatible t)
include E ht hb
variable {m : ℕ} [HighOrder m]

omit [Fact (B.bundle.Regular ⊤)] in
private lemma eval_jetsG (g : SobolevGaugeGroup B.bundle m) (y : Tor3)
    (k : Monopole.GaugeGroup) (hk : SpinGaugeGroup.gauge k = gaugePointwiseTrace t B g y) :
    (gaugeJets t B m 0 g).eval y = GaugeTrace.rep k := by
  borelize X
  simp only [gaugeJets_eval_zero ht hb, ← hk, SpinGaugeGroup.pos_gauge, GaugeTrace.rep]

omit [Fact (B.bundle.Regular ⊤)] in
private lemma mat_eq (g : SobolevGaugeGroup B.bundle m) (u : GaugeTrace m)
    (hu : ∀ y, SpinGaugeGroup.gauge (u y) = gaugePointwiseTrace t B g y) :
    u.matrix = gaugeJets t B m 0 g :=
  Boundary.Trace.ext_eval (fun y => (u.eval_mat y).trans
    (eval_jetsG ht hb g y (u y) (hu y)).symm)

private lemma exists_trace :
    ∃ f : SobolevGaugeGroup B.bundle m →G GaugeTrace m, ∀ g y, SpinGaugeGroup.gauge (f g y) = gaugePointwiseTrace t B g y := by
  borelize X
  let val (g : SobolevGaugeGroup B.bundle m) y := SpinGaugeGroup.vert (gaugePointwiseTrace t B g y)
  have hv (g : SobolevGaugeGroup B.bundle m) y : SpinGaugeGroup.gauge (val g y) = gaugePointwiseTrace t B g y :=
    SpinGaugeGroup.gauge_vert_of_rot_eq_one (by
      rw [gaugePointwiseTrace, gaugeLocal, map_mul, map_mul, map_inv, SobolevGaugeGroup.rot, mul_one, inv_mul_cancel])
  let f (g : SobolevGaugeGroup B.bundle m) : GaugeTrace m :=
    ⟨val g, gaugeJets t B m 0 g, funext fun y => eval_jetsG ht hb g y _ (hv g y)⟩
  have hf (g : SobolevGaugeGroup B.bundle m) y : SpinGaugeGroup.gauge (f g y) = gaugePointwiseTrace t B g y := hv g y
  refine ⟨{
    toFun := f
    map_one' := GaugeTrace.ext fun y => SpinGaugeGroup.gauge_injective ?_
    map_mul' g h := GaugeTrace.ext fun y => SpinGaugeGroup.gauge_injective ?_
    smooth' := ?_
  }, hf⟩
  · rw [GaugeTrace.one_apply, map_one, hf, gaugePointwiseTrace, gaugeLocal, SobolevGaugeGroup.val_one,
      Pi.one_apply, mul_one, inv_mul_cancel]
  · rw [GaugeTrace.mul_apply, map_mul, hf, hf, hf]
    exact congrFun (gaugeLocal_mul t B g h) (0,y)
  · apply GaugeTrace.smooth_iff.mpr
    rw [funext fun g => mat_eq ht hb g _ (hf g)]
    exact smooth_gaugeJets ht hb (by have := high_order m; omega)

/-- Boundary gauge is restriction in the framing (combined-group picture). -/
lemma comb_gaugeTrace (g : SobolevGaugeGroup B.bundle m) (y : Tor3) :
    SpinGaugeGroup.gauge (gaugeTrace t B m g y) = gaugePointwiseTrace t B g y :=
  Classical.epsilon_spec (exists_trace ht hb (m := m)) g y

lemma gaugeTrace_apply (g : SobolevGaugeGroup B.bundle m) (y : Tor3) :
    gaugeTrace t B m g y = SpinGaugeGroup.vert (gaugePointwiseTrace t B g y) := by
  rw [← comb_gaugeTrace ht hb, SpinGaugeGroup.vert_gauge]

lemma mat_gaugeTrace (g : SobolevGaugeGroup B.bundle m) :
    (gaugeTrace t B m g).matrix = gaugeJets t B m 0 g :=
  mat_eq ht hb g _ (comb_gaugeTrace ht hb g)

variable (m)

/-- The derivative at the identity is the linear trace on gauge Lie algebras. -/
lemma dLie_gaugeTrace : (gaugeTrace t B m).dLie = lieTrace t B m := by
  borelize X
  apply SmoothGroupHom.dLie_unique
  intro ξ
  apply GaugeTrace.ext
  intro y
  apply SpinGaugeGroup.gauge_injective
  rw [comb_gaugeTrace ht hb, GaugeTrace.exp_apply, lieTrace_eval ht hb, SmoothGroupHom.map_exp, SpinGaugeGroup.dLie_gauge]
  exact congrFun (gaugeLocal_exp t B (show B.bundle.gaugeAlgebraBundle.SobolevSections m from ξ)) (0,y)

end Yamabe.Gauge

end

end

end OAI
