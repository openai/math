module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.JetGeneration
public import OAI.NumberTheory.Transcendence.IteratedPeriods.KummerSeed
public import OAI.NumberTheory.Transcendence.IteratedPeriods.KummerPairTests
public import OAI.Analysis.Nash.Theory
import OAI.NumberTheory.Transcendence.IteratedPeriods.TensorVariationRules
import OAI.NumberTheory.Transcendence.IteratedPeriods.LocalHodgeFrames
public import OAI.NumberTheory.Transcendence.Schanuel.Flags.Arcs
import OAI.NumberTheory.Transcendence.Schanuel.Osculation.PathTests
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Tensor and Kummer experiments for filtered frames

The Taylor frame of a tensor product is the tensor product of the Taylor
frames. Substituting a Nash function into a Kummer variation gives the
corresponding logarithmic Taylor frame and split actions at the center.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix Groups Filter Topology PowerSeries OAI.Analysis.Nash
open Schanuel.Specialization Schanuel.Flags
open scoped Kronecker

variable {ι I J : Type} [Fintype ι] [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
  {x : ι → ℂ}

namespace TensorFiltrationExperiment

def taylorFrame (P : TensorFiltrationExperiment x I) := Schanuel.Flags.taylorFrame P.transverse.1

def tensor (P : TensorFiltrationExperiment x I) (Q : TensorFiltrationExperiment x J) : TensorFiltrationExperiment x (I × J) where
  b := .tensor P.b Q.b
  warm := P.warm.tensor Q.warm
  chart := P.chart.tens Q.chart
  motion := P.motion.tens Q.motion
  realizes := by
    filter_upwards [P.realizes, Q.realizes,
      P.b.isDefinedAt_center.eventually continuousAt_fst continuousAt_snd,
      Q.b.isDefinedAt_center.eventually continuousAt_fst continuousAt_snd] with z hl hr vl vr
    rw [TensorVariation.tensor_hodgeAction, hodgeF, hodgeSystem_tensor,
      funext (vl.adapted.isMHS.exhausts.tens_F vr.adapted.isMHS.exhausts)]
    exact hl.tensor hr

lemma taylorFrame_tensor (P : TensorFiltrationExperiment x I) (Q : TensorFiltrationExperiment x J) :
    (P.tensor Q).taylorFrame = tensorFrame P.taylorFrame Q.taylorFrame := by
  refine Frame.ext rfl (Units.ext ?_)
  ext1 i j
  exact taylorSeries_mul ((arc_mat P.transverse.1).op_apply i.1 j.1)
    ((arc_mat Q.transverse.1).op_apply i.2 j.2)

end TensorFiltrationExperiment

/-! ## Kummer as an experiment -/

open Schanuel.Osculation Curves.FormalHol in
private lemma taylorSeries_log_one_add_mul (a : ℂ) :
    taylorSeries 0 (fun z => Complex.log (1+z*a)) = logLine a := by
  let f := fun z => 1 + z*a
  have df (z) : HasDerivAt f a z := by
    simpa only [one_mul] using ((hasDerivAt_id' z).mul_const a).const_add 1
  have af : AnalyticAt ℂ f 0 := by unfold f; fun_prop
  have nf : f 0 ≠ 0 := by simp [f]
  have d : deriv (fun z => Complex.log (f z)) =ᶠ[𝓝 0] fun z => a * f⁻¹ z := by
    filter_upwards [af.continuousAt.eventually (Complex.isOpen_slitPlane.eventually_mem
      (by simp [f] : f 0 ∈ Complex.slitPlane))] with z hz
    exact ((df z).clog hz).deriv.trans (div_eq_mul_inv ..)
  refine derivative.ext ?_ (by rw [constantCoeff_taylorSeries, constant_logLine]; simp)
  have tf : taylorSeries 0 f = 1 + C a * X := by
    change taylorSeries 0 (fun z => 1 + (id * (fun _ => a) : ℂ → ℂ) z) = _
    rw [taylorSeries_fun_add analyticAt_const (analyticAt_id.mul analyticAt_const),
      taylorSeries_mul analyticAt_id analyticAt_const, taylorSeries_id,
      taylorSeries_const, taylorSeries_const]
    simp [mul_comm]
  rw [← taylorSeries_deriv, taylorSeries_congr d, logLine, derivative_prim,
    taylorSeries_fun_mul analyticAt_const (af.inv nf), taylorSeries_const,
    taylorSeries_inv af nf, tf]
  congr 1
  have u : IsUnit (1 + C a * X) := by rw [isUnit_iff_constantCoeff]; simp
  exact u.mul_right_cancel ((PowerSeries.inv_mul_cancel _ (by simp)).trans
    (Ring.inverse_mul_cancel _ u).symm)

namespace KummerSeed

variable (k : KummerSeed x)

def experiment (a : (ι → ℂ) → ℂ) (ha : NashAt x a) : TensorFiltrationExperiment x (Fin 2) :=
  have h : AnalyticAt ℂ (fun z => z.2 * a z.1) (x, (0:ℂ)) :=
    analyticAt_snd.mul (ha.analyticAt.comp analyticAt_fst)
  { b := .prim k.variation a ha
    warm := k.hasLift
    chart := k.chart.comp (fun z => z.2 * a z.1)
    motion := FilteredFrameFamily.Transverse.comp (by simpa using k.transverse) h
    realizes := by
      have t := h.continuousAt.tendsto; simp only [zero_mul] at t
      exact (t.eventually k.realizes).mono fun z hz => hz _ }

lemma experiment_hodgeAction {a} (ha : NashAt x a) (t) :
    ((k.experiment a ha).b.hodgeAction x 0 t).val = kummerWeightMatrix (((t.1*t.2)⁻¹).val) := by
  dsimp only [experiment]
  rw [TensorVariation.prim_hodgeAction_zero]
  rw [k.hodgeAction]
  ext i j; fin_cases i <;> fin_cases j <;> simp [kummerWeightMatrix, hodgeChar_apply, mul_comm]

lemma experiment_etaleAction {a} (ha : NashAt x a) (y σ) :
    ((k.experiment a ha).b.etaleAction y σ).val = kummerWeightMatrix (cyclotomicCharacter ℂ 2 σ).val := by
  change (k.variation.deck _ _).val = _
  rw [k.galoisAction]
  ext i j; fin_cases i <;> fin_cases j <;> simp [kummerWeightMatrix]

lemma taylorFrame_experiment {a} (ha : NashAt x a) (u : aclQ x) (hx : a x = (u : ℂ)) :
    (k.experiment a ha).taylorFrame = kummerFrame (KummerPair.scaledLog k.logScale u) := by
  refine Frame.ext k.degree_eq (Units.ext ?_)
  ext1 i j
  change taylorSeries 0 (fun z => k.chart.mat (z * a x) i j) =
    !![1,0; KummerPair.scaledLog k.logScale u,1] i j
  simp_rw [hx, k.matrix]
  fin_cases i <;> fin_cases j <;> simp [taylorSeries_const]
  have h : AnalyticAt ℂ (fun z => Complex.log (1+z*(u:ℂ))) 0 :=
    AnalyticAt.clog (by fun_prop) (by simp)
  rw [taylorSeries_fun_mul analyticAt_const h, taylorSeries_const, taylorSeries_log_one_add_mul]
  rfl


end KummerSeed
end OAI.NumberTheory.Transcendence.IteratedPeriods
