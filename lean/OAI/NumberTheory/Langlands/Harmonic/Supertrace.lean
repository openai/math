module

public import OAI.NumberTheory.Langlands.FlowLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.AllTests
import OAI.NumberTheory.Langlands.FlowLine
import OAI.NumberTheory.Langlands.ReduceTrace
import OAI.NumberTheory.Langlands.URep.CylChar
import OAI.NumberTheory.Langlands.SchattenFinite

/-!
# Supertrace from the wave identity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open Analysis.Langlands

open FundamentalCurve Wave _root_.MeasureTheory Complex Schatten HilbRep TimeGroup
open scoped ContDiff

section

variable {K : Type*} [Group K] [TopologicalSpace K]
  {f : TimeGroup K → ℂ}

private def weighted (d : Fin 3) (f : TimeGroup K → ℂ) (z : TimeGroup K) : ℂ :=
  exp ((weight d - 1 / 2 : ℂ) * z.1.toAdd) * f z

private lemma w_cont (d) (hf : CylTest f) : Continuous (weighted d f) :=
  (continuous_const.mul (by fun_prop)).cexp.mul hf.continuous

private lemma w_comp (d) (hf : CylTest f) : HasCompactSupport (weighted d f) :=
  hf.hasCompactSupport.mul_left

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

private lemma even_sum (hf : CylTest f) :
    (∫ z, weighted 0 f z ∂kappa K) + (∫ z, weighted 2 f z ∂kappa K) = poleIntegral f := by
  have hi d := (w_cont d hf).integrable_of_hasCompactSupport (μ := kappa K) (w_comp d hf)
  rw [← integral_add (hi _) (hi _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  beta_reduce
  norm_num [weighted, weight]
  ring_nf

end

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] (H : Harmonic K)
  (B : OpenSubgroup K) (E : HilbRep (TimeGroup B)) [FiniteDimensional ℂ E]

private lemma tr_trivial (d) {f : TimeGroup B → ℂ} (hf : CylTest f) :
    trace ((trivial _).subAverage B (weighted d f)) =
      ∫ z, weighted d f z ∂kappa B := by
  have h : ((trivial _).subAverage B (weighted d f)).toLinearMap =
      (∫ z, weighted d f z ∂kappa B) • (1 : Module.End ℂ ℂ) := by
    refine LinearMap.ext fun c => ?_
    rw [ContinuousLinearMap.coe_coe, subAverage_apply _ _ (w_cont d hf) (w_comp d hf),
      LinearMap.smul_apply, ← integral_smul_const]
    rfl
  change trace (_ : ℂ →L[ℂ] ℂ) = _
  rw [trace_eq, h, map_smul, LinearMap.trace_one]
  simp

theorem flow_supertrace [Wave K] [AllTests H.toHilbRep]
    (hu : E.Unitary) {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (ht : ∀ d, IsTraceClass ((H.flow d B E).integrate h)) :
    H.supertrace B E h =
      Lsub B (fun z => h z.1.toAdd * LinearMap.trace ℂ E (E.ρ z⁻¹).toLinearMap) := by
  let f (z : TimeGroup B) := h z.1.toAdd * LinearMap.trace ℂ E (E.ρ z⁻¹).toLinearMap
  have hf : CylTest f := by
    simp_rw [f, ← E.parameter_char_dual hu]
    exact (cylTest_of_time hh hc).mul_right (E.parameter hu).dual.urep.cylSmooth_char
  have red (d) : trace ((H.flow d B E).integrate h) =
      trace ((H.base d).subAverage B (weighted d f)) := by
    obtain ⟨D, heq, hd⟩ :=
      reduce_trace ((H.grade d).resTime B) E hh.continuous hc (ht d)
    refine heq.trans (congrArg trace ?_)
    ext v
    rw [hd, subAverage_apply _ _ (w_cont d hf) (w_comp d hf)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    change (pulse h z.1.toAdd * LinearMap.trace ℂ E (E.ρ z⁻¹).toLinearMap) •
      (H.grade d).ρ (incl B z⁻¹) v = _
    beta_reduce
    rw [map_inv (incl B), grade_pull, incl_fst, smul_apply, smul_smul]
    congr 1
    rw [pulse, ofReal_exp, timeExp_apply, weighted]
    push_cast
    dsimp [f]
    rw [sub_mul, sub_eq_add_neg, exp_add]
    ring_nf
  have mid : weighted 1 f = f := by ext z; simp [weighted, weight]
  change _ = Lsub B f
  rw [supertrace, red, red, red, sub_add_eq_add_sub,
    tr_trivial _ _ hf, tr_trivial _ _ hf, mid, even_sum hf]
  exact (AllTests.identity_sub (V := H.toHilbRep) B hf).symm

end OAI.NumberTheory.Langlands.Harmonic
