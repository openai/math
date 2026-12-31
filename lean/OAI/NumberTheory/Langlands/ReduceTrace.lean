module

public import OAI.NumberTheory.Langlands.HilbRep.Integrate
public import OAI.NumberTheory.Langlands.HilbRep.TensorFin
public import OAI.NumberTheory.Langlands.Schatten.Basic
public import Mathlib.LinearAlgebra.Trace
import OAI.NumberTheory.Langlands.Schatten.Trace
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Partial trace with finite coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Schatten ContinuousLinearMap

section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {ι : Type*}

private lemma trace_sum (T : ι → E →L[ℂ] E) (ht : ∀ i, IsTraceClass (T i)) (s : Finset ι) :
    trace (∑ i ∈ s, T i) = ∑ i ∈ s, trace (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, (ht i).trace_add (.sum fun i _ => ht i), ih]

private lemma trace_split [Fintype ι] (j : ι → F →L[ℂ] E) (p : ι → E →L[ℂ] F)
    (hid : ∀ x, ∑ i, j i (p i x) = x) {T : E →L[ℂ] E} (ht : IsTraceClass T) :
    trace T = trace (∑ i, (p i ∘L T) ∘L j i) := calc
  trace T = trace (∑ i, j i ∘L (p i ∘L T)) := by
    congr 1
    ext x
    simp [hid]
  _ = trace (∑ i, (p i ∘L T) ∘L j i) := by
    rw [trace_sum _ (fun _ => (ht.comp_left _).comp_left _),
      trace_sum _ (fun _ => (ht.comp_left _).comp _)]
    exact Finset.sum_congr rfl (fun i _ => ((ht.comp_left _).trace_comp_comm _).symm)

end

namespace HilbRep

open Langlands

open Langlands.TimeGroup _root_.MeasureTheory _root_.TensorProduct Langlands.TensorProduct

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (V E : HilbRep (TimeGroup K)) [FiniteDimensional ℂ E]
    {h : ℝ → ℂ}

lemma lift_trace (hh : Continuous h) (hc : HasCompactSupport h)
    (ht : IsTraceClass (V.flow.integrate h)) :
    IsTraceClass (V.timeAverage (fun z => pulse h z.1.toAdd)) ∧
    trace (V.flow.integrate h) = trace (V.timeAverage (fun z => pulse h z.1.toAdd)) := by
  rw [timeAverage_pulse _ hh hc]
  refine ⟨(ht.comp _).comp_left _, ?_⟩
  rw [← (ht.comp _).trace_comp_comm]
  congr 1
  ext x
  rw [comp_apply, comp_apply]
  exact congrArg _ (V.fieldProj_coe x).symm

/-- The trace of the integrated flow on invariants reduces to tracing a single
operator on `V`, with finite character in the integrand. -/
lemma reduce_trace (hh : Continuous h) (hc : HasCompactSupport h)
    (ht : IsTraceClass ((V.tensorFin E).flow.integrate h)) :
    ∃ D : V →L[ℂ] V, trace ((V.tensorFin E).flow.integrate h) = trace D ∧
      ∀ v : V, D v = ∫ z, (pulse h z.1.toAdd *
        LinearMap.trace ℂ E (E.ρ z⁻¹).toLinearMap) • V.ρ z⁻¹ v ∂kappa K := by
  obtain ⟨hT, heq⟩ := lift_trace _ hh hc ht
  let f (z : TimeGroup K) := pulse h z.1.toAdd
  have hf : Continuous f := (continuous_pulse hh).comp continuous_fst.toAdd
  have hc' : HasCompactSupport f := by
    have hx : IsCompact (tsupport (fun x : Multiplicative ℝ => pulse h x.toAdd)) :=
      hasCompactSupport_pulse hc
    exact .of_support_subset_isCompact (hx.prod isCompact_univ)
      (fun _ hz => ⟨subset_tsupport _ hz, Set.mem_univ _⟩)
  let b := stdOrthonormalBasis ℂ E
  let j i : V →L[ℂ] V.tensorFin E := (mkHilb ℂ V E).flip (b i)
  let p i : V.tensorFin E →L[ℂ] V :=
    PiLp.proj _ _ i ∘L (columns V b).toLinearIsometry.toContinuousLinearMap
  refine ⟨_, heq.trans (trace_split j p (fun x => sum_columns b x) hT), fun v => ?_⟩
  rw [sum_apply]
  have hi i := (V.tensorFin E).integrable_timeAverage hf hc' (j i v)
  conv_lhs =>
    arg 2
    ext i
    rw [comp_apply, comp_apply, timeAverage_apply _ hf hc', ← (p i).integral_comp_comm (hi i)]
  rw [← integral_finsetSum _ (fun i _ => (p i).integrable_comp (hi i))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  beta_reduce
  rw [LinearMap.trace_eq_sum_inner _ b, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, show j i v = v ⊗ₜ[ℂ] b i from rfl, tensorFin_tmul]
  change f z • columns V b (V.ρ z⁻¹ v ⊗ₜ[ℂ] E.ρ z⁻¹ (b i)) i = _
  rw [columns_tmul, smul_smul]
  rfl

end HilbRep

end OAI.NumberTheory.Langlands
