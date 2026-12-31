module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.AllTests
public import OAI.NumberTheory.Langlands.WeightMoments
import OAI.NumberTheory.Langlands.Cyl
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Graph operator and Wave average
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open FundamentalCurve _root_.MeasureTheory TimeGroup CompactlySupported

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] (H : Harmonic K)

/-- Apply normalization to a graph test. -/
def weighted (b : C_c(TimeGroup K, ℂ)) : C_c(TimeGroup K, ℂ) where
  toFun z := Real.exp (z.1.toAdd / 2) • b z
  continuous_toFun := by fun_prop
  hasCompactSupport' := by
    change HasCompactSupport ((fun z : TimeGroup K => Real.exp (z.1.toAdd / 2)) • ⇑b)
    exact b.hasCompactSupport.smul_left

omit [Group K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
lemma weighted_apply (b : C_c(TimeGroup K, ℂ)) (z) :
    weighted b z = Real.exp (z.1.toAdd / 2) • b z := rfl

omit [MeasurableSpace K] [BorelSpace K] in
lemma weighted_cyl (b : C_c(TimeGroup K, ℂ)) (hb : CylTest b) :
    CylTest (weighted b) :=
  hb.smul_left (cylSmooth_of_time (f := fun t => Real.exp (t/2)) (by fun_prop))

lemma graphOp_weighted (b) :
    graphOp H b = H.toHilbRep.timeAverage (weighted b) := by
  apply ContinuousLinearMap.ext; intro x
  rw [graphOp_apply, HilbRep.timeAverage_apply _ (f := ⇑(weighted b)) (weighted b).continuous
    (weighted b).hasCompactSupport]
  congr 1
  funext z
  simp [Harmonic.pull, weighted_apply, Complex.real_smul, smul_smul, mul_comm]

lemma graphOp_traceClass [Wave K] [Wave.AllTests H.toHilbRep]
    (b : C_c(TimeGroup K, ℂ)) (hb : CylTest b) :
    Schatten.IsTraceClass (graphOp H b) := by
  rw [graphOp_weighted]
  exact Wave.AllTests.traceClass (weighted_cyl b hb)

lemma poleIntegral_weighted (b : C_c(TimeGroup K, ℂ)) :
    Wave.poleIntegral (weighted b) = graphMu b + graphNu b := by
  have h₁ : Integrable (fun z => b z) (kappa K) := by
    simpa using integrable_graph_weight b (continuous_const (y := (1:ℂ)))
  have h₂ : Integrable (fun z => b z * (scale z : ℂ)) (kappa K) :=
    integrable_graph_weight b (f := fun z => (scale z : ℂ)) (by fun_prop)
  rw [Wave.poleIntegral, graphMu_apply, graphNu_apply]
  refine Eq.trans ?_ (integral_add h₁ h₂)
  congr 1
  funext z
  rw [weighted_apply, Complex.real_smul, scale]
  change _ = b z + b z * (Complex.ofReal (Real.exp z.1.toAdd))
  push_cast
  generalize (z.1.toAdd : ℂ) = x
  calc
    _ = Complex.exp (-x/2 + x/2) * b z + b z * Complex.exp (x/2+x/2) := by
          rw [Complex.exp_add, Complex.exp_add]; ring
    _ = _ := by rw [neg_div, neg_add_cancel, add_halves, Complex.exp_zero, one_mul]

lemma graph_wave [Wave K] [Wave.AllTests H.toHilbRep]
    (b : C_c(TimeGroup K, ℂ)) (hb : CylTest b) :
    Wave.L K (weighted b) = graphMu b + graphNu b - Schatten.trace (graphOp H b) := by
  rw [graphOp_weighted, ← poleIntegral_weighted]
  exact Wave.AllTests.identity (weighted_cyl b hb)

end OAI.NumberTheory.Langlands.HeckeLFunctions
