module

public import OAI.NumberTheory.Langlands.KernelScalar
public import OAI.NumberTheory.Langlands.Harmonic.Graph
public import OAI.NumberTheory.Langlands.HilbRep.HarmonicAverage
import OAI.NumberTheory.Langlands.Schatten.Trace

/-!
# Diagonal of scalar graph class

Paper 3 ring:diagonal.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open CompactlySupported _root_.MeasureTheory HeckeLFunctions HeckeLFunctions.Kernel Schatten

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] (H : Harmonic K)

/-- Motion average on degree d for a graph profile. -/
abbrev graphAverage (b : C_c(TimeGroup K, ℂ)) (d : Fin 3) :=
  (H.grade d).timeAverage b

/-- Supertrace of motion average, used for nuclear b. -/
def graphSTr (b : C_c(TimeGroup K, ℂ)) : ℂ :=
  ∑ d : Fin 3, (-1)^d.val * trace (H.graphAverage b d)

lemma gradeIn_graphAverage (b d x) :
    H.gradeIn d (H.graphAverage b d x) = H.average b (H.gradeIn d x) := by
  rw [graphAverage, HilbRep.timeAverage_apply _ (f := ⇑b) b.continuous b.hasCompactSupport,
    average_apply, ← ContinuousLinearMap.integral_comp_comm]
  · congr 1; funext z; rw [map_smul, unaryPull_gradeIn]
  · exact (H.grade d).integrable_timeAverage b.continuous b.hasCompactSupport x

lemma graphAverage_zero (b) (x : ℂ) :
    H.graphAverage b 0 x = graphMu b * x := by
  have h := congrArg (H.gradeOut 0) (H.gradeIn_graphAverage b 0 x)
  rw [gradeOut_in] at h
  refine h.trans ?_
  change H.q.aug _ = _
  rw [aug_average]
  rw [show H.q.aug (H.gradeIn 0 x) = x from H.gradeOut_in 0 x]

lemma graphAverage_two (b) (x : ℂ) :
    H.graphAverage b 2 x = graphNu b * x := by
  have h := congrArg (H.gradeOut 2) (H.gradeIn_graphAverage b 2 x)
  rw [gradeOut_in] at h
  refine h.trans ?_
  change H.q.top _ = _
  rw [top_average]
  rw [show H.q.top (H.gradeIn 2 x) = x from H.gradeOut_in 2 x]

lemma graphAverage_one (b) :
    H.graphAverage b 1 = graphOp H b := by
  apply ContinuousLinearMap.ext; intro x
  have h := congrArg (H.gradeOut 1) (H.gradeIn_graphAverage b 1 x)
  rw [gradeOut_in] at h
  refine h.trans ?_
  change H.q.mid _ = _
  rw [mid_average]
  rw [show H.q.mid (H.gradeIn 1 x) = x from H.gradeOut_in 1 x]

private lemma trace_scalar (T : ℂ →L[ℂ] ℂ) (c : ℂ) (h : ∀ x, T x = c * x) :
    trace T = c := by
  have e : T = InnerProductSpace.rankOne ℂ c 1 := by
    ext
    simp [h]
  rw [e, trace_rankOne]
  simp

lemma graphSTr_eq (b) :
    H.graphSTr b = graphMu b + graphNu b - trace (graphOp H b) := by
  have h0 : trace (H.graphAverage b 0) = _ := trace_scalar _ _ (H.graphAverage_zero b)
  have h2 : trace (H.graphAverage b 2) = _ := trace_scalar _ _ (H.graphAverage_two b)
  rw [graphSTr, Fin.sum_univ_three, h0, h2, H.graphAverage_one]
  norm_num; ring

variable [Nontrivial H]
variable {H} {b : C_c(TimeGroup K, ℂ)} {w : H.R 2}

theorem KernelGraph.operator (h : H.KernelGraph b w) (d) :
    H.scalarChart.op w d = H.graphAverage b d := by
  apply ContinuousLinearMap.ext; intro x
  change H.gradeOut d (H.squareAct w (H.gradeIn d x)) = _
  rw [h.action, ← gradeIn_graphAverage, gradeOut_in]

theorem KernelGraph.traceClass_grade (h : H.KernelGraph b w) (d) :
    IsTraceClass (H.graphAverage b d) := by
  rw [← h.operator]
  exact H.scalar_diagonal.traceClass ((H.scalar_valid _).mpr h.homog) d

theorem KernelGraph.traceClass (h : H.KernelGraph b w) :
    IsTraceClass (graphOp H b) := by
  rw [← H.graphAverage_one]
  exact h.traceClass_grade 1

theorem KernelGraph.diagonal (h : H.KernelGraph b w) :
    H.q.top (H.pullR dd w) = H.graphSTr b := by
  change H.scalarChart.diag w = _
  rw [H.scalar_diagonal.diag ((H.scalar_valid _).mpr h.homog), graphSTr]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [h.operator d]

end OAI.NumberTheory.Langlands.Harmonic
