module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Regular
public import OAI.NumberTheory.Langlands.HeckeLFunctions.AllTests
public import OAI.NumberTheory.Langlands.Harmonic.ScalarGraph
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Core
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Criteria
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Criterion → projective norm comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

open _root_.MeasureTheory TimeGroup CompactlySupported Schatten
open scoped ENNReal NNReal ContDiff

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

omit [Group K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
lemma test_cc (b : C_c(TimeGroup K, ℂ)) : Test b := ⟨b.continuous,b.hasCompactSupport⟩

structure Price (H : Harmonic K) (W : Gauge K) : Prop where
  average : Average H.toHilbRep H.toHilbRep.timeAverage
  criterion : Criterion H.toHilbRep H.toHilbRep.timeAverage W

namespace Price

variable {H : Harmonic K} {W : Gauge K} (h : Price H W)

abbrev rt (H : Harmonic K) : Gauge K :=
  fun f => eTraceNorm (H.toHilbRep.timeAverage (normalize f))

lemma rt_cc (b : C_c(TimeGroup K, ℂ)) :
    rt H b = eTraceNorm (graphOp H b) := by
  rw [graphOp_weighted]; rfl

private def w (t : ℝ) : ℂ := Real.exp (t / 2)

omit [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] in
private lemma eqn (f : TimeGroup K → ℂ) :
    normalize f = fun z => w z.1.toAdd * f z := by ext; simp [normalize,w]

include h

lemma twist : Compare W (fun f => W (normalize f)) := by
  simp_rw [eqn]
  have hw : ContDiff ℝ ∞ w :=
    Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞ (fun t => Real.exp (t/2)) from by fun_prop)
  exact h.criterion.twist hw (by simp [w])

lemma compare_normal : Compare (fun f => W (normalize f)) (rt H) := by
  unfold rt
  simp_rw [eqn]
  exact h.criterion.compare.mul (by unfold w; fun_prop)

lemma compare : Compare W (rt H) := h.twist.trans h.compare_normal


lemma nuclear (b : C_c(TimeGroup K, ℂ)) :
    W b < ⊤ ↔ IsTraceClass (graphOp H b) := by
  rw [h.compare.lt_top (test_cc b), rt_cc]; rfl

lemma injective : Function.Injective (graphOp H) := by
  intro b c e
  rw [graphOp_weighted, graphOp_weighted] at e
  have f := h.criterion.injective h.average (test_cc (weighted b)) (test_cc (weighted c)) e
  ext1 z
  have g := congrFun f z
  rw [weighted_apply, weighted_apply] at g
  exact smul_right_injective _ (Real.exp_pos _).ne' g

omit h in
private def sizeG (H : Harmonic K) : Gauge K :=
  fun f => ‖∫ z, 1 * f z ∂kappa K‖ₑ + ‖∫ z, (scale z : ℂ) * f z ∂kappa K‖ₑ + rt H f

private lemma size_compare [T2Space K] : Compare W (sizeG H) :=
  ⟨((h.criterion.moment continuous_const).add
      (h.criterion.moment (by fun_prop))).add h.compare.1,
    (Dom.of_le fun f _ => le_add_self : Dom (sizeG H) (rt H)).trans h.compare.2⟩

variable [Nontrivial H]

omit h in
private lemma size_eq (b) {w} (hw : H.KernelGraph b w) :
    ENNReal.ofReal (‖graphMu b‖ + ‖graphNu b‖ + traceNorm (graphOp H b)) = sizeG H b := by
  rw [ENNReal.ofReal_add (by positivity) (traceNorm_nonneg _), hw.traceClass.ofReal_traceNorm,
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), sizeG, rt_cc]
  simp [graphMu_apply, graphNu_apply, mul_comm]

theorem norm [T2Space K] (t : H.MixedTrace) (T : ℝ) :
    ∃ c d : ℝ≥0, ∀ b w, H.KernelGraph b w → Box T b →
      ‖w‖ₑ ≤ c * W b ∧ W b ≤ d * ‖w‖ₑ := by
  obtain ⟨C,hC,f⟩ := H.kernelGraph_norm t
  obtain ⟨x,hx⟩ := h.size_compare.1 T
  obtain ⟨y,hy⟩ := h.size_compare.2 T
  refine ⟨C.toNNReal * x, y * C.toNNReal, fun b w hw hT => ?_⟩
  have e := ENNReal.ofReal_le_ofReal (f hw).1
  have e' := ENNReal.ofReal_le_ofReal (f hw).2
  rw [ENNReal.ofReal_mul hC.le, size_eq _ hw, ofReal_norm] at e e'
  rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc]
  exact ⟨e.trans (mul_le_mul_right (hx b (test_cc b) hT) _),
    (hy b (test_cc b) hT).trans (mul_le_mul_right e' _)⟩

end Price
end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
