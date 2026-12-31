module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Complex.Basic

import OAI.MeasureTheory.Langlands.HaarProb
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.ContinuousMap.Star
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Haar interpolation on finite dimensional subspaces. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

open MeasureTheory.Langlands

open _root_.MeasureTheory Module

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

section

variable [MeasurableSpace G] [BorelSpace G]

private theorem int (f : C(G, ℂ)) : Integrable f (haarProb G) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def avgLin : C(G, ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫ g, f g ∂haarProb G
  map_add' f f' := integral_add (int f) (int f')
  map_smul' c f := integral_const_mul c f

private theorem avgBound (f : C(G, ℂ)) : ‖avgLin f‖ ≤ 1 * ‖f‖ := by
  change ‖∫ g, f g ∂haarProb G‖ ≤ _
  simpa using norm_integral_le_of_norm_le_const (μ := haarProb G)
    (Filter.Eventually.of_forall f.norm_coe_le_norm)

end

public section

/-- Haar average of continuous functions. -/
def avg : C(G, ℂ) →L[ℂ] ℂ := by
  borelize G
  exact avgLin.mkContinuous 1 avgBound

theorem norm_avg (f : C(G, ℂ)) : ‖avg f‖ ≤ ‖f‖ := by
  borelize G
  rw [← one_mul ‖f‖]
  exact avgBound f

theorem avg_translate (f f' : C(G, ℂ)) (g : G) (h : ∀ x, f (g * x) = f' x) :
    avg f = avg f' := by
  borelize G
  change ∫ x, f x ∂haarProb G = ∫ x, f' x ∂haarProb G
  rw [← integral_mul_left_eq_self f g]
  simp_rw [h]

private theorem avg_ext (f : C(G, ℂ)) (h : ∀ b, avg (f * b) = 0) : f = 0 := by
  borelize G
  have e : ∫ x, f x * (starRingEnd ℂ) (f x) ∂haarProb G = 0 := h (star f)
  simp_rw [Complex.mul_conj, integral_complex_ofReal, Complex.ofReal_eq_zero] at e
  have hc : Continuous (fun x ↦ Complex.normSq (f x)) :=
    Complex.continuous_normSq.comp f.continuous
  rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ Complex.normSq_nonneg _)
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    hc.ae_eq_iff_eq _ continuous_zero] at e
  ext x : 1
  exact Complex.normSq_eq_zero.mp (congr_fun e x)

theorem avg_interpolate (X D : Submodule ℂ C(G, ℂ)) [Module.Finite ℂ X]
    (hD : Dense (D : Set C(G, ℂ))) :
    ∃ b ∈ D, ∀ f ∈ X, avg (f * b) = f 1 := by
  let T : D →ₗ[ℂ] Dual ℂ X := LinearMap.mk₂ ℂ (fun b f ↦ avg (f.val * b.val))
    (by simp [mul_add]) (by simp)
    (by simp [add_mul]) (by simp)
  have bot : (LinearMap.range T).dualCoannihilator = ⊥ := by
    rw [← le_bot_iff]
    intro f hf
    rw [Submodule.mem_bot]
    refine Subtype.ext (avg_ext _ ?_)
    rw [Submodule.mem_dualCoannihilator] at hf
    exact fun b ↦ closure_minimal
      (fun b hb ↦ hf (T ⟨b,hb⟩) ⟨_,rfl⟩)
      (isClosed_eq (avg.continuous.comp (continuous_const.mul continuous_id)) continuous_const)
      (hD b)
  have surj : Function.Surjective T := by
    rw [← LinearMap.range_eq_top,
      ← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range T),
       bot, Submodule.dualAnnihilator_bot]
  obtain ⟨b,hb⟩ := surj ((ContinuousMap.evalCLM ℂ (1 : G)).toLinearMap.comp X.subtype)
  exact ⟨b,b.property, fun f hf ↦ DFunLike.congr_fun hb ⟨f,hf⟩⟩

end

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
