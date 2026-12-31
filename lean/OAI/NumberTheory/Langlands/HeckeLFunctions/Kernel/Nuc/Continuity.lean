module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Conclusion
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Average.Density
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Basic
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.GraphMoves
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Continuity and density for extension of regularized substitutions

Paper 3, §29.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

open _root_.MeasureTheory CompactlySupported TimeGroup
open scoped NNReal ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

theorem continuous_turnL1 (r : TimeGroup K) : Continuous (turnL1 r) :=
  continuous_const.smul
    (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_smul r _)).continuous

theorem denseRange_vertex : DenseRange (toVertexL1 K) := by
  intro f
  rw [EMetric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ,hδ,k⟩ := exists_between hε
  obtain ⟨g,hg,h,hc,_⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.one_ne_top hδ.ne'
  let g' : C_c(PlacePt K, ℂ) := ⟨⟨g,hc⟩,hg⟩
  refine ⟨_,⟨g',rfl⟩, lt_of_le_of_lt ?_ k⟩
  rw [Lp.edist_def, eLpNorm_congr_ae
    (Filter.EventuallyEq.rfl.sub (toVertexL1_ae g'))]
  exact h

open FundamentalCurve

variable [HasContact K] [Wave K] {H : Harmonic K}

/-- Density by smooth graph profiles, comparing via the criterion. -/
theorem Conclusion.dense_graph (p : Conclusion H)
    (b : nuclearGraphs H) {T} (hb : Box T b.val) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g : smoothGraphs K, Box (T+1) g.val ∧
      weightedGauge K (⇑b.val - ⇑g.val) < ε := by
  have h := p.price.criterion.compare
  have ht := Dom.lt_top h.1 (test_cc _) ((p.price.nuclear b.val).mpr b.prop)
  obtain ⟨c,hc⟩ := h.2 (T+1)
  obtain ⟨g,hg,hbox,e⟩ := p.price.average.density (test_cc _) hb ht
    (ENNReal.div_pos hε.ne' (show ((c+1:ℝ≥0) : ℝ≥0∞) ≠ ⊤ from ENNReal.coe_ne_top))
  have t := test_of_cyl hg
  let g' : smoothGraphs K := ⟨⟨⟨g,t.cont⟩,t.supp⟩,hg⟩
  refine ⟨g', hbox, lt_of_le_of_lt (hc _ ((test_cc _).sub t)
    ((hb.mono (by linarith)).sub hbox)) ?_⟩
  refine lt_of_le_of_lt
    (mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_self_add (b := 1))) _) ?_
  rw [mul_comm]
  exact (ENNReal.lt_div_iff_mul_lt (Or.inl (by positivity)) (Or.inl ENNReal.coe_ne_top)).mp e

variable [Nontrivial H]

private lemma via_kernel (p : Conclusion H) (g : Geometry H)
    (T U : ℝ)
    (f : C_c(TimeGroup K, ℂ) → C_c(TimeGroup K, ℂ))
    (L : H.R 2 →L[ℂ] H.R 2)
    (hs : ∀ b : C_c(TimeGroup K, ℂ), Box T b → Box U (f b))
    (hk : ∀ {b w}, H.KernelGraph b w → H.KernelGraph (f b) (L w)) :
    ∃ c : ℝ≥0, ∀ b : nuclearGraphs H, Box T b.val →
      Box U (f b.val) ∧ weightedGauge K (f b.val) ≤ c * weightedGauge K b.val := by
  obtain ⟨a, _, ha⟩ := p.price.norm g.mixed T
  obtain ⟨_, d, hd⟩ := p.price.norm g.mixed U
  refine ⟨d * ‖L‖₊ * a, fun b hb => ⟨hs _ hb, ?_⟩⟩
  obtain ⟨w, hw⟩ := (H.exists_kernelGraph_iff g.mixed b.val).mpr b.prop
  refine (hd _ _ (hk hw) (hs _ hb)).2.trans ?_
  rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_right ((L.le_opENorm w).trans (mul_le_mul_right (ha _ _ hw hb).1 _)) _

variable [(land K).DivPull]

theorem Conclusion.check_bound (p : Conclusion H) (g : Geometry H) (T : ℝ) :
    ∃ c : ℝ≥0, ∀ b : nuclearGraphs H, Box T b.val →
      Box T (checkGraph b.val) ∧
      weightedGauge K (checkGraph b.val) ≤ c * weightedGauge K b.val := by
  refine via_kernel p g T T checkGraph (H.pullR (legs (1 : Fin 2) 0)).L ?_
    (fun h => g.move_checkGraph h)
  intro b hb z hz
  rw [checkGraph_apply, hb, smul_zero]
  simpa using hz

theorem Conclusion.swing_bound (p : Conclusion H) (g : Geometry H)
    (r s : TimeGroup K) (T : ℝ) :
    ∃ c : ℝ≥0, ∀ b : nuclearGraphs H, Box T b.val →
      Box (T + |r.1.toAdd - s.1.toAdd|) (swing r s b.val) ∧
      weightedGauge K (swing r s b.val) ≤ c * weightedGauge K b.val := by
  refine via_kernel p g _ _ (swing r s) (H.pullR (rotate r s)).L ?_
    (fun h => g.move_swing h r s)
  intro b hb z hz
  rw [swing_apply, hb, smul_zero]
  simp only [Prod.fst_mul, Prod.fst_inv, toAdd_mul, toAdd_inv]
  have h := abs_sub (r.1.toAdd + z.1.toAdd + -s.1.toAdd) (r.1.toAdd - s.1.toAdd)
  rw [show _ - (r.1.toAdd - s.1.toAdd) = z.1.toAdd by ring] at h
  linarith

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
