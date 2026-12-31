module

public import OAI.NumberTheory.Langlands.Plaques.Kernel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# From plaque volumes to integration on weights

An extension lemma for computing a mean. Applies to smooth and full weights.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open MeasureTheory Filter Set Topology

namespace Plaques

variable {J D : Type*} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
  {P : Plaques J D} [MeasurableSpace D]
  {W : Submodule ℂ (BFun D)} (μ : Measure D) [IsFiniteMeasure μ]

lemma integral_eq_of_ind (h : P.simple ≤ W) (m : P.Meas)
    (L : W →L[ℂ] ℂ)
    (cost : ∀ s (hs : s ∈ P.small), L ⟨ind s, h (P.ind_mem_simple hs)⟩ = μ.real s)
    (x : W) (hx : x.val ∈ P.simple.topologicalClosure) :
    (∫ d, x.val d ∂μ) = L x := by
  have meas (z : BFun D) (hz : z ∈ P.simple) : AEStronglyMeasurable z μ :=
    (m.weight ⟨z,P.simple_le_weights hz⟩).aestronglyMeasurable
  have int (z : BFun D) (hz : z ∈ P.simple) : Integrable z μ :=
    Integrable.of_bound (meas z hz) ‖z‖ (Eventually.of_forall (norm_apply_le z))
  have eq (z : BFun D) (hz : z ∈ P.simple) :
      (∫ d, z d ∂μ) = L ⟨z,h hz⟩ := by
    change z ∈ Submodule.span ℂ (ind '' P.small) at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨s,hs,rfl⟩ := hz
      rw [cost s hs]
      simp [ind_apply,integral_indicator (m s hs)]
    | zero => exact (integral_zero _ _).trans (map_zero L).symm
    | add a b ha hb ia ib =>
      show (∫ d, a d + b d ∂μ) = L (⟨a,h ha⟩ + ⟨b,h hb⟩)
      rw [integral_add (int a ha) (int b hb),ia,ib,map_add]
    | smul c a ha ia =>
      show (∫ d, c • a d ∂μ) = L (c • ⟨a,h ha⟩)
      rw [integral_smul,ia,map_smul]
  change x.val ∈ closure (P.simple : Set (BFun D)) at hx
  obtain ⟨z,hz,t⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨C,hC⟩ := t.norm.bddAbove_range
  have t' : Tendsto (fun n => (⟨z n,h (hz n)⟩ : W)) atTop (𝓝 x) :=
    tendsto_subtype_rng.mpr t
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence
    (fun _ => C) (fun n => meas _ (hz n)) (integrable_const _) ?_ ?_) ?_
  · exact fun n => Eventually.of_forall fun d =>
      (norm_apply_le (z n) d).trans (hC ⟨n,rfl⟩)
  · exact Eventually.of_forall fun d => ((evalCLM d).continuous.tendsto _).comp t
  · exact ((L.continuous.tendsto _).comp t').congr (fun n => (eq _ (hz n)).symm)

end Plaques


end OAI.NumberTheory.Langlands
