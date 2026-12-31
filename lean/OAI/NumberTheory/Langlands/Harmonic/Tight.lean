module

public import OAI.NumberTheory.Langlands.Harmonic.MotionPanels
public import OAI.NumberTheory.Langlands.HilbRep.TimeDecomp.Decomp

/-!
# Compact orbit hypothesis for products and duality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open HeckeLFunctions RAct

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)

lemma tightForms_of_timeDecomp (D : H.toHilbRep.TimeDecomp) : H.TightForms := by
  have h : Bound (fun z => H.ρ z) := ⟨1, fun z =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [H.unitary, one_mul]⟩
  have piece (i : D.Index) (v) : Tight (fun z => H.ρ z (D.emb i v)) := by
    refine ⟨_, (isCompact_closedBall 0 ‖v‖).image (D.emb i).continuous, fun z =>
      ⟨_, Metric.mem_closedBall.mpr ?_, D.emb_act i z v⟩⟩
    rw [dist_zero_right, ← (D.emb i).norm_map, D.emb_act, H.unitary, (D.emb i).norm_map]
  intro x
  have hs : HasSum (fun i => D.emb i (D.sum.linearIsometryEquiv x i)) x := by
    simpa using D.sum.hasSum_linearIsometryEquiv_symm (D.sum.linearIsometryEquiv x)
  refine (closed_tight h).mem_of_tendsto hs (Filter.Eventually.of_forall fun s => ?_)
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Set.mem_ofPred_eq, Finset.sum_empty, map_zero]; exact Tight.const _
  | insert i s hi ih =>
    simp only [Set.mem_ofPred_eq, Finset.sum_insert hi, map_add]
    exact (piece i _).add ih

end OAI.NumberTheory.Langlands.Harmonic
