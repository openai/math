module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WeightBasic
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Smoothness of diagonal weight representation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Wall.Setting

open Filter Topology

lemma wtRep_diag_lc {R : Roster} (D : Setting R) (w : D.plaques.weights) :
    IsLocallyConstant (fun j => D.wtRep j w) := by
  have near : ∀ᶠ j in 𝓝 1, D.wtRep j w = w :=
    have ct : Continuous R.wtDiag := continuous_pi fun _ => continuous_id
    have t : Tendsto R.wtDiag (𝓝 1) (𝓝 1) := by simpa using ct.tendsto 1
    (t.eventually (D.plaques.weights_smooth w.prop)).mono fun _ h => Subtype.ext h
  intro s
  apply isOpen_iff_mem_nhds.mpr
  intro j hj
  have t : Tendsto (j⁻¹ * ·) (𝓝 j) (𝓝 1) := by
    simpa using! (continuous_const (y := j⁻¹)).mul continuous_id' |>.tendsto j
  refine (t.eventually near).mono fun k h => ?_
  change D.wtRep k w ∈ s
  rw [← mul_inv_cancel_left j k,map_mul,Module.End.mul_apply,h]
  exact hj

end LatticeModifications.Wall.Setting

end OAI.NumberTheory.Langlands
