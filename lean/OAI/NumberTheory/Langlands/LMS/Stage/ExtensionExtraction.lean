module

public import OAI.NumberTheory.Langlands.LMS.Stage.GaussianExtension.ExtensionAPI
public import OAI.NumberTheory.Langlands.LMS.Stage.HullTheorem
public import OAI.NumberTheory.Langlands.LMS.CenterAPI
public import OAI.NumberTheory.Langlands.LMS.JAPI
public import OAI.NumberTheory.Langlands.LMS.HeightAPI
public import OAI.NumberTheory.Langlands.LMS.Stage.Ruler
public import OAI.NumberTheory.Langlands.Rack.LimitAPI
import OAI.NumberTheory.Langlands.LMS.Stage.HullSlice
import OAI.NumberTheory.Langlands.LMS.Stage.Produce
import OAI.NumberTheory.Langlands.LMS.Stage.Slice.SliceGeo
import OAI.NumberTheory.Langlands.LMS.DyadicMix.MixTransport

/-!
# Completing the Gaussian extension from a hull

For Paper 7 wave-gaussian. Given GaussianHullTheorem, apply it once and
extract output for any anchor: we have a reflecting slice, plot
and Gaussianity on its range. The split and optimization statements
in `Output` follow by absolute optimality and diagonal identities
in `Produce` and predecessors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

theorem extension_extraction
    [CenterAPI.{0}] [JTheory.{0}] [HaveHeight.{0,0}] [HaveRuler.{0,0}] [Rack.LimitAPI]
    (h : GaussianHullTheorem) : GaussianExtension where
  extend S := by
    obtain ⟨k, hs, hd, H, hm⟩ := h S
    refine ⟨k.D, k.tensor, k.rows, k.T, hs, k.j, k.adm.preserves, fun K a => ?_⟩
    obtain ⟨M⟩ := (H.slice a).exists_plot
    refine M.produce (H.slice_reflects a) hs (fun A => hd (a.reg.row A)) ?_
      (fun p _ _ => H.slice_jump a p)
    intro A l
    exact (hm (a.reg.row A) l).precomp
      (fun x => ⟨M.map .gen x, M.keep .gen x⟩) (M.dist_map .gen)

end OAI.NumberTheory.Langlands.LMS.Stage
