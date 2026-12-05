module

public import OAI.Yamabe.RoundSphere.RoundGeometry
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
import OAI.Yamabe.Fredholm.LinearSign

namespace OAI

/-! The two stereographic charts preserve orientation. -/

public section

namespace Yamabe.RoundSphere.RoundGeometry

open Monopole Manifolds Fredholm Filter Topology
open scoped Yamabe.NormedInstances

variable {X : Type} [TopologicalSpace X] [Space X] [Model X E4]
  {P : Bundle X SO4} (r : RoundGeometry P)

theorem pos_of_conformal (f : E4 → X)
    (h : ∀ x : E4, ∃ a : SO4, ∀ v, r.solderForm (f x) (diff f x v) = conformalFactor x • SO4.val a v) :
    (Orientation.rn 4).PreservesOrientation r.solderForm.orient f := by
  intro x _
  obtain ⟨a, ha⟩ := h x
  have hi : (r.solderForm (f x)).IsInvertible :=
    (r.smoothSolder (f x)).2.self_of_nhdsWithin (Set.mem_insert _ _)
  change LinearOrientation.Pos (LinearOrientation.coordinateOrientation 4) ((LinearOrientation.cmap (r.solderForm (f x))).symm (LinearOrientation.coordinateOrientation 4)) (diff f x)
  refine LinearOrientation.Pos.of_comp_left ?_ (LinearOrientation.pos_cmap_symm _ hi.bijective)
  rw [LinearOrientation.pos_iff_det_pos, show r.solderForm (f x) ∘L diff f x = conformalFactor x • SO4.mat a
    from ContinuousLinearMap.ext ha]
  change 0 < LinearMap.det (conformalFactor x • (SO4.val a).toLinearMap)
  rw [LinearMap.det_smul, SO4.det, mul_one]
  exact pow_pos (conformalFactor_pos x) _

theorem pos_pos : (Orientation.rn 4).PreservesOrientation r.solderForm.orient r.positiveChart.f :=
  r.pos_of_conformal _ (fun x => ⟨_, r.conformal_pos x⟩)

theorem pos_neg : (Orientation.rn 4).PreservesOrientation r.solderForm.orient r.negativeChart.f :=
  r.pos_of_conformal _ (fun x => ⟨_, r.conformal_neg x⟩)

end Yamabe.RoundSphere.RoundGeometry

end

end OAI
