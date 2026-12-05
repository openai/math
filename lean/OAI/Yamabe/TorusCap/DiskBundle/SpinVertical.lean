module
public import OAI.Yamabe.Monopole.Pullback
import OAI.Yamabe.Manifolds.Bundle.GaugeTransform
import OAI.Yamabe.Manifolds.Bundle.Basic

namespace OAI

set_option autoImplicit false
public section
noncomputable section
namespace Yamabe.TorusCap.DiskBundle.SpinBundle

open Yamabe.Manifolds Yamabe.Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [TopologicalSpace X] [Space X] in
theorem nadj : (1 : Bundle X SpinGaugeGroup).adjointGaugeBundle = 1 :=
    Bundle.push_one SpinGaugeGroup.adj

theorem proj_push (A : Connection X GaugeGroup) :
    Connection.push AdjointGaugeGroup.proj A = (A : Connection X AdjointGaugeGroup) := by
  funext x
  rw [Connection.push, AdjointGaugeGroup.dLie_proj]
  rfl

variable [RegularModel X 1] {s : Set X} {x : X}

/-- For computing the gauge part of a transformed configuration,
one may use a lift of its vertical adjoint transformation. -/
theorem actW_A_lift {k : X → SpinGaugeGroup} {u : X → GaugeGroup}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hu : SmoothWithin 1 u s x)
    (hk : SpinGaugeGroup.adj ∘ k = AdjointGaugeGroup.proj ∘ u) (c : Configuration X) :
    (Bundle.actWithin 1 1 k c s).A x = Bundle.gaugeWithin 1 1 u c.A s x := by
  have hw : Bundle.SmoothBundleMapWithin 1 1 1 u s x := (Bundle.smoothFrameWithin_one.mpr hu).smoothBundleMapWithin
  have he := Bundle.gaugeWithin_push AdjointGaugeGroup.proj hx hs hw c.A
  rw [Bundle.push_one, proj_push, proj_push] at he
  rw [Bundle.actWithin, Configuration.pair_A, nadj, hk]
  exact he

theorem act_vertical {c d : Configuration X} {u : X → GaugeGroup}
    (hu : Smooth 1 u) (hA : Bundle.gauge 1 1 u c.A = d.A)
    (hc : c.v = 0) (hd : d.v = 0) :
    Bundle.act 1 1 (SpinGaugeGroup.gauge ∘ u) c = d := by
  refine Configuration.ext ?_ ?_
  · rw [← hA]
    funext x
    exact actW_A_lift (Set.mem_univ x) uniqueDiffOnLeaves_univ hu.smoothWithin
      (funext fun _ => SpinGaugeGroup.adj_gauge _) _
  · rw [Bundle.act, Bundle.actWithin, Configuration.pair_v, hd, hc]
    funext x
    exact map_zero _

end Yamabe.TorusCap.DiskBundle.SpinBundle

end

end

end OAI
