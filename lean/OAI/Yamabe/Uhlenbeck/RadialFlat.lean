module
public import OAI.Yamabe.Uhlenbeck.CovariantJets
public import OAI.Yamabe.Manifolds.ChartCalculus
public import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity

namespace OAI

/-! Utilities for implementing the Euclidean-coordinate gauge calculus. -/

public section

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Uhlenbeck.RadialGauge.Calculus

open Manifolds Set Filter Topology
open scoped ContDiff Yamabe.NormedInstances

variable
  {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {P : Bundle E4 G} {A : Connection E4 G} {s t : Set E4} {x : E4}
  {ρ : G →G (V ≃L[ℝ] V)} {v : E4 → V}

omit [LieGroup G] [CompleteSpace V] in
theorem sec_iff :
    SmoothSection P ρ v s ↔ ∀ x ∈ s, SmoothWithin ⊤ (fun y => ρ ((P.frame x y)⁻¹) (v y)) s x := by
  simp only [map_inv]
  rfl

theorem ud (hs : IsOpen s) : UniqueDiffOnLeaves s := uniqueDiffOnLeaves_selfModel.mpr hs.uniqueDiffOn
theorem univ_ud : UniqueDiffOnLeaves (univ : Set E4) := ud isOpen_univ

theorem bundle_regularWithin_univ (hn : RegularConnection P A s) (hx : x ∈ s) :
    P.RegularWithin ⊤ univ x :=
  hn.pb.regularAt (hn.op.mem_nhds hx)

theorem smoothConnectionWithin_univ (hn : RegularConnection P A s) (hx : x ∈ s) :
    P.SmoothConnectionWithin ⊤ A univ x :=
  (hn.conn x hx).mono_of_mem_nhdsWithin (mem_univ _) univ_ud (ud hn.op)
    (mem_nhdsWithin_of_mem_nhds (hn.op.mem_nhds hx)) ((hn.pb x hx).of_le le_top)

omit [LieGroup G] in
theorem frame_smoothWithin_univ {g : E4 → G} (hs : IsOpen s) (hg : P.SmoothFrameOn ⊤ g s) (hx : x ∈ s) :
    P.SmoothFrameWithin ⊤ g univ x :=
  (hg x hx).smoothFrameAt (hs.mem_nhds hx)

omit [CompleteSpace V] [LieGroup G] in
theorem vw_of_frame {g : E4 → G} (ht : IsOpen t)
    (hg : P.SmoothFrameOn ⊤ g t) (hx : x ∈ t)
    (hv : ContDiffOn ℝ ∞ (fun y => ρ ((g y)⁻¹) (v y)) t) :
    (P.push ρ).SmoothSectionWithin ⊤ v s x := by
  suffices (P.push ρ).SmoothSectionWithin ⊤ v univ x from this.mono (subset_univ _)
  apply ((frame_smoothWithin_univ ht hg hx).push ρ).smoothSectionWithin_iff.mpr
  simp only [map_inv] at hv
  exact SmoothAt.of_contDiffOn hv (ht.mem_nhds hx)

theorem tb : tangentBundle E4 = 1 := by
  apply Bundle.ext
  funext x y
  change (tangentBundle E4).frame x y = 1
  simp only [tangentBundle]
  split
  · rename_i h
    have hd : diff (coord x) y = .id ℝ E4 := by
      change diff id y = _
      rw [diff_selfModel, fderiv_id]
    rw [show h.choose = 1 from ContinuousLinearEquiv.coe_injective
      (h.choose_spec.trans hd)]
    rfl
  · rfl

end Yamabe.Uhlenbeck.RadialGauge.Calculus

end

end OAI
