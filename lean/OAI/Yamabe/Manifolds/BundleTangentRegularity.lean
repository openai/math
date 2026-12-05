module

public import OAI.Yamabe.Manifolds.SmoothWithin.TangentMap
public import OAI.Yamabe.Manifolds.Bundle.Tensors

namespace OAI

/-!
# Regularity of the tangent bundle
-/

public section
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8

open Filter Topology Set
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n : ℕ∞} {s : Set X} {x : X}

variable {a b : X}

theorem smoothAt_tangentBundle_change [RegularModel X (n+1)] (ha : x ∈ chartSource a)
    (hb : x ∈ chartSource b) :
    SmoothAt n (fun y => ((tangentBundle X).frame b y)⁻¹ * (tangentBundle X).frame a y) x := by
  have := reg_zero X (n+1)
  have H {a b : X} (ha : x ∈ chartSource a) (hb : x ∈ chartSource b) :
      SmoothWithin n (fun y => (((tangentBundle X).frame b y)⁻¹ * (tangentBundle X).frame a y).toContinuousLinearMap) univ x := by
    have h := smoothWithin_id.smoothWithin_diffWithin_tangentBundle (m := n) le_rfl (mem_univ x) uniqueDiffOnLeaves_univ ha hb
    rw [← diff] at h
    simp only [diff_id, id_eq] at h
    exact h
  exact smoothWithin_cle_iff_pair.mpr ⟨H ha hb, H hb ha⟩

theorem smoothFrameAt_tangentBundle_frame [RegularModel X (n+1)] (ha : x ∈ chartSource a) :
    (tangentBundle X).SmoothFrameAt n ((tangentBundle X).frame a) x :=
  smoothAt_tangentBundle_change ha (RegularModel.mem (n+1) _)

variable (X)

theorem regular_tangentBundle [RegularModel X (n+1)] : (tangentBundle X).Regular n := by
  have := reg_zero X (n+1)
  intro x
  refine ⟨tangentBundle_frame_self x, ?_⟩
  rw [nhdsWithin_univ, insert_eq_of_mem (mem_univ _)]
  exact (eventually_mem_set.mpr (chartSource_mem x)).mono fun y hy => ⟨tangentBundle_frame_self y, smoothFrameAt_tangentBundle_frame hy⟩

theorem regular_tangentBundle_of_le {m : ℕ∞} [RegularModel X m] (hn : n+1 ≤ m) :
    (tangentBundle X).Regular n := by
  have : RegularModel X (n+1) := reg_of_le hn
  exact regular_tangentBundle X

end Yamabe.Manifolds

end

end

end OAI
