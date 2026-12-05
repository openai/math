module

public import OAI.Yamabe.Manifolds.Lie.Structure
public import OAI.Yamabe.Manifolds.SmoothBumps
import OAI.Yamabe.Manifolds.Lie.Exponential
import OAI.Yamabe.Manifolds.Smooth.Operations

namespace OAI

/-!
# Smooth paths and extension of germs

On a space with bumps, a germ with values in a connected Lie group
extends with arbitrarily small support.
-/

set_option autoImplicit false

namespace Yamabe.Manifolds.Lie
open Set Filter Topology

public section

variable (G : Type*) [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [PreconnectedSpace G]

/-- Smooth path between any two points of a connected Lie group. -/
theorem smooth_path (a b : G) :
    ∃ γ : ℝ → G, Smooth ⊤ γ ∧ γ 0 = a ∧ γ 1 = b := by
  have h (z : G) : ∃ γ : ℝ → G, Smooth ⊤ γ ∧ γ 0 = 1 ∧ γ 1 = z := by
    have hz : z ∈ Subgroup.closure (range (exp G)) := (closure_range_exp G).symm ▸ trivial
    induction hz using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨v, rfl⟩
      exact ⟨fun t => exp G (t • v), (smooth_exp G).comp (smooth_id.smul_const v), by simp, by simp⟩
    | one => exact ⟨_, smooth_const, rfl, rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨γ, hγ, hγ0, hγ1⟩ := hx
      obtain ⟨δ, hδ, hδ0, hδ1⟩ := hy
      exact ⟨fun t => γ t * δ t, hγ.gmul hδ, by simp [hγ0, hδ0], by simp only [hγ1, hδ1]⟩
    | inv x _ hx =>
      obtain ⟨γ, hγ, hγ0, hγ1⟩ := hx
      exact ⟨fun t => (γ t)⁻¹, hγ.ginv, by simp [hγ0], by simp only [hγ1]⟩
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := h (a⁻¹ * b)
  exact ⟨fun t => a * γ t, smooth_const.gmul hγ, by simp [hγ0], by simp [hγ1]⟩

/-- Represent a smooth germ by a globally smooth map with support in
a prescribed neighborhood. -/
theorem extend_germ {n : ℕ∞} {X : Type*} [TopologicalSpace X] [Space X] [HasSmoothBumps n X]
    {f : X → G} {x : X} {s : Set X} (hf : SmoothAt n f x) (hs : s ∈ 𝓝 x) :
    ∃ g : X → G, Smooth n g ∧ g =ᶠ[𝓝 x] f ∧ mulTSupport g ⊆ s := by
  let h y := (f x)⁻¹ * f y
  have hh : SmoothAt n h x := smoothAt_const.gmul hf
  have hx : h x = 1 := inv_mul_cancel _
  let l := fun y => log G (h y)
  have hl : SmoothAt n l x := ((smoothAt_log G).of_le le_top).comp_of_eq hh hx
  obtain ⟨χ, hχ, hsupp, hχx, -⟩ :=
    HasSmoothBumps.bump (n := n) (inter_mem hs (show { y | SmoothAt n l y } ∈ 𝓝 x from hl.eventually))
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := smooth_path G 1 (f x)
  let g := fun y => γ (χ y) * exp G (χ y • l y)
  have off (y : X) (hy : y ∉ tsupport χ) : g =ᶠ[𝓝 y] 1 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    simp [g, show χ z = 0 from hz, hγ0]
  refine ⟨g, fun y => ?_, ?_, ?_⟩
  · by_cases hy : y ∈ tsupport χ
    · exact ((hγ.of_le le_top).comp_smoothAt (hχ y)).gmul <|
        ((smooth_exp G).of_le le_top).comp_smoothAt ((hχ y).smul (hsupp hy).2)
    · exact smoothAt_const.congr_of_eventuallyEq (off y hy)
  · have ht : Tendsto h (𝓝 x) (𝓝 1) := hx ▸ hh.continuousAt
    filter_upwards [hχx, ht.eventually (exp_log_ee G)] with y hy he
    simp only [g, l, hy, hγ1, one_smul, he]
    exact mul_inv_cancel_left _ _
  · intro y hy
    by_cases h : y ∈ tsupport χ
    · exact (hsupp h).1
    · exact False.elim ((notMem_mulTSupport_iff_eventuallyEq.mpr (off y h)) hy)

end

end Yamabe.Manifolds.Lie

end OAI
