module

public import OAI.Yamabe.Manifolds.LieData.Construction
public import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothGroups

namespace OAI

/-!
# Basics and topology of Lie groups
-/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds
open Set Filter Topology
open scoped Yamabe.NormedInstances

universe u v

variable {G : Type*} [Group G] [TopologicalSpace G] [Space G]

namespace LieData

variable (d : LieData G)

theorem exp_zero : d.exp 0 = 1 := by
  apply mul_right_cancel (b := d.exp 0)
  simpa using (d.exp_add_smul 0 0 0).symm

theorem log_one : d.log 1 = 0 := d.exp_zero ▸ d.log_exp_eventually.self_of_nhds

end LieData

variable (G) [LieGroup G]

namespace Lie

@[simp] theorem exp_zero : exp G 0 = 1 := LieGroup.data.exp_zero
@[simp] theorem log_one : log G 1 = 0 := LieGroup.data.log_one

@[fun_prop]
theorem continuous_exp : Continuous (exp G) := (smooth_exp G).continuous

theorem continuousAt_log : ContinuousAt (log G) 1 := (smoothAt_log G).continuousAt

theorem tendsto_exp : Tendsto (exp G) (𝓝 0) (𝓝 1) :=
  exp_zero G ▸ (continuous_exp G).continuousAt

theorem tendsto_log : Tendsto (log G) (𝓝 1) (𝓝 0) :=
  log_one G ▸ continuousAt_log G

theorem map_exp_nhds : map (exp G) (𝓝 0) = 𝓝 1 := by
  refine le_antisymm (tendsto_exp G) (le_trans ?_ (map_mono (tendsto_log G)))
  have h : exp G ∘ log G =ᶠ[𝓝 1] id := exp_log_ee G
  rw [map_map, map_congr h, map_id]

theorem map_log_nhds : map (log G) (𝓝 1) = 𝓝 0 := by
  have h : log G ∘ exp G =ᶠ[𝓝 0] id := log_exp_ee G
  rw [← map_exp_nhds, map_map, map_congr h, map_id]

end Lie

namespace LieCharts
open Lie

scoped instance (priority := 50) : T2Space G := by
  apply IsTopologicalGroup.t2Space_of_one_sep
  intro g hg
  by_cases h : log G g = 0
  · refine ⟨{x | exp G (log G x) = x}, exp_log_ee G, fun hmem ↦ hg ?_⟩
    simpa only [h, exp_zero] using (show exp G (log G g) = g from hmem).symm
  · exact ⟨{x | log G x ≠ log G g},
      (tendsto_log G).eventually (eventually_ne_nhds (Ne.symm h)), fun hm ↦ hm rfl⟩

scoped instance (priority := 50) : FirstCountableTopology G := by
  constructor
  intro x
  have h : map (Homeomorph.mulLeft x) (𝓝 1) = 𝓝 x := by
    rw [Homeomorph.map_nhds_eq]
    exact congrArg _ (mul_one _)
  rw [← h, ← map_exp_nhds]
  infer_instance

end LieCharts

/-! ## Automation -/

variable {X : Type*} [TopologicalSpace X] [Space X] {n : ℕ∞} {s : Set X} {x : X}

@[jet]
theorem SmoothWithin.lie_exp {f : X → Lie G} (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun y ↦ Lie.exp G (f y)) s x :=
  ((Lie.smooth_exp G).of_le le_top).smoothAt.comp_smoothWithin hf

variable {G}

@[jet]
theorem SmoothWithin.lie_log {f : X → G} (hf : SmoothWithin n f s x) (hx : f x = 1) :
    SmoothWithin n (fun y ↦ Lie.log G (f y)) s x := by
  have h : SmoothAt n (Lie.log G) (f x) := hx.symm ▸ (Lie.smoothAt_log G).of_le le_top
  exact h.comp_smoothWithin hf

end Yamabe.Manifolds

end

end

end OAI
