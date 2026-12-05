module
public import OAI.Yamabe.Manifolds.SmoothGroupHom.CoveringHom
public import OAI.Yamabe.Manifolds.Lie.Exponential
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace OAI

public section
namespace Yamabe.Manifolds.SmoothGroupHom

open Function Filter Topology

variable {G H : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [Group H] [TopologicalSpace H] [Space H] [LieGroup H] {p : G →G H}

lemma surjective_dLie_of_open (h : IsOpenMap p) : Surjective p.dLie := by
  have m : map p.dLie (𝓝 0) = 𝓝 0 := by
    have e : (Lie.log H ∘ (p ∘ Lie.exp G)) =ᶠ[𝓝 0] p.dLie := p.log_map_exp_ee
    rw [← map_congr e, ← map_map, ← map_map, Lie.map_exp_nhds,
      h.map_nhds_eq p.continuous.continuousAt, map_one, Lie.map_log_nhds]
  have r : Set.range p.dLie ∈ 𝓝 0 := m ▸ range_mem_map
  intro y
  have t : Tendsto (fun x : ℝ => x • y) (𝓝[≠] 0) (𝓝 0) := by
    rw [← zero_smul ℝ y]
    exact (continuousAt_id.smul continuousAt_const).mono_left nhdsWithin_le_nhds
  obtain ⟨x,⟨a,ha⟩,hx⟩ := ((t.eventually r).and self_mem_nhdsWithin).exists
  exact ⟨x⁻¹ • a, by rw [map_smul, ha, inv_smul_smul₀ (show x ≠ 0 from hx)]⟩

lemma bijective_dLie_of_covering (h : IsCoveringMap p) : Bijective p.dLie := by
  refine ⟨fun {x y} e => Lie.exp_smul_inj G (congrFun ?_), surjective_dLie_of_open h.isOpenMap⟩
  apply h.eq_of_comp_eq _ _ _ 0
  · simp
  · fun_prop
  · fun_prop
  · ext t
    simp only [Function.comp_apply, map_exp, map_smul, e]

lemma IsCover.bijective_dLie (hp : p.IsCover) : Bijective p.dLie :=
  bijective_dLie_of_covering hp.isCoveringMap

lemma IsCover.of_bijective_dLie (surj : Surjective p) (bij : Bijective p.dLie) : p.IsCover := by
  let e : Lie G ≃L[ℝ] Lie H := ContinuousLinearEquiv.ofBijective p.dLie
    (LinearMap.ker_eq_bot.mpr bij.injective) (LinearMap.range_eq_top.mpr bij.surjective)
  have sm : Smooth ⊤ e.symm := .of_contDiff e.symm.contDiff
  refine ⟨surj, Lie.exp G ∘ e.symm ∘ Lie.log H,
    (Lie.smooth_exp G).comp_smoothAt (sm.comp_smoothAt (Lie.smoothAt_log H)), ?_, ?_⟩
  · filter_upwards [p.map_log_ee, Lie.exp_log_ee G] with g hg he
    dsimp
    rw [← hg, show e.symm (p.dLie (Lie.log G g)) = _ from e.symm_apply_apply _, he]
  · filter_upwards [Lie.exp_log_ee H] with g hg
    dsimp
    rw [map_exp, show p.dLie (e.symm (Lie.log H g)) = _ from e.apply_symm_apply _, hg]

lemma IsCover.of_cover (hp : Winding.CoveringHom p.toMonoidHom) : p.IsCover :=
  .of_bijective_dLie hp.surjective (bijective_dLie_of_covering hp.covering)

end Yamabe.Manifolds.SmoothGroupHom

end

end OAI
