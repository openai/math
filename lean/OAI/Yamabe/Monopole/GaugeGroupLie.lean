module
public import OAI.Yamabe.Monopole.QuotientCharts
public import OAI.Yamabe.Manifolds.Lie.Basic
public import OAI.Yamabe.Monopole.GaugeGroup
public import OAI.Yamabe.Monopole.GaugeLie
public import OAI.Yamabe.Manifolds.Lie.Exponential

namespace OAI

noncomputable section

namespace Yamabe.Monopole.SmoothCover
open Yamabe.Manifolds Filter Topology

variable {G Q : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Group Q] [TopologicalSpace Q] [Space Q] [SmoothGroup Q] [Unparameterized Q]
    {q : G →G Q} (h : SmoothCover q)

public def localSection : Q → G := (h.inverse 1).choose

omit [LieGroup G] [SmoothGroup Q] [Unparameterized Q] in
public theorem localSection_spec :
    SmoothAt ⊤ h.localSection 1 ∧ (∀ᶠ y in 𝓝 1, q (h.localSection y) = y) ∧
    (∀ᶠ x in 𝓝 1, h.localSection (q x) = x) ∧ h.localSection 1 = 1 := by
  unfold localSection
  have inv := (h.inverse 1).choose_spec
  exact ⟨by simpa using inv.1, by simpa using inv.2.2, inv.2.1,
    by simpa using inv.2.1.self_of_nhds⟩

@[reducible, expose]
public def lieData : LieData Q :=
  { toSmoothGroup := inferInstance
    toUnparameterized := inferInstance
    Lie := Lie G
    exp := fun x => q (Lie.exp G x)
    log := fun x => Lie.log G (h.localSection x)
    smooth_exp := h.smooth.comp (Lie.smooth_exp G)
    smoothAt_log := (Lie.smoothAt_log G).comp_of_eq h.localSection_spec.1 h.localSection_spec.2.2.2
    log_exp_eventually := by
      have c : Tendsto (Lie.exp G) (𝓝 0) (𝓝 1) := Lie.tendsto_exp G
      filter_upwards [c.eventually h.localSection_spec.2.2.1, Lie.log_exp_ee G] with x ix lx
      rwa [ix]
    exp_log_eventually := by
      have c : Tendsto h.localSection (𝓝 1) (𝓝 1) := by
        simpa [h.localSection_spec.2.2.2] using h.localSection_spec.1.continuousAt.tendsto
      filter_upwards [c.eventually (Lie.exp_log_ee G), h.localSection_spec.2.1] with x ex ix
      rwa [ex]
    exp_add_smul a b x := by rw [Lie.exp_add_smul, map_mul] }

@[reducible, expose]
public def lGroup : LieGroup Q := LieGroup.of h.lieData

public theorem dLie :
    letI := h.lGroup
    q.dLie = ContinuousLinearMap.id ℝ (Lie G) := by
  let := h.lGroup
  change fderiv ℝ (fun x : Lie Q => Lie.log Q (Lie.exp Q x)) 0 = _
  exact ((hasFDerivAt_id (𝕜 := ℝ) (0 : Lie Q)).congr_of_eventuallyEq
    (Lie.log_exp_ee Q)).fderiv

end Yamabe.Monopole.SmoothCover

end
end OAI

namespace OAI

public section
noncomputable section

namespace Yamabe.Monopole
open Yamabe.Manifolds

namespace GaugeGroup

@[reducible]
instance : LieGroup GaugeGroup := proj_smoothCover.lGroup

@[simp] theorem dLie_proj : proj.dLie = ContinuousLinearMap.id ℝ GaugeAlgebra :=
  proj_smoothCover.dLie

@[simp] theorem dLie_circle : circle.dLie = GaugeAlgebra.circle := by
  rw [show circle = proj.comp CoveringGaugeGroup.circleG by apply SmoothGroupHom.ext; intro; simp, SmoothGroupHom.dLie_comp]
  simp

@[simp] theorem dLie_node (i : Fin 3) : (node i).dLie = GaugeAlgebra.incl i := by
  rw [show node i = proj.comp (CoveringGaugeGroup.inclG i) by apply SmoothGroupHom.ext; intro; simp, SmoothGroupHom.dLie_comp]
  simp

end GaugeGroup

namespace AdjointGaugeGroup

@[reducible]
instance : LieGroup AdjointGaugeGroup := proj_smoothCover.lGroup

@[simp] theorem dLie_proj : proj.dLie = ContinuousLinearMap.id ℝ GaugeAlgebra :=
  proj_smoothCover.dLie

@[simp] theorem dLie_circle : circle.dLie = GaugeAlgebra.circle := by
  rw [show circle = proj.comp GaugeGroup.circle by apply SmoothGroupHom.ext; intro; simp, SmoothGroupHom.dLie_comp]
  simp

@[simp] theorem dLie_node (i : Fin 3) : (node i).dLie = GaugeAlgebra.incl i := by
  rw [show node i = proj.comp (GaugeGroup.node i) by apply SmoothGroupHom.ext; intro; simp, SmoothGroupHom.dLie_comp]
  simp

end AdjointGaugeGroup

@[simp] theorem GaugeGroup.dLie_dSq : dSq.dLie = (2 : ℝ) • GaugeAlgebra.last := by
  have h : dSq.comp proj = CoveringGaugeGroup.lastG * CoveringGaugeGroup.lastG := by apply SmoothGroupHom.ext; intro; simp [sq]
  simpa [two_smul] using congrArg SmoothGroupHom.dLie h

@[simp] theorem AdjointGaugeGroup.dLie_dSq : dSq.dLie = (2 : ℝ) • GaugeAlgebra.last := by
  have h : dSq.comp proj = GaugeGroup.dSq := by apply SmoothGroupHom.ext; intro; simp
  simpa using congrArg SmoothGroupHom.dLie h

end Yamabe.Monopole

end

end

end OAI
