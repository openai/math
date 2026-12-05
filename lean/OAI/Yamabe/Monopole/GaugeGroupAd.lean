module
public import OAI.Yamabe.Monopole.GaugeGroupLie
public import OAI.Yamabe.Monopole.GaugeAdjointIdentities

namespace OAI

public section
noncomputable section

namespace Yamabe.Monopole
open Yamabe.Manifolds
open scoped InnerProductSpace

namespace GaugeGroup

abbrev ad : GaugeGroup →G (GaugeAlgebra ≃L[ℝ] GaugeAlgebra) := Lie.Ad GaugeGroup

@[simp] theorem ad_proj (x : CoveringGaugeGroup) : ad (proj x) = CoveringGaugeGroup.ad x := by
  apply ContinuousLinearEquiv.ext
  funext v
  simpa only [dLie_proj, ContinuousLinearMap.id_apply] using (proj.dLie_Ad x v).symm

theorem lie_ad : Lie.ad GaugeGroup = GaugeAlgebra.bracket := by
  change Lie.ad GaugeGroup = Lie.ad CoveringGaugeGroup
  have h : ad.comp proj = CoveringGaugeGroup.ad := SmoothGroupHom.ext ad_proj
  have := congrArg SmoothGroupHom.dLie h
  rw [SmoothGroupHom.dLie_comp, dLie_proj] at this
  exact this

@[simp] theorem norm_ad (x : GaugeGroup) (v : GaugeAlgebra) : ‖ad x v‖ = ‖v‖ := by
  induction x using ind with | proj x =>
    rw [ad_proj]
    exact CoveringGaugeGroup.norm_ad _ _

@[simp] theorem inner_ad (x : GaugeGroup) (u v : GaugeAlgebra) :
    ⟪ad x u, ad x v⟫_ℝ = ⟪u, v⟫_ℝ :=
  LinearIsometry.inner_map_map (⟨(ad x).toLinearMap, norm_ad x⟩ : GaugeAlgebra →ₗᵢ[ℝ] GaugeAlgebra) u v

theorem node_ad (x : GaugeGroup) (i : Node) (v : GaugeAlgebra) :
    GaugeAlgebra.node i (ad x v) = ad x (GaugeAlgebra.node i v) := by
  induction x using ind with | proj x =>
    rw [ad_proj]
    exact CoveringGaugeGroup.node_ad _ _ _

@[simp] theorem last_ad (x : GaugeGroup) (v : GaugeAlgebra) : GaugeAlgebra.last (ad x v) = GaugeAlgebra.last v := by
  induction x using ind with | proj x =>
    rw [ad_proj]
    exact CoveringGaugeGroup.last_ad _ _

@[simp] theorem ad_circle_vec (x : GaugeGroup) (v : ℝ) : ad x (GaugeAlgebra.circle v) = GaugeAlgebra.circle v := by
  induction x using ind with | proj x =>
    rw [ad_proj]
    exact CoveringGaugeGroup.ad_circle_vec _ _

@[simp] theorem ad_circle (c : Circle) : ad (circle c) = 1 := by
  rw [← proj_circle, ad_proj]
  exact CoveringGaugeGroup.ad_circle _

end GaugeGroup

namespace AdjointGaugeGroup

abbrev ad : AdjointGaugeGroup →G (GaugeAlgebra ≃L[ℝ] GaugeAlgebra) := Lie.Ad AdjointGaugeGroup

@[simp] theorem ad_proj (x : GaugeGroup) : ad (proj x) = GaugeGroup.ad x := by
  apply ContinuousLinearEquiv.ext
  funext v
  simpa only [dLie_proj, ContinuousLinearMap.id_apply] using (proj.dLie_Ad x v).symm

theorem lie_ad : Lie.ad AdjointGaugeGroup = GaugeAlgebra.bracket := by
  rw [← GaugeGroup.lie_ad]
  have h : ad.comp proj = GaugeGroup.ad := SmoothGroupHom.ext ad_proj
  have := congrArg SmoothGroupHom.dLie h
  rw [SmoothGroupHom.dLie_comp, dLie_proj] at this
  exact this

@[simp] theorem norm_ad (x : AdjointGaugeGroup) (v : GaugeAlgebra) : ‖ad x v‖ = ‖v‖ := by
  induction x using ind with | proj x =>
    rw [ad_proj]
    exact GaugeGroup.norm_ad _ _

@[simp] theorem inner_ad (x : AdjointGaugeGroup) (u v : GaugeAlgebra) :
    ⟪ad x u, ad x v⟫_ℝ = ⟪u, v⟫_ℝ :=
  LinearIsometry.inner_map_map (⟨(ad x).toLinearMap, norm_ad x⟩ : GaugeAlgebra →ₗᵢ[ℝ] GaugeAlgebra) u v

theorem node_ad (x : AdjointGaugeGroup) (i : Node) (v : GaugeAlgebra) :
    GaugeAlgebra.node i (ad x v) = ad x (GaugeAlgebra.node i v) := by
  induction x using ind with | proj x =>
    rw [ad_proj]
    exact GaugeGroup.node_ad _ _ _

@[simp] theorem last_ad (x : AdjointGaugeGroup) (v : GaugeAlgebra) : GaugeAlgebra.last (ad x v) = GaugeAlgebra.last v := by
  induction x using ind with | proj x =>
    rw [ad_proj]
    exact GaugeGroup.last_ad _ _

@[simp] theorem ad_circle_vec (x : AdjointGaugeGroup) (v : ℝ) : ad x (GaugeAlgebra.circle v) = GaugeAlgebra.circle v := by
  induction x using ind with | proj x =>
    rw [ad_proj]
    exact GaugeGroup.ad_circle_vec _ _

@[simp] theorem ad_circle (c : Circle) : ad (circle c) = 1 := by
  rw [← proj_circle, ad_proj]
  exact GaugeGroup.ad_circle _

end AdjointGaugeGroup

@[simp] theorem GaugeGroup.ad_z : GaugeGroup.ad GaugeGroup.z = 1 := by
  rw [← AdjointGaugeGroup.ad_proj, AdjointGaugeGroup.proj_z, map_one]

@[simp] theorem GaugeGroup.ad_triFlip : GaugeGroup.ad GaugeGroup.triFlip = 1 := by simp [GaugeGroup.triFlip]

end Yamabe.Monopole

end

end

end OAI
