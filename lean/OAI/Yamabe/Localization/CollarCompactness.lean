module
public import OAI.Yamabe.Localization.CollarSolutions
public import OAI.Yamabe.Manifolds.Bundle.SmoothConvergence
import OAI.Yamabe.Localization.LayerRestriction
import OAI.Yamabe.Localization.FlatPullback
import OAI.Yamabe.Localization.EnergyControl
import OAI.Yamabe.Localization.FlatLimit
import OAI.Yamabe.Localization.BoundaryCompactness
import OAI.Yamabe.Manifolds.Bundle.ConfigConvergence
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Space.Basic

namespace OAI

/-! # Compactness on a full cuff -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.Localization.Seam

open Frontier
open Filter Topology Set Manifolds Monopole TorusCap TorusCap.Boundary.Collar
open scoped Yamabe.NormedInstances

namespace CollarRestriction
abbrev t := Layer.tube .both
abbrev Y := Layer .both
abbrev Bt := (1 : Bundle Y SpinGaugeGroup)
abbrev q := Layer.equation .both

lemma open_core : IsOpen cuffCore :=
  isOpen_Ioo.prod isOpen_univ

def K : Set Cyl := Icc (-(1/5)) (1/5) ×ˢ univ

lemma core_K : cuffCore ⊆ K :=
  prod_mono Ioo_subset_Icc_self Subset.rfl

lemma K_dom : K ⊆ t.domain := by
  change (Icc _ _ ×ˢ _) ⊆ (Ioo (-(1/4)) (1/4) ×ˢ _)
  exact prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num)) Subset.rfl

lemma core_dom : cuffCore ⊆ t.domain :=
  core_K.trans K_dom

lemma imageK : IsCompact (t.embedding '' K) :=
  (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
    ((Layer.good .both).smoothOn.continuousOn.mono K_dom)

lemma step_so : SmoothOn ⊤ t.embedding cuffCore :=
  (Layer.good .both).smoothOn.mono core_dom

structure Realizes (L ε : ℝ) (z : Configuration Cyl) (w : Configuration Y) : Prop where
  smooth : Bt.SmoothConfig ⊤ w
  sol : q.operator Bt w = 0
  smallEnergy : SmallEnergyOn q Bt w L ε univ
  equation : EqOn (Configuration.pull t.embedding w) z cuffCore

lemma realize {L ε : ℝ} {z : Configuration Cyl} (hz : CollarSolution L ε z) :
    ∃ w, Realizes L ε z w := by
  obtain ⟨X,s,B,r,z,h,side,width,sm,sol,d,rfl⟩ := hz
  obtain ⟨w,sw,sol',d',eq⟩ := Layer.restrict h side width sm sol d
  refine ⟨w,sw,sol',d',fun x hx => ?_⟩
  rw [← eq (core_dom hx), cutConfig]
  have e : (1 : FramedBundle Y Tor3 SpinGaugeGroup).frame⁻¹ = 1 := inv_one
  rw [e]
  change _ = (1 : Bundle Cyl SpinGaugeGroup).actWithin 1 1 _ _ x
  rw [Bundle.actWithin_one, Configuration.pullW_of_mem (mem_of_superset (open_core.mem_nhds hx) core_dom)]

variable {I : Type} {U : Ultrafilter I} {L : ℝ} {ε : I → ℝ}
  {z : I → Configuration Cyl} {w : I → Configuration Y}

lemma land (he : Tendsto ε U (𝓝 0))
    (hw : ∀ᶠ i in U, Realizes L (ε i) (z i) (w i)) :
    ∃ W, IsOpen W ∧ MapsTo t.embedding cuffCore W ∧
      ∃ u w₀, Patch.SmoothGaugeLimit U q Bt w u w₀ W ∧ ∀ x ∈ W, SpinlessFlatAt Bt w₀ x := by
  have tame : ∀ᶠ i in U, Patch.CurvatureControlled q Bt (w i) L := by
    filter_upwards [hw, he.eventually (gt_mem_nhds Patch.curvatureThreshold_pos)] with i h d
    exact curvatureControlled_of_smallEnergy d.le h.smooth h.sol h.smallEnergy
  have hb : Bt.Regular ⊤ := Bundle.regular_one
  have hq : q.RegularBackground Bt.rotationBundle := (Layer.collarCompatible .both).validEquation
  obtain ⟨W,ho,hK,u,w₀,arr,_⟩ := Patch.uhlenbeck_interior hb hq tame _ imageK
  obtain ⟨spin,flat⟩ := Seam.smallEnergy_limitFlat hb hq he
    (hw.mono fun i h => ⟨h.smooth,h.smallEnergy⟩) ho arr.gauge arr.conv
  exact ⟨W, ho, fun x hx => hK ⟨_, core_K hx, rfl⟩, u, w₀, arr,
    fun x hx => ⟨arr.smooth x hx, spin x hx, flat x hx⟩⟩

lemma act_eq {z : Configuration Cyl} {w : Configuration Y}
    (he : EqOn (Configuration.pull t.embedding w) z cuffCore)
    {W : Set Y} (ho : IsOpen W) (hm : MapsTo t.embedding cuffCore W)
    {u : Y → SpinGaugeGroup} (g : Bt.GaugeOn Bt ⊤ u W) :
    EqOn (Configuration.pull t.embedding (Bt.act Bt u w))
      ((1 : Bundle Cyl SpinGaugeGroup).act 1 (u ∘ t.embedding) z) cuffCore := by
  intro x hx
  refine (Bundle.pullWithin_actWithin (mem_univ x) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ
    (((step_so x hx).smoothAt (open_core.mem_nhds hx)).of_le le_top)
    (mapsTo_univ _ _)
    (((g.smoothBundleMapOn _ (hm hx)).smoothBundleMapAt (ho.mem_nhds (hm hx))).of_le le_top) w).trans ?_
  exact Bundle.actWithin_congr (mem_univ x) (EventuallyEq.refl _ _) (he hx)

end CollarRestriction
open CollarRestriction

public theorem collar_limit
    {I : Type} {U : Ultrafilter I} {L : ℝ} {ε : I → ℝ} (he : Tendsto ε U (𝓝 0))
    {z : I → Configuration Cyl} (hz : ∀ᶠ i in U, CollarSolution L (ε i) (z i)) :
    let B : Bundle Cyl SpinGaugeGroup := 1
    ∃ (u : I → Cyl → SpinGaugeGroup) (z₀ : Configuration Cyl),
      (∀ᶠ i in U, B.GaugeOn B ⊤ (u i) cuffCore) ∧
      B.ConfigConvergesOn U ⊤ (fun i => B.act B (u i) (z i)) z₀ cuffCore ∧
      (∀ x ∈ cuffCore, z₀.v x = 0) ∧
      (∀ x ∈ cuffCore, B.adjointGaugeBundle.curvature z₀.A x = 0) := by
  intro B
  obtain ⟨w,hw⟩ := (hz.mono fun i h => realize h).choice
  obtain ⟨W,ho,hm,u,w₀,arr,hflat⟩ := land he hw
  let z₀ := Configuration.pull t.embedding w₀
  have still (x) (hx : x ∈ cuffCore) : SpinlessFlatAt B z₀ x :=
    (hflat _ (hm hx)).pull
      ((step_so x hx).smoothAt (open_core.mem_nhds hx)) Bundle.regular_one
  refine ⟨fun i => u i ∘ t.embedding, z₀, arr.gauge.mono (fun i g => g.pull step_so hm),
    ?_, fun x hx => (still x hx).spin, fun x hx => (still x hx).flat⟩
  refine (arr.conv.pull Bundle.regular_one.regularOn (uniqueDiffOnLeaves_of_isOpen ho) open_core step_so hm).congr ?_ (eqOn_refl _ _)
  filter_upwards [hw, arr.gauge] with i h g
  exact (act_eq h.equation ho hm g).symm

end Yamabe.Localization.Seam

end
end OAI
