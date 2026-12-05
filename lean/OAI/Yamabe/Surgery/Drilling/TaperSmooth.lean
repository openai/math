module

public import OAI.Yamabe.Surgery.Drilling.TaperProfileIdentities
public import OAI.Yamabe.Manifolds.Riemannian.Families
public import OAI.Yamabe.Manifolds.TorusCharts
import OAI.Yamabe.TorusCap.DiskBundleGeometry.Algebra
import OAI.Yamabe.TorusCap.DiskBundleGeometry.RadialIdentities
import OAI.Yamabe.Manifolds.Riemannian.SmoothFamilies
import OAI.Yamabe.Manifolds.TorusFlat
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace OAI

set_option autoImplicit false

namespace Yamabe.Surgery.Drilling.Taper

open Yamabe.Manifolds Yamabe.TorusCap
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Filter Set Topology

private lemma pos (R t r : ℝ) (hr : 0 ≤ r) : 0 < (profile R t r).det r :=
  coordinate_identities.det_pos _ hr (mer_pos R t) (zero_lt_one.trans_le (le_volume ..)) (det_pos ..)

public theorem solder_det_pos :
    ∀ (R t : ℝ) (w : ℂ × CoreTorus),
      0 < ((solder R t w) ∘L DiskBundle.std.symm).det := by
  intro R t w
  rw [solder, coordinate_identities.det_coframeMap]
  exact pos _ _ _ (norm_nonneg _)

public theorem solder_inv :
    ∀ (R t : ℝ) (w : ℂ × CoreTorus), (solder R t w).IsInvertible := by
  intro R t w
  exact coordinate_identities.invertible_coframeMap _ _ (pos _ _ _ (norm_nonneg _)).ne'

public theorem solder_smooth :
    ∀ {R : ℝ}, 1 ≤ R →
      Smooth ⊤ (fun z : ℝ × (ℂ × CoreTorus) ↦ solder R z.1 z.2) := by
  intro R hR x
  let d := fun y : ℝ × (ℂ × CoreTorus) ↦ profile R y.1 ‖y.2.1‖
  by_cases hx : 0 < ‖x.2.1‖
  · have hn : SmoothAt ⊤ (fun z : ℂ ↦ ‖z‖) x.2.1 := by
      apply SmoothAt.of_eventually_contDiffAt
      filter_upwards [eventually_ne_nhds (norm_pos_iff.mp hx)] with z hz
      exact contDiffAt_norm ℝ hz
    have hc : SmoothAt ⊤ (fun y : ℝ × (ℂ × CoreTorus) ↦ (y.1, ‖y.2.1‖)) x :=
      smoothAt_fst.prodMk (hn.comp_of_eq smoothAt_snd.fst rfl)
    exact radial_identities.sw (d := d) smoothWithin_snd hx
      ((Smooth.of_contDiff (mer_smooth R)).comp_smoothAt hc)
      ((Smooth.of_contDiff (volume_smooth R)).comp_smoothAt hc)
      ((Smooth.of_contDiff (frame_smooth R)).comp_smoothAt hc)
  · have hu : ∀ᶠ y in 𝓝 x, ‖y.2.1‖ ≤ 1/100 :=
      continuousAt_snd.fst.norm.eventually
        (ge_mem_nhds ((not_lt.mp hx).trans_lt (by norm_num)))
    refine radial_identities.sw_flat (d := d) smoothWithin_snd ?_ ?_
    · filter_upwards [hu.filter_mono nhdsWithin_le_nhds] with y hy
      obtain ⟨h1,h2,_⟩ := profile_center y.1 hR hy
      exact ⟨h1,h2⟩
    · have hs : SmoothAt ⊤ (fun y : ℝ × (ℂ × CoreTorus) ↦ (profile R y.1 0).frame) x :=
        (Smooth.of_contDiff (frame_smooth R)).comp_smoothAt (smoothAt_fst.prodMk smoothAt_const)
      exact hs.congr_of_eventuallyEq (hu.mono fun y hy ↦ (profile_center y.1 hR hy).2.2)

public theorem solder_fam :
    ∀ {R : ℝ}, 1 ≤ R → Solder.RegularFamily 1 ⊤ (solder R) := by
  intro R hR t w
  constructor
  · rw [tangentBundle_flat]
    exact solder_smooth hR (t,w)
  · exact .of_forall fun _ ↦ solder_inv ..

public theorem metric_fam :
    ∀ {R : ℝ}, 1 ≤ R →
      Riemannian.MetricFamily ⊤ (fun t ↦ Solder.metric (solder R t)) := by
  intro R hR t w
  exact Solder.RegularFamilyWithin.metric_one (solder_fam hR t w)

public theorem solder_good :
    ∀ {R : ℝ}, 1 ≤ R → ∀ t, Solder.Regular 1 ⊤ (solder R t) := by
  intro R hR t w
  exact Solder.RegularFamilyWithin.regularWithin (solder_fam hR t w)

end Yamabe.Surgery.Drilling.Taper

end OAI
