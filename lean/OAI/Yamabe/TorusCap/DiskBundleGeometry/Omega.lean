module

public import OAI.Yamabe.TorusCap.DiskBundle.GaussData
import OAI.Yamabe.TorusCap.DiskBundleGeometry.Algebra
import OAI.Yamabe.TorusCap.DiskBundleGeometry.TubeIdentities
import OAI.Yamabe.Manifolds.SpaceFiniteDimensional

/-!
The proposed LC form is smooth globally (constant near the axis).
Also compute its collar pullback (`alpha_tube`): with profile constant there
we are left with the term 2π dφ, i.e. −2π dy.
-/

namespace OAI

public section
noncomputable section
namespace Yamabe.TorusCap.DiskBundleGeometry

open Manifolds DiskBundle Monopole Filter Set
open scoped Real Topology Yamabe.NormedInstances

lemma omega01_radial (p w) (t : ℝ) : omega01 p w (t • w.1, 0) = 0 := by
  rw [omega01_apply, darg_apply]
  by_cases h : w.1 = 0
  · simp [h]
  simp [Complex.real_smul, h]

lemma dense_pos : Dense {w | 0 < radius w} := by
  have h : Dense ({0}ᶜ : Set ℂ) := dense_compl_singleton _
  exact (h.prod (dense_univ (X := CoreTorus))).mono (fun w hw => norm_pos_iff.mpr hw.1)

variable {n : ℕ∞}

private lemma darg_smoothAt {w} (hw : 0 < radius w) : SmoothAt n darg w := by
  refine smoothAt_clm_iff.mpr fun v => ?_
  simp only [darg_apply]
  exact ((smoothAt_const.div smoothAt_fst (norm_pos_iff.mp hw)).clm Complex.imCLM).div_const _

lemma smooth_omega01 (p) : Smooth n (omega01 p) := by
  intro w
  by_cases hw : 0 < radius w
  · have hd : Smooth ⊤ (profileSlope p) := smooth_iff.mpr (coordinate_identities.slope_smooth p)
    have ht := (hd.of_le (le_top (a := n))).comp_smoothAt (tube_identities.sa_rd hw)
    let L : Vec →L[ℝ] ℝ := cigarTwist p ∘L .snd ..
    exact (((smoothAt_const (y := 2 * π)).sub ht).smul (darg_smoothAt hw)).sub
      (ht.smul (smoothAt_const (y := L)))
  · have hw' : radius w < 1 / 100 := (not_lt.mp hw).trans_lt (by norm_num)
    apply (smoothAt_const (y := omega01 p w)).congr_of_eventuallyEq
    filter_upwards [tube_identities.continuous_rd.continuousAt.eventually (gt_mem_nhds hw')] with x hx
    refine ContinuousLinearMap.ext fun v => ?_
    rw [coordinate_identities.omega01_small p _ hx, coordinate_identities.omega01_small p _ hw']

lemma smooth_alphaAmbient (p) : Smooth n (alphaAmbient p) := by
  refine smooth_clm_iff.mpr fun v => ?_
  exact (((smooth_omega01 p).clm_apply smooth_const).smul smooth_const)

lemma alpha_tube {p z} (hz : z ∈ (tube p).domain) (v) :
    Connection.pullWithin (tube p) (tube p).domain (alpha p) z v = (-2 * π * v.2 1) • gen01 := by
  change alpha p (tube p z) (diffWithin (tube p) _ z v) = _
  rw [alpha_apply, val_tube hz, tube_identities.diffWithin_tube hz]
  unfold markedPolar markedPolarTan
  have hr := (tube_r_mem hz).1
  rw [coordinate_identities.omega01_polar p
    ((reverseRadius z).1, -(reverseRadius z).2 1, (reverseRadius z).2 0 + p.multiplicity • (reverseRadius z).2 1,
      (reverseRadius z).2 2 + p.index • (reverseRadius z).2 1)
    (lt_trans (by norm_num) hr)]
  dsimp only
  rw [coordinate_identities.slope_large p (lt_trans (by norm_num) hr)]
  ring_nf

end Yamabe.TorusCap.DiskBundleGeometry

end

end

end OAI
