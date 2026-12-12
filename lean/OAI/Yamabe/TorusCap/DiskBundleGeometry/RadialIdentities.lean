module

public import OAI.Yamabe.TorusCap.DiskBundleRadialData
import OAI.Yamabe.Manifolds.TorusFlat
import OAI.Yamabe.TorusCap.DiskBundleGeometry.TubeIdentities
import OAI.Yamabe.TorusCap.DiskBundleGeometry.Algebra
import OAI.Yamabe.Manifolds.TorusSpectrum
import OAI.Yamabe.Fredholm.LinearSign
import OAI.Yamabe.Manifolds.BundleTangentFrame
import OAI.Yamabe.Manifolds.SpaceFiniteDimensional
import OAI.Yamabe.Manifolds.Smooth.Operations

/-!
Smoothness of radial coframes and orientation.

We work parametrically (smooth families of points and coefficients);
in finite dimensions we test smoothness of linear maps pointwise.
Away from the core, all the factors in the Cartesian formula are smooth.
To handle the core, use the cancellation in `solder_flat`; only the Cartesian
point and `frame` need be smooth when vol=1 and mer=2πr locally (mer itself
need not be smooth there). Then specialize to the cigar data.
-/

namespace OAI

noncomputable section
namespace Yamabe.TorusCap.DiskBundleGeometry
open DiskBundle Manifolds Filter Set
open scoped Real Topology

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Fredholm
variable {X : Type} [TopologicalSpace X] [Space X] {n : ℕ∞} {s : Set X} {x : X}

private lemma smoothWithinAt_mk {f g h i : X → ℝ}
    (hf : SmoothWithin n f s x) (hg : SmoothWithin n g s x) (hh : SmoothWithin n h s x) (hi : SmoothWithin n i s x) :
    SmoothWithin n (fun y => E4.mk (f y) (g y) (h y) (i y)) s x := by
  have ha : SmoothWithin n (fun y => ![f y, g y, h y, i y]) s x := by
    refine smoothWithin_pi.mpr fun j => ?_
    fin_cases j
    · exact hf
    · exact hg
    · exact hh
    · exact hi
  exact ha.clm E4.equiv.symm.toContinuousLinearMap

private lemma smooth_rotCos : Smooth n rotCos := smooth_toCircle.clm Complex.reCLM
private lemma smooth_rotSin : Smooth n rotSin := smooth_toCircle.clm Complex.imCLM

private lemma smooth_rot01 : Smooth n rot01 := by
  intro x
  refine smoothWithin_clm_iff.mpr fun v => ?_
  simp only [rot01_apply]
  exact smoothWithinAt_mk
    ((smooth_rotCos.smoothWithin.mul smoothWithin_const).sub (smooth_rotSin.smoothWithin.mul smoothWithin_const))
    ((smooth_rotSin.smoothWithin.mul smoothWithin_const).add (smooth_rotCos.smoothWithin.mul smoothWithin_const))
    smoothWithin_const smoothWithin_const

variable {d : X → Radial} {w : X → ℂ × CoreTorus}

private lemma smoothWithinAt_block {r : X → ℝ} (hr : SmoothWithin n r s x) (hx : 0 < r x)
    (hm : SmoothWithin n (fun y => (d y).mer) s x) (hv : SmoothWithin n (fun y => (d y).vol) s x)
    (hf : SmoothWithin n (fun y => (d y).frame) s x) :
    SmoothWithin n (fun y => (d y).block (r y)) s x := by
  have hne : ∀ᶠ y in 𝓝[insert x s] x, r y ≠ 0 :=
    hr.insert_self.continuousWithinAt.eventually (eventually_ne_nhds hx.ne')
  have h0 : SmoothWithin n (fun y => (d y).d0 (r y)) s x :=
    hv.congr_of_eventuallyEq_insert (hne.mono fun _ hy => ite_eq_right hy)
  have h1 : SmoothWithin n (fun y => (d y).d1 (r y)) s x :=
    (hm.div (smoothWithin_const.mul hr) (show 2 * π * r x ≠ 0 by positivity)).congr_of_eventuallyEq_insert
      (hne.mono fun _ hy => ite_eq_right hy)
  refine smoothWithin_clm_iff.mpr fun v => ?_
  simp only [Radial.block_apply, Radial.d2_apply]
  exact smoothWithinAt_mk (h0.mul smoothWithin_const)
    (h1.mul (smoothWithin_const.add ((smoothWithin_const.mul hr).mul smoothWithin_const)))
    (hf.clm_apply smoothWithin_const).fst (hf.clm_apply smoothWithin_const).snd

private lemma smoothWithinAt_coframeMap (hw : SmoothWithin n w s x) (hx : 0 < radius (w x))
    (hm : SmoothWithin n (fun y => (d y).mer) s x) (hv : SmoothWithin n (fun y => (d y).vol) s x)
    (hf : SmoothWithin n (fun y => (d y).frame) s x) :
    SmoothWithin n (fun y => (d y).coframeMap (w y)) s x := by
  have hb := smoothWithinAt_block ((tube_identities.sa_rd hx).comp_smoothWithin hw) hx hm hv hf
  have ha := (tube_identities.sa_arg (norm_pos_iff.mp hx)).comp_smoothWithin_of_eq hw.fst rfl
  exact (smooth_rot01.comp_smoothWithin ha.neg_circle).clm_comp
    (hb.clm_comp ((smooth_rot01.comp_smoothWithin ha).clm_comp smoothWithin_const))

private lemma smoothWithinAt_flat (hw : SmoothWithin n w s x)
    (he : ∀ᶠ y in 𝓝[insert x s] x, (d y).mer = 2 * π * radius (w y) ∧ (d y).vol = 1)
    (hf : SmoothWithin n (fun y => (d y).frame) s x) :
    SmoothWithin n (fun y => (d y).coframeMap (w y)) s x := by
  refine smoothWithin_clm_iff.mpr fun v => ?_
  have h : SmoothWithin n (fun y =>
      std (v.1 + π * Complex.I * (w y).1 * v.2.1, (d y).frame (v.2.1 / 2, v.2.2))) s x :=
    ((smoothWithin_const.add ((smoothWithin_const.mul hw.fst).mul smoothWithin_const)).prodMk
      (hf.clm_apply smoothWithin_const)).clm std.toContinuousLinearMap
  exact h.congr_of_eventuallyEq_insert (he.mono fun _ hy => coordinate_identities.solder_flat _ _ hy.1 hy.2 _)

private lemma sm_cigarShear (p) : Smooth n (cigarShear p) := by
  cases p
  · exact smooth_const
  · intro w
    refine smoothWithin_clm_iff.mpr fun v => ?_
    exact smoothWithin_const.add (smoothWithin_const.smul (((smoothWithin_const.mul smoothWithin_fst).mul smoothWithin_const).prodMk smoothWithin_const))

private lemma smooth_ambient (p) : Smooth n (ambient p) := by
  intro w
  refine SmoothWithin.clm_comp (f := fun y => (cigar p (radius y)).coframeMap (id y))
    ?_ (sm_cigarShear p).smoothWithin
  by_cases hw : 0 < radius w
  · have hs : Smooth ⊤ (profile p) := smooth_iff.mpr (coordinate_identities.profile_spec p).smooth
    have ht : Smooth ⊤ (cigarSpeed p) := smooth_iff.mpr (coordinate_identities.speed_smooth p)
    exact smoothWithinAt_coframeMap smoothWithin_id hw
      ((hs.of_le le_top).comp_smoothAt (tube_identities.sa_rd hw)).smoothWithin
      ((ht.of_le le_top).comp_smoothAt (tube_identities.sa_rd hw)).smoothWithin smoothWithin_const
  · refine smoothWithinAt_flat smoothWithin_id ?_ smoothWithin_const
    have hr : radius w < 1 / 100 := (not_lt.mp hw).trans_lt (by norm_num)
    rw [insert_eq_of_mem (mem_univ _), nhdsWithin_univ]
    filter_upwards [tube_identities.continuous_rd.continuousAt.eventually (gt_mem_nhds hr)] with y hy
    exact ⟨(coordinate_identities.profile_spec p).small hy.le, coordinate_identities.speed_small p hy.le⟩

-- Orientation specified via reference coframe, so positivity measured by det.
private lemma std_pos : orientation.Pos (LinearOrientation.coordinateOrientation 4) std :=
  LinearOrientation.pos_cmap_symm _ std.bijective

private lemma pos (d : Radial) (w) (h : 0 < d.det (radius w)) :
    orientation.Pos (LinearOrientation.coordinateOrientation 4) (d.coframeMap w) := by
  refine LinearOrientation.Pos.of_comp_right ?_ std_pos.symm
  rw [LinearOrientation.pos_iff_det_pos, coordinate_identities.det_coframeMap]
  exact h

private lemma ambient_pos (p w) : (orientAmbient w).Pos
    (LinearOrientation.coordinateOrientation 4) (ambient p w) := by
  refine (pos _ _ (coordinate_identities.det_cigar p (norm_nonneg _))).comp ?_
  change orientation.Pos orientation (cigarShear p w)
  rw [LinearOrientation.pos_iff_det_pos, coordinate_identities.det_shear]
  exact one_pos

-- Constant orientation is good in translation charts.
private lemma good_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Model X E] [RegularModel X 1] [FlatChart X] (o : LinearOrientation E) :
    Orientation.Regular (fun _ : X => o) := by
  intro x _
  unfold Orientation.RegularWithin
  rw [nhdsWithin_univ]
  filter_upwards [chartSource_mem x] with y hy
  rw [← coe_tangentBundle_frame_symm hy, tangentBundle_flat, Bundle.frame_one]
  exact (LinearOrientation.pos_id o).2

public theorem _root_.OAI.Yamabe.TorusCap.radial_identities : RadialIdentities where
  sm_rotCos := smooth_rotCos
  sm_rotSin := smooth_rotSin
  sm_rot01 := smooth_rot01
  sw hw hx hm hv hf := smoothWithinAt_coframeMap hw hx hm hv hf
  sw_flat hw he hf := smoothWithinAt_flat hw he hf
  std_pos := std_pos
  pos := pos
  sm_ambient := smooth_ambient
  sm_coframe p := (smooth_ambient p).comp smooth_val
  ambient_pos := ambient_pos
  coframe_pos p w := ambient_pos p (val w)
  regular_orientation := good_const _
  regular_ambientOrientation := good_const _

end Yamabe.TorusCap.DiskBundleGeometry

end

end OAI
