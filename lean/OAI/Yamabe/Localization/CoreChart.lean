module

public import OAI.Yamabe.Localization.CoreChartBasic
public import OAI.Yamabe.Localization.CoreFlipDef
public import OAI.Yamabe.TorusCap.DiskBundle.Coframe
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import OAI.Yamabe.TorusCap.DiskBundle.Space
public import OAI.Yamabe.TorusCap.DiskBundle.Orientation
public import OAI.Yamabe.Manifolds.Orientation.Standard
public import OAI.Yamabe.Manifolds.Riemannian.Metric
import OAI.Yamabe.TorusCap.DiskBundleGeometry.Algebra
import OAI.Yamabe.Manifolds.TorusBasic
import OAI.Yamabe.Fredholm.LinearSign

namespace OAI

/-! Lift of the physical chart to local cap coordinates. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section

namespace Yamabe.Localization.Holonomy.CoreEstimates

open Filter Set Topology
open Manifolds TorusCap
open scoped Yamabe.NormedInstances
open scoped Real ContDiff

def wrap (v : DiskBundle.Vec) : ℂ × CoreTorus := (v.1, v.2.1, v.2.2)

def normal : E4 →L[ℝ] ℂ := ContinuousLinearMap.fst .. ∘L channels.toContinuousLinearMap

def turns (M : TangentialFrame) : E4 →L[ℝ] (ℝ × ℝ) :=
  M.symm.toContinuousLinearMap ∘L ContinuousLinearMap.snd .. ∘L channels.toContinuousLinearMap

def negativePhase (t : ℝ) : ℂ := AddCircle.toCircle (-(t : UnitAddCircle))

def raise (M : TangentialFrame) (w : E4) : DiskBundle.Vec :=
  (negativePhase (turns M w).1 * normal w, 2 * (turns M w).1, (turns M w).2)

theorem coreMap_raise (M : TangentialFrame) {w : E4} (hw : w ∈ tube 1) :
    (coreMap M w).val = wrap (raise M w) :=
  coreMap_val M hw

private lemma negativePhase_eq_exp (t : ℝ) :
    negativePhase t = Complex.exp (-2 * (π : ℂ) * Complex.I * t) := by
  rw [negativePhase, ← AddCircle.coe_neg, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1
  push_cast
  ring

lemma raise_smooth (M : TangentialFrame) : ContDiff ℝ ∞ (raise M) := by
  unfold raise
  simp_rw [negativePhase_eq_exp]
  simp_rw [← Complex.ofRealCLM_apply]
  fun_prop

lemma raise_fd (M : TangentialFrame) (w u : E4) :
    fderiv ℝ (raise M) w u =
      (negativePhase (turns M w).1 * normal u -
        2 * (π : ℂ) * Complex.I * (raise M w).1 * ((turns M u).1 : ℂ),
       2 * (turns M u).1, (turns M u).2) := by
  have ht := (turns M).hasFDerivAt (x := w)
  have hfreq := (Complex.ofRealCLM.hasFDerivAt.comp w ht.fst).const_mul
    (-2 * (π : ℂ) * Complex.I)
  have h := (hfreq.cexp.mul normal.hasFDerivAt).prodMk
    ((ht.fst.const_mul 2).prodMk ht.snd)
  have hd : HasFDerivAt (𝕜 := ℝ) (raise M) _ w :=
    h.congr_of_eventuallyEq (Eventually.of_forall (by intro x; simp [raise, negativePhase_eq_exp]))
  rw [hd.fderiv]
  simp [raise, negativePhase_eq_exp]
  ring

/-- Applying the flat radial solder formula to a physical vector. -/
theorem flat_raise (M : TangentialFrame) (w u : E4) :
    let v := fderiv ℝ (raise M) w u
    DiskBundle.std (v.1 + (π : ℂ) * Complex.I * (raise M w).1 * v.2.1,
      M (v.2.1 / 2, v.2.2)) =
    rot01 (turns M w).1 (coreFlip u) := by
  intro v
  have h₁ : v.1 + (π : ℂ) * Complex.I * (raise M w).1 * v.2.1 =
      negativePhase (turns M w).1 * normal u := by
    unfold v
    rw [raise_fd]
    push_cast
    ring
  have h₂ : M (v.2.1 / 2, v.2.2) = (u 1, u 3) := by
    unfold v
    rw [raise_fd]
    simp [turns, channels_apply]
  rw [h₁, h₂, DiskBundle.std_apply, rot01_apply, coreFlip_apply, negativePhase, AddCircle.toCircle_neg]
  rw [Circle.coe_inv_eq_conj]
  ext i
  fin_cases i <;> simp [normal, channels_apply, rotSin, rotCos] <;> ring

end Yamabe.Localization.Holonomy.CoreEstimates

end
end OAI

namespace OAI

/-! The physical coordinate calculation. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section

namespace Yamabe.Localization.Holonomy.CoreEstimates

open Filter Set Topology
open Manifolds TorusCap
open scoped Yamabe.NormedInstances

private def tosnd (v : ℝ × ℝ) : CoreTorus :=
  (((fun x : ℝ => (x : UnitAddCircle)) ∘ Prod.fst) v,
   ((fun x : ℝ => (x : UnitAddCircle)) ∘ Prod.snd) v)

private lemma smooth_tor {n} : Smooth n tosnd :=
  (smooth_coe_circle.comp smooth_fst).prodMk (smooth_coe_circle.comp smooth_snd)

private lemma diff_tor (v : ℝ × ℝ) :
    diff tosnd v = .id ℝ _ := by
  unfold tosnd
  rw [diff_prodMk ((smooth_coe_circle.comp smooth_fst).smoothAt) ((smooth_coe_circle.comp smooth_snd).smoothAt),
    diff_comp smooth_coe_circle.smoothAt smoothAt_fst, diff_comp smooth_coe_circle.smoothAt smoothAt_snd,
    diff_coe_circle, diff_coe_circle, diff_prod1, diff_prod2]
  rfl

private lemma smooth_wrap {n} : Smooth n wrap :=
  smooth_fst.prodMk (smooth_tor.comp smooth_snd)

private lemma diff_wrap (v : DiskBundle.Vec) :
    diff wrap v = .id ℝ _ := by
  change diff (fun x => (x.1,(tosnd ∘ Prod.snd) x)) v = _
  rw [diff_prodMk smoothAt_fst (smooth_tor.comp smooth_snd).smoothAt, diff_prod1, diff_comp smooth_tor.smoothAt smoothAt_snd,
    diff_tor, diff_prod2]
  rfl

private lemma smooth_raise (M : TangentialFrame) {n} : Smooth n (raise M) :=
  (smooth_iff.mpr (raise_smooth M)).of_le le_top

private lemma core_loc (M : TangentialFrame) {w : E4} (hw : w ∈ tube 1) :
    DiskBundle.val ∘ coreMap M =ᶠ[𝓝 w] wrap ∘ raise M :=
  Eventually.mono ((tube_isOpen _).mem_nhds hw) fun _ hx => coreMap_raise M hx

public theorem coreMap_sa (M : TangentialFrame) {w : E4} (hw : w ∈ tube 1) :
    SmoothAt ⊤ (coreMap M) w :=
  DiskBundle.smoothAt_iff_val.mpr ((smooth_wrap.comp (smooth_raise M)).smoothAt.congr_of_eventuallyEq (core_loc M hw))

private lemma diff_coreMap (M : TangentialFrame) {w : E4} (hw : w ∈ tube 1) :
    diff (coreMap M) w = fderiv ℝ (raise M) w := by
  rw [← DiskBundle.diff_val_comp, diff_congr (core_loc M hw),
    diff_comp smooth_wrap.smoothAt (smooth_raise M).smoothAt, diff_wrap, diff_selfModel]
  rfl

public theorem coreMap_solder (M : TangentialFrame) {w : E4} (hw : w ∈ tube 1)
    (d : DiskBundle.Radial)
    (hv : d.vol = 1)
    (hm : d.mer = 2 * Real.pi * DiskBundle.radius (coreMap M w).val)
    (hf : d.frame = M.toContinuousLinearMap) :
    d.coframeMap (coreMap M w).val ∘L diff (coreMap M) w =
      rot01 (M.symm (channels w).2).1 ∘L coreFlip := by
  ext u : 1
  rw [ContinuousLinearMap.comp_apply, coordinate_identities.solder_flat d _ hm hv,
    hf, coreMap_raise M hw, diff_coreMap M hw]
  exact flat_raise M w u

open Fredholm

private lemma solder_pos_std (d : DiskBundle.Radial) (x : DiskBundle)
    (hd : 0 < d.det (DiskBundle.radius x.val)) :
    LinearOrientation.Pos DiskBundle.orientation (LinearOrientation.coordinateOrientation 4) (d.coframeMap x.val) := by
  have hs : LinearOrientation.Pos DiskBundle.orientation (LinearOrientation.coordinateOrientation 4) DiskBundle.std :=
    LinearOrientation.pos_cmap_symm _ DiskBundle.std.bijective
  refine LinearOrientation.Pos.of_comp_right ?_ hs.symm
  rw [LinearOrientation.pos_iff_det_pos, coordinate_identities.det_coframeMap]
  exact hd

public theorem coreMap_pos {M : TangentialFrame} (hM : 0 < M.toContinuousLinearMap.det)
    {w : E4} (hw : w ∈ tube 1) :
    (LinearOrientation.coordinateOrientation 4).Pos DiskBundle.orientation (diff (coreMap M) w) := by
  let d : DiskBundle.Radial := {
    vol := 1
    mer := 2 * Real.pi * DiskBundle.radius (coreMap M w).val
    frame := M
  }
  have hd : 0 < d.det (DiskBundle.radius (coreMap M w).val) :=
    coordinate_identities.det_pos d (norm_nonneg _)
      (fun hr => mul_pos (by positivity) hr) one_pos hM
  refine LinearOrientation.Pos.of_comp_left ?_ (solder_pos_std d _ hd)
  rw [coreMap_solder M hw d rfl rfl rfl]
  refine LinearOrientation.Pos.comp (p := LinearOrientation.coordinateOrientation 4) ?_ ?_
  · rw [LinearOrientation.pos_iff_det_pos, coordinate_identities.det_rot01]
    exact one_pos
  · rw [LinearOrientation.pos_iff_det_pos]
    exact one_pos.trans_eq coreFlip_det.symm

open Monopole

public theorem coreMap_metric (M : TangentialFrame) {w : E4} (hw : w ∈ tube 1)
    (d : DiskBundle.Radial)
    (hv : d.vol = 1)
    (hm : d.mer = 2 * Real.pi * DiskBundle.radius (coreMap M w).val)
    (hf : d.frame = M.toContinuousLinearMap) :
    (Gram.std E4).pull (d.coframeMap (coreMap M w).val ∘L diff (coreMap M) w) =
      Gram.std E4 := by
  rw [coreMap_solder M hw d hv hm hf, ← coordinate_identities.mat_rot01SO]
  let turn := rot01SO (M.symm (channels w).2).1
  ext u v
  exact (coreFlipIsom.trans (SO4.val turn)).inner_map_map u v

end Yamabe.Localization.Holonomy.CoreEstimates

end
end OAI

namespace OAI

/-! Physical core coordinates and solder-frame calculation. -/

set_option autoImplicit false

public noncomputable section

namespace Yamabe.Localization.Holonomy

open Filter Set Topology
open Manifolds TorusCap
open scoped Yamabe.NormedInstances

theorem coreMap_sa (M : TangentialFrame) {w : E4} (hw : w ∈ tube 1) :
    SmoothAt ⊤ (coreMap M) w :=
  CoreEstimates.coreMap_sa M hw

theorem coreMap_solder (M : TangentialFrame) {w : E4} (hw : w ∈ tube 1)
    (d : DiskBundle.Radial)
    (hv : d.vol = 1)
    (hm : d.mer = 2 * Real.pi * DiskBundle.radius (coreMap M w).val)
    (hf : d.frame = M.toContinuousLinearMap) :
    d.coframeMap (coreMap M w).val ∘L diff (coreMap M) w =
      rot01 (M.symm (channels w).2).1 ∘L coreFlip :=
  CoreEstimates.coreMap_solder M hw d hv hm hf

theorem coreMap_pos {M : TangentialFrame} (hM : 0 < M.toContinuousLinearMap.det)
    {w : E4} (hw : w ∈ tube 1) :
    (Fredholm.LinearOrientation.coordinateOrientation 4).Pos DiskBundle.orientation (diff (coreMap M) w) :=
  CoreEstimates.coreMap_pos hM hw

theorem coreMap_metric (M : TangentialFrame) {w : E4} (hw : w ∈ tube 1)
    (d : DiskBundle.Radial)
    (hv : d.vol = 1)
    (hm : d.mer = 2 * Real.pi * DiskBundle.radius (coreMap M w).val)
    (hf : d.frame = M.toContinuousLinearMap) :
    (Gram.std E4).pull (d.coframeMap (coreMap M w).val ∘L diff (coreMap M) w) =
      Gram.std E4 :=
  CoreEstimates.coreMap_metric M hw d hv hm hf

end Yamabe.Localization.Holonomy

end

end OAI
