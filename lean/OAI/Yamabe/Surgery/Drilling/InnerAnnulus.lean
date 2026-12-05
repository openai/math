module

public import OAI.Yamabe.Surgery.Drilling.OuterAnnulus
public import OAI.Yamabe.Localization.TorusAnnulus
public import OAI.Yamabe.Localization.CoreGeometry

namespace OAI

/-! # TorusAnnulus estimates and validity -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section
namespace Yamabe.Surgery.Drilling.HolonomyTransfer

open Filter Topology
open Manifolds Monopole _root_.OAI.Yamabe.Localization
open scoped Yamabe.NormedInstances

open Set Real

venue X E4

namespace TaperedCorner

def annulus (s : TaperedCorner X) (r : ℝ) : Holonomy.TorusAnnulus X where
  innerRadius := r
  outerRadius := reach s.R
  parametrization := s.ann
  coframe := s.tau

variable {s : TaperedCorner X} {z : Cyl}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma Fits.jac_eq (h : s.Fits z) (hb : 0 < s.b.σ (s.ann z)) :
    jac (s.tau z) = π * k s.R^2 * z.1 := by
  obtain ⟨_, hw, _, ha⟩ := h.far hb
  exact ha.jac_eq h.pos.le hw

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma Fits.thin (h : s.Fits z) (hz : z.1 ≤ reach s.R) (hb : 0 < s.b.σ (s.ann z)) :
    z.1 * jac (s.tau z) ≤ exp (-0.86 * s.R) := by
  rw [h.jac_eq hb]
  exact s.large.thin_of_jac h.pos.le hz

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma Fits.distortion (h : s.Fits z) : Distortion s.R z.1 (s.tau z) := by
  by_cases hz : z.1 < 10
  · exact (s.taper_block h.pos hz).distortion s.large h.pos.le
      (le_trans zero_le_one (Taper.le_volume ..))
      (Taper.mer_pos _ _ h.pos).le (Taper.det_pos ..).le (Taper.volume_le ..)
      (s.mer _ ⟨h.pos.le, hz.le⟩) (s.frame _)
  obtain ⟨_, hw, _, ha⟩ := h.far (by rw [h.full (by linarith)]; exact zero_lt_one)
  exact ha.distortion (by linarith) hw s.large s.profile

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
lemma Fits.tiny (h : s.Fits z) (hp : 8 < z.1) (hz : z.1 ≤ reach s.R)
    (i : Fin 3) (hi : i ≠ 0) :
    Holonomy.SmallSpinRateAt (TwistedAlmostKahler.mpull s.ann s.b.kahlerData) s.tau z (ang i) (exp (-0.01 * s.R)) := by
  obtain ⟨v, hv⟩ := exists_lift (cyl_inv h.pos).localDiffeomorphismAt
  refine ⟨_, _, outerMat v, (h.presents hp hv).congr
    (h.eventually.mono fun _ hy => hy.frame.orient.symm)
    (h.eventually.mono fun _ hy => hy.frame.metric.symm) .rfl,
    h.tau_outer hp hv, hv.diff_outerMat i hi, ?_⟩
  rw [hv.alpha_pull _ i hi]
  exact s.large.potential_le h.pos.le hz (norm_wave _) (ang_axis hi)

variable (s)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma fits_of_reach (hp : 0 < z.1) (hz : z.1 ≤ reach s.R) : s.Fits z :=
  ⟨hp, hz.trans_lt s.reach_fits⟩

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
theorem valid {r : ℝ} (hr : exp (-2 * s.R) ≤ r) (hr1 : r ≤ 1) :
    (s.annulus r).Valid s.o s.b s.R := by
  have hrp := (exp_pos _).trans_le hr
  have hl := s.large.reaches
  have hu : UniqueDiffOnLeaves (s.annulus r).domain :=
    (uniqueDiffOnLeaves_selfModel.mpr (uniqueDiffOn_Icc (by linarith : r < reach s.R))).prod uniqueDiffOnLeaves_univ

  have fit {z} (hz : z ∈ (s.annulus r).domain) : s.Fits z :=
    s.fits_of_reach (hrp.trans_le hz.1.1) hz.1.2
  have d {z} (hz : z ∈ (s.annulus r).domain) :
      diffWithin (s.annulus r).parametrization (s.annulus r).domain z = diff s.ann z :=
    diffWithin_eq_diff hz hu ((fit hz).localDiffeomorphismAt.smoothAt.of_le le_top)

  have outside {z} (hz : z ∈ (s.annulus r).outerBand) : 8 < z.1 :=
    (by norm_num : (8 : ℝ) < 10).trans (hl.trans hz.1.1)
  have fit' {z} (hz : z ∈ (s.annulus r).outerBand) : s.Fits z :=
    s.fits_of_reach (by linarith [outside hz]) hz.1.2.le
  have calibrated {z} (hz : z ∈ (s.annulus r).outerBand) : s.b.σ (s.ann z) = 1 :=
    (fit' hz).full (outside hz)
  have hb {z} (hz : z ∈ (s.annulus r).outerBand) : 0 < s.b.σ (s.ann z) := by
    rw [calibrated hz]; exact zero_lt_one

  refine {
    innerRadius_pos := hrp
    innerRadius_le := (by linarith : r ≤ reach s.R / 2)
    log_le := s.large.logbound hr
    so := fun _ hz => (fit hz).localDiffeomorphismAt.smoothAt.smoothWithin
    inj := fun _ hz _ hw => (fit hz).injective (fit hw)
    solder := fun _ hz => (fit hz).frame.good.regularWithin
    metric := ?_
    pos := ?_
    distortion := fun _ hz => (fit hz).distortion
    thin := fun _ hz => (fit hz).thin hz.1.2
    calibratedBand := fun _ hz => calibrated hz
    thick := ?_
    speed := ?_
    tiny := fun _ hz => (fit' hz).tiny (outside hz) hz.1.2.le
  }
  · intro z hz
    rw [Riemannian.pullWithin, d hz]
    exact (fit hz).frame.metric
  · intro z hz
    rw [d hz]
    change Fredholm.LinearOrientation.Pos (s.tau.orient z) (s.o (s.ann z)) _
    rw [← (fit hz).frame.orient]
    exact ⟨(inv_diff (fit hz).localDiffeomorphismAt).bijective, Fredholm.SignEquiv.apply_symm_apply _ _⟩
  · intro z hz
    change _ ≤ z.1 * jac (s.tau z)
    rw [(fit' hz).jac_eq (hb hz)]
    exact s.large.thick_of_jac hz.1.1.le
  · intro z hz
    obtain ⟨_, hw, _, ha⟩ := (fit' hz).far (hb hz)
    exact ha.speed (by linarith [outside hz]) hz.1.2.le hw s.large s.profile

end TaperedCorner
end Yamabe.Surgery.Drilling.HolonomyTransfer

end
end OAI

namespace OAI

/-! # The terminal torus -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section
namespace Yamabe.Surgery.Drilling.HolonomyTransfer

open Filter Topology
open Manifolds Monopole _root_.OAI.Yamabe.Localization
open scoped Yamabe.NormedInstances

open TorusCap Set Real

venue X E4

namespace TaperedCorner

variable (s : TaperedCorner X)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
theorem seam (tube : Tube X Tor3)
    (he : tube.embedding = fun v => s.ann (1 - v.1, v.2))
    (ht : 1 ≤ s.cornerChart) :
    Holonomy.ExteriorHolonomy s.o s.b s.R tube := by
  have hr : exp (-2 * s.R) ≤ 1 :=
    exp_le_one_iff.mpr (by linarith [s.large.one])
  refine ⟨s.annulus 1, s.valid hr le_rfl, ?_, ?_⟩
  · intro y
    rw [Tube.centralSlice, he]
    change s.ann (1,y) = s.ann (1-0,y)
    rw [sub_zero]
  · intro y v
    let z : Cyl := (1,y)
    change s.tau z (0,v) = _
    have hz : z.1 = 1 := rfl
    have hcap : ‖(cyl z).1‖ ≤ 5/4 := by rw [norm_cyl (by linarith)]; linarith
    rw [s.tau_near_apply (by linarith), taper, Taper.solder_end s.large.one ht hcap]
    unfold cyl
    rw [tube_identities.diff_cyl, coordinate_identities.shift_cyl _ _ (by linarith), DiskBundle.shift, coordinate_identities.rot_old,
      mul_one, coordinate_identities.val_rot01SO, rot01_cancel]
    simp

private lemma capture {z : Cyl} (hp : 0 < z.1) (hz : z.1 < 1) :
    DiskBundle.val ∘ DiskBundle.ann .old =ᶠ[𝓝 z] cyl :=
  (continuous_fst.continuousAt.eventually (Icc_mem_nhds hp hz)).mono
    (fun _ hw => DiskBundle.val_ann _ _ hw)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
private lemma capture_coframe {z : Cyl} (hp : 0 < z.1) (hz : z.1 < 1) :
    (s.taper.pull DiskBundle.val).pull (DiskBundle.ann .old) z = rot01 (z.2 1) ∘L s.tau z := by
  have he := capture hp hz
  have hv : DiskBundle.val (DiskBundle.ann .old z) = cyl z := he.eq_of_nhds
  apply ContinuousLinearMap.ext
  intro u
  change s.taper (DiskBundle.val _) (diff DiskBundle.val _ (diff _ _ u)) = rot01 _ (s.tau z u)
  rw [DiskBundle.diff_val, hv, ← DiskBundle.diff_val_comp, diff_congr he, s.tau_near_apply (by linarith)]
  simpa using (rot01_cancel (-z.2 1) (s.taper (cyl z) (diff cyl z u))).symm

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma connects {r : ℝ} (hp : 0 < r) (hr : r < 1) :
    (s.annulus r).Connects (s.cap ∘ DiskBundle.val) (s.taper.pull DiskBundle.val) := by
  intro y
  exact ⟨((capture (z := (r,y)) hp hr).symm.fun_comp s.cap).filter_mono nhdsWithin_le_nhds,
    s.capture_coframe (z := (r,y)) hp hr⟩

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
theorem physical_core (inc : DiskBundle → X) (he : inc = s.cap ∘ DiskBundle.val)
    (toy : Holonomy.CoreModel) (ht : toy.Regular) (hot : Prop) (h : ℝ)
    (hp : Holonomy.RescaledCore toy s.R hot s.o s.b inc h)
    (hr : exp (-2 * s.R) ≤ toy.radiusFactor * h / 2) :
    Holonomy.CoreHolonomy toy s.R hot s.o s.b inc (s.taper.pull DiskBundle.val) := by
  subst inc
  have hr1 : toy.radiusFactor * h / 2 < 1 := by
    have hc : toy.radiusFactor * h ≤ toy.radiusFactor := mul_le_of_le_one_right ht.radius.1.le hp.1.2
    linarith [ht.radius.2]
  exact ⟨h, hp, _, rfl, s.valid hr hr1.le, s.connects ((exp_pos _).trans_le hr) hr1⟩

end TaperedCorner
end Yamabe.Surgery.Drilling.HolonomyTransfer

end

end OAI
