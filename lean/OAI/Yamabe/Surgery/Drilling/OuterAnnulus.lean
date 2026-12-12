module

public import OAI.Yamabe.Surgery.Drilling.TaperedCorner
public import OAI.Yamabe.TorusCap.DiskBundleGeometry.TubeIdentities
public import OAI.Yamabe.TorusCap.DiskBundleGeometry.CoframeIdentities
public import OAI.Yamabe.Manifolds.TorusBasic
public import OAI.Yamabe.Manifolds.TorusDifferential

/-! # Annulus chart and inner coframe -/

namespace OAI

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section
namespace Yamabe.Surgery.Drilling.HolonomyTransfer

open Filter Topology
open Manifolds Monopole _root_.OAI.Yamabe.Localization
open scoped Yamabe.NormedInstances

open TorusCap Set

variable {z : Cyl}

lemma cyl_inv (hz : 0 < z.1) : LocalInverseAt ⊤ cyl (DiskBundle.uncyl .old) z :=
  tube_identities.invLA_cyl _ hz

lemma smoothAt_coord (i : Fin 3) (z : Cyl) : SmoothAt ⊤ (fun w : Cyl => w.2 i) z :=
  smoothAt_snd.apply i

lemma smoothAt_near_rot (z : Cyl) : SmoothAt ⊤ (fun w : Cyl => rot01SO (-w.2 1)) z :=
  (coframe_identities.sm_rot01SO _).comp (smoothAt_coord 1 z).neg_circle

lemma rot01_cancel (a : UnitAddCircle) (u : E4) : rot01 (-a) (rot01 a u) = u := by
  rw [← mul_apply_eq_comp, ← coordinate_identities.rot01_add, neg_add_cancel, ← coordinate_identities.mat_rot01SO,
    coordinate_identities.rot01SO_zero, map_one]
  rfl

venue X E4

namespace TaperedCorner

variable {s : TaperedCorner X}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma Fits.localDiffeomorphismAt (h : s.Fits z) : LocalDiffeomorphismAt ⊤ s.ann z :=
  h.cap_localDiffeomorphismAt.comp (cyl_inv h.pos).localDiffeomorphismAt

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma Fits.injective {w : Cyl} (h : s.Fits z) (hw : s.Fits w)
    (he : s.ann z = s.ann w) : z = w := by
  have eq := s.cap_cornerChart.inj h.cyl_in hw.cyl_in he
  calc
    _ = _ := (cyl_inv h.pos).eq.symm
    _ = DiskBundle.uncyl .old (cyl w) := by rw [eq]
    _ = w := (cyl_inv hw.pos).eq

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
lemma Fits.frame_near (h : s.Fits z) (hz : z.1 < 10) : s.Frame z := by
  have hc := (cyl_inv h.pos).localDiffeomorphismAt
  have hi := inv_diff hc
  have eq := s.tau_near hz
  have h10 : ‖(cyl z).1‖ < 10 := by rw [norm_cyl h.pos]; exact hz
  have gt := s.taper_good (cyl z)
  constructor
  · have gp : (s.taper.pull cyl).RegularAt 1 ⊤ z :=
      gt.pull (hc.smoothAt.of_le le_top) hi
    have gn : s.near.RegularAt 1 ⊤ z := gp.rotate_one (smoothAt_near_rot z)
    exact gn.congr_of_eventuallyEq <|
      (continuous_fst.continuousAt.eventually (gt_mem_nhds hz)).mono (fun _ => s.tau_near)
  · rw [metric_eq eq, near, Solder.metric_rotate, Solder.pull, Solder.metric_pullWithin]
    refine (metric_comp _ h.cap_localDiffeomorphismAt hc (by rfl)).trans ?_
    exact congrArg (fun a : Gram DiskBundle.Vec => a.pull (diff cyl z)) (s.taper_metric h10)
  · rw [orient_eq eq, near, Solder.orient_rotate, Solder.pull,
      Solder.orient_pullWithin _ _ _ hi gt.isInvertible]
    refine (orien_comp _ h.cap_localDiffeomorphismAt hc (by rfl)).trans ?_
    exact congrArg (fun o => (Fredholm.LinearOrientation.cmap (diff cyl z)).symm o) (s.taper_orient h10)

variable (s)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma tau_near_apply (hz : z.1 < 10) (v : Vec) :
    s.tau z v = rot01 (-z.2 1) (s.taper (cyl z) (diff cyl z v)) := by
  rw [s.tau_near hz, near, rotate_on, coordinate_identities.mat_rot01SO]
  rfl

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma taper_block (hp : 0 < z.1) (hz : z.1 < 10) :
    CornerChartBlock (Taper.profile s.R s.cornerChart z.1).vol
      (Taper.profile s.R s.cornerChart z.1).mer
      (Taper.profile s.R s.cornerChart z.1).frame (s.tau z) := by
  intro v
  rw [s.tau_near_apply hz, taper, Taper.solder, norm_cyl hp]
  unfold cyl
  rw [tube_identities.diff_cyl, coordinate_identities.solder_cyl _ _ _ hp, rot01_cancel]
  have eq : (v.2 0 + Slope.old.multiplicity * v.2 1) / 2 = v.2 0 / 2 + v.2 1 := by
    unfold Slope.multiplicity
    push_cast
    ring
  simp only [DiskBundle.Radial.inPolar, eq, concat, neg_mul, Slope.index, Nat.cast_zero, zero_mul, add_zero,
    show -v.2 1 + (v.2 0 / 2 + v.2 1) = v.2 0 / 2 by ring]

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
/-- Gluing formula: the inner coframe has the same blocks as the
rotated raw one wherever flat. -/
lemma overlap (hp : 0 < z.1) (hz : z.1 < 10) (hb : 0 < s.b.σ (s.ann z))
    {w : ℂ} (hw : ‖w‖ = 1) : AlmostKahlerBlock s.P s.R z.1 w (s.tau z) := by
  have h := s.taper_block hp hz
  rw [s.taper_flat hp hb] at h
  exact CornerChartBlock.ak h (flat_frame _ _) hp.le hz.le hw

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma tau_of_far (hp : 0 < z.1) (hb : 0 < s.b.σ (s.ann z))
    {S : Response} (h : s.Far z S) : s.tau z = S := by
  by_cases hz : z.1 < 10
  · obtain ⟨w, hw, _, hw'⟩ := h
    exact (s.overlap hp hz hb hw).unique hw'
  apply Far.unique (h' := h)
  rw [tau, ite_eq_right hz]
  exact Classical.epsilon_spec ⟨_, h⟩

end TaperedCorner
end Yamabe.Surgery.Drilling.HolonomyTransfer

end
end OAI

namespace OAI

/-! # Coefficient computation for cylindrical lift -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section
namespace Yamabe.Surgery.Drilling.HolonomyTransfer

open Filter Topology
open Manifolds Monopole _root_.OAI.Yamabe.Localization
open scoped Yamabe.NormedInstances

open TorusCap Set
open scoped Real

/-- A local half of the winding angle. -/
def half (v : Cyl → AmbientCapPoint) (z : Cyl) : UnitAddCircle :=
  (v z).2.1 - z.2 1

def outerRot (v : Cyl → AmbientCapPoint) : Cyl → SO4 :=
  swivel ∘ half v

def outerMat (v : Cyl → AmbientCapPoint) : Cyl → E4 →L[ℝ] E4 :=
  SO4.mat ∘ outerRot v

lemma wave_add (a b : UnitAddCircle) :
    wave (a+b) = wave a * wave b := by
  rw [wave, AddCircle.toCircle_add, Circle.coe_mul]
  rfl

lemma smoothAt_swivel (a : UnitAddCircle) : SmoothAt ⊤ swivel a :=
  (coframe_identities.sm_rot01SO a).gmul smoothAt_const

variable {v : Cyl → AmbientCapPoint} {z : Cyl}

lemma Lift.wave_sq (hv : Lift cyl v z) : wave (half v z)^2 = wave (z.2 0) := by
  have hp : (2:ℕ) • (v z).2.1 = z.2 0 + (2:ℕ) • z.2 1 :=
    (congrArg (fun w : AmbientCapPoint => w.2.1) hv.eq :)
  rw [sq, ← wave_add, ← two_nsmul, half, smul_sub, hp, add_sub_cancel_right]

lemma Lift.smoothAt_half (hv : Lift cyl v z) : SmoothAt ⊤ (half v) z :=
  hv.la.smoothAt.snd.fst.sub_circle (smoothAt_coord 1 z)

lemma Lift.smoothAt_outerRot (hv : Lift cyl v z) : SmoothAt ⊤ (outerRot v) z :=
  (smoothAt_swivel _).comp hv.smoothAt_half

lemma Lift.diff_v (hv : Lift cyl v z) (u : Vec) :
    diff v z u =
      (wave (-z.2 1) * Complex.mk u.1 (2*π*z.1*(-u.2 1)),
       u.2 0 / 2 + u.2 1, u.2 2) := by
  rw [hv.diff_lift]
  unfold cyl
  rw [tube_identities.diff_cyl]
  simp only [DiskBundle.markedPolarTan, DiskBundle.polarTan, Slope.multiplicity, wave, Slope.index, Nat.cast_zero, zero_mul, add_zero]
  have e : ∀ a b : ℝ, (a:ℂ) + Complex.I * (b:ℂ) = Complex.mk a b := by
    intro a b; apply Complex.ext <;> simp
  rw [e, show (u.2 0 + ↑(2:ℕ) * u.2 1) / 2 = u.2 0 / 2 + u.2 1 by push_cast; ring]

lemma Lift.diff_half (hv : Lift cyl v z) (u : Vec) :
    diff (half v) z u = u.2 0 / 2 := by
  have h1 : SmoothAt 1 v z := hv.la.smoothAt.of_le le_top
  refine (diffWithin_sub_circle_apply (mem_univ _) uniqueDiffOnLeaves_univ h1.snd.fst
    ((smoothAt_coord 1 z).of_le le_top) u).trans ?_
  rw [← diff, ← diff]
  rw [diff_fst h1.snd, diff_snd h1, diff_pi_apply (g := Prod.snd) (x := z) smoothAt_snd 1, diff_prod2]
  change (diff v z u).2.1 - u.2 1 = _
  rw [hv.diff_v]
  exact add_sub_cancel_right _ _

lemma Lift.diff_outerMat (hv : Lift cyl v z) (i : Fin 3) (hi : i ≠ 0) :
    diff (outerMat v) z (ang i) = 0 := by
  let h := SO4.mat ∘ swivel
  have hh : SmoothAt 1 h (half v z) :=
    ((SO4.smooth_mat _).comp (smoothAt_swivel _)).of_le le_top
  change diff (h ∘ half v) z (ang i) = 0
  rw [diff_comp hh (hv.smoothAt_half.of_le le_top), ContinuousLinearMap.comp_apply,
    hv.diff_half, ang_0 hi, zero_div, map_zero]

lemma Lift.point (hv : Lift cyl v z) (R : ℝ) :
    (back R v z).1 = k R • (z.1 • wave (half v z)) := by
  change (k R : ℂ) * wave (v z).2.1 * (v z).1 = _
  rw [hv.zeta, half, sub_eq_add_neg, wave_add]
  change (k R : ℂ) * _ * ((z.1 : ℂ) * wave (-z.2 1)) = _
  rw [Complex.real_smul, Complex.real_smul]
  ring

lemma Lift.velocity (hv : Lift cyl v z) (R : ℝ) (u : Vec) :
    diff (back R v) z u =
      (k R • (wave (half v z) * Complex.mk u.1 (π*z.1*u.2 0)),
       mixC (u.2 0 / 2 + u.2 1) (u.2 2),
       mixF (u.2 0 / 2 + u.2 1) (u.2 2)) := by
  rw [hv.diff_back, hv.diff_v, half, sub_eq_add_neg, wave_add]
  exact Prod.ext (lifted_dp R z.1 u.1 (u.2 0) (u.2 1) (wave (v z).2.1) (wave (-z.2 1))) rfl

lemma Lift.outer_block (hv : Lift cyl v z) (P : CornerProfile) (R : ℝ) :
    AlmostKahlerBlock P R z.1 (wave (half v z))
      (((P.wedge R).pull (back R v)).rotate (outerRot v) z) := by
  intro u
  rw [rotate_on]
  change SO4.mat (swivel _) (P.wedge R _ (diff _ _ u)) = _
  rw [P.wedge_apply, swivel_apply, hv.velocity]
  exact normalize P R z.1 _ _ _ _ _ _ _ (hv.point R) rfl

lemma Lift.alpha_pull (hv : Lift cyl v z) (R : ℝ) (i : Fin 3) (hi : i ≠ 0) :
    pullForm (back R v) CornerProfile.alpha z (fun _ => ang i) =
      potential R z.1 (wave (half v z)) ((ang i).2 1) ((ang i).2 2) := by
  change CornerProfile.alpha _ (fun _ => diff _ _ (ang i)) = _
  rw [hv.velocity, ang_0 hi, zero_div, zero_add, CornerProfile.alpha_apply]
  exact alpha_lift _ _ _ _ _ _ (hv.point R)

venue X E4

namespace TaperedCorner

variable {s : TaperedCorner X}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma outer_far (s : TaperedCorner X) (hv : Lift cyl v z) :
    s.Far z (((s.P.wedge s.R).pull (back s.R v)).rotate (outerRot v) z) :=
  ⟨_, norm_wave _, hv.wave_sq, hv.outer_block _ _⟩

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma Fits.tau_outer (h : s.Fits z) (hz : 8 < z.1) (hv : Lift cyl v z) :
    s.tau =ᶠ[𝓝 z] ((s.P.wedge s.R).pull (back s.R v)).rotate (outerRot v) := by
  filter_upwards [h.eventually, continuous_fst.continuousAt.eventually (lt_mem_nhds hz),
    hv.eventually] with y hy hz' hv'
  exact s.tau_of_far hy.pos (by rw [hy.full hz']; exact zero_lt_one) (s.outer_far hv')

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma Fits.far (h : s.Fits z) (hb : 0 < s.b.σ (s.ann z)) : s.Far z (s.tau z) := by
  obtain ⟨_, hv⟩ := exists_lift (cyl_inv h.pos).localDiffeomorphismAt
  rw [s.tau_of_far h.pos hb (s.outer_far hv)]
  exact s.outer_far hv

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
lemma Fits.frame (h : s.Fits z) : s.Frame z := by
  by_cases hz : z.1 < 10
  · exact h.frame_near hz
  have hz' : 8 < z.1 := by linarith
  obtain ⟨v, hv⟩ := exists_lift (cyl_inv h.pos).localDiffeomorphismAt
  have hp := h.presents hz' hv
  have he := h.tau_outer hz' hv
  obtain ⟨hm, ho⟩ := rotate_match hp he.eq_of_nhds
  have good : ((s.P.wedge s.R).pull (back s.R v)).RegularAt 1 ⊤ z :=
    Solder.regularWithin_of_invertible hp.theta hp.inv
  exact ⟨(good.rotate_one hv.smoothAt_outerRot).congr_of_eventuallyEq he, hm, ho⟩

end TaperedCorner
end Yamabe.Surgery.Drilling.HolonomyTransfer

end

end OAI
