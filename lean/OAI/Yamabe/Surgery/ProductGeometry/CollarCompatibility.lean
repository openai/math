module

public import OAI.Yamabe.Surgery.ProductGeometry.CollarsProperties
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import OAI.Yamabe.Surgery.BlockPoint.SeamStep
import OAI.Yamabe.Surgery.CoframeBounds
import OAI.Yamabe.Surgery.CoframeRegularity
import OAI.Yamabe.Surgery.ProductGeometry.ShearSource
import OAI.Yamabe.Surgery.ProductGeometry.SurfacePants
import OAI.Yamabe.Surgery.ProductGeometry.SurfaceCalibration
import OAI.Yamabe.Surgery.ProductGeometry.TwistCutoff
import OAI.Yamabe.Surgery.ProductGeometry.DehnTwistSpin
import OAI.Yamabe.Surgery.Pants.Collar
import OAI.Yamabe.Surgery.Seam.Rotation
import OAI.Yamabe.Surgery.ToricCorner.FormsCalibrationRegularity
import OAI.Yamabe.Manifolds.ProductDifferential
import OAI.Yamabe.Manifolds.TorusBasic

namespace OAI

set_option autoImplicit false

noncomputable section

/-!
## Toric bridge: source side

On a transverse cusp annulus the shear function is affine in the
angle. Thus even the *cutoff* metrics agree, not just their deep-seam
specializations. We check this via the lower-triangular frame of the
toric model in normal-first coordinates.
-/

namespace Yamabe.Surgery.ProductGeometry.CollarSystem.Estimates

open Manifolds Filter Topology
open ToricCorner (Vec MetricCoefficients momentum)
open scoped Matrix ContDiff

variable {a : ToricCorner.Seam} {s : ℝ} {p : Vec}

/-- Shifted transverse momentum. -/
def shift (a : ToricCorner.Seam) (s : ℝ) (p : Vec) : ℝ :=
  p 1 + a.amt * ToricCorner.shearShift s (p 0)

theorem shift_contDiff (a : ToricCorner.Seam) (s : ℝ) :
    ContDiff ℝ ∞ (shift a s) := by
  have hw := ToricCorner.wave_contDiff
  unfold shift ToricCorner.shearShift
  fun_prop

/-- The shear-cutoff model `a.plain` remains positive definite,
with these Cholesky frame coefficients, when width and shifted momentum
are positive. -/
structure PlainFrame (a : ToricCorner.Seam) (s : ℝ) (p : Vec) : Prop where
  good : (a.plain s p).IsPositive
  l : (a.plain s p).firstScale = Real.sqrt (ToricCorner.ExceptionalProfile.U s (p 0))
  m : (a.plain s p).secondScale = (shift a s p)⁻¹
  c : (a.plain s p).shearCoefficient = a.amt * deriv ToricCorner.wave (p 0 / s)

theorem plainFrame (hs : 0 < s) (hq : 0 < shift a s p) :
    PlainFrame a s p := by
  have hu := ToricCorner.ExceptionalProfile.U_pos hs (p 0)
  have hm := inv_pos.mpr hq
  have hl := Real.sqrt_pos.mpr hu
  have he : (a.plain s p).matrix =
      ToricCorner.MetricCoefficients.shearMatrix (Real.sqrt (ToricCorner.ExceptionalProfile.U s (p 0))) (shift a s p)⁻¹
        (a.amt * deriv ToricCorner.wave (p 0 / s)) := by
    let q := shift a s p
    let m := a.amt * deriv ToricCorner.wave (p 0 / s)
    change !![ToricCorner.ExceptionalProfile.U s (p 0) + m ^ 2 / q ^ 2, m / q ^ 2; m / q ^ 2, 1 / q ^ 2] =
      ToricCorner.MetricCoefficients.shearMatrix _ q⁻¹ m
    simp only [ToricCorner.MetricCoefficients.shearMatrix, Real.sq_sqrt hu.le,
      div_eq_mul_inv, one_mul, inv_pow, mul_comm]
  exact ⟨ToricCorner.MetricCoefficients.good_shear hl hm he, ToricCorner.MetricCoefficients.l_shear hl hm he,
    ToricCorner.MetricCoefficients.secondScale_shear hm he, ToricCorner.MetricCoefficients.shearCoefficient_shear hm he⟩

theorem plain_contDiffAt (hq : 0 < shift a s p) :
    ContDiffAt ℝ ∞ (a.plain s) p := by
  have hw := (contDiff_infty_iff_deriv.mp ToricCorner.wave_contDiff).2
  have hc : ContDiffAt ℝ ∞ (fun v : Vec => a.amt * deriv ToricCorner.wave (v 0 / s)) p := by fun_prop
  have hj := ToricCorner.ExceptionalProfile.j_contDiff
  have hv := ToricCorner.ExceptionalProfile.v_contDiff
  have hU : ContDiffAt ℝ ∞ (fun v : Vec => ToricCorner.ExceptionalProfile.U s (v 0)) p := by
    unfold ToricCorner.ExceptionalProfile.U
    fun_prop
  have hV : ContDiffAt ℝ ∞ (fun v : Vec => ToricCorner.ExceptionalProfile.V s (v 0)) p := by
    unfold ToricCorner.ExceptionalProfile.V
    fun_prop
  have hd : ContDiffAt ℝ ∞ (shift a s) p := (shift_contDiff a s).contDiffAt
  unfold ToricCorner.Seam.plain ToricCorner.MetricCoefficients.pack
  refine ContDiffAt.prodMk ?_ (hV.add (hd.log hq.ne'))
  rw [contDiffAt_pi]
  intro i
  rw [contDiffAt_pi]
  intro j
  have hn := pow_ne_zero 2 hq.ne'
  fin_cases i <;> fin_cases j
  · exact hU.add ((hc.pow 2).div (hd.pow 2) hn)
  · exact hc.div (hd.pow 2) hn
  · exact hc.div (hd.pow 2) hn
  · exact contDiffAt_const.div (hd.pow 2) hn

theorem weight_plain (hs : 0 < s) (hq : 0 < shift a s p) :
    (a.plain s p).weight = (pinchedCollar s (p 0)).weight := by
  have fr := plainFrame hs hq
  rw [fr.good.weight_eq, fr.good.sqrt_det, fr.l, fr.m]
  change Real.exp (ToricCorner.ExceptionalProfile.V s (p 0) + Real.log (shift a s p)) * _ =
    Real.exp (ToricCorner.ExceptionalProfile.V s (p 0)) * Real.sqrt (ToricCorner.ExceptionalProfile.U s (p 0))
  rw [Real.exp_add, Real.exp_log hq]
  field_simp

theorem shift_pos_core {z : Pair} (hs : 0 < s)
    (hz : |a.amt| * |z.1.1| < z.2.1) :
    0 < shift a s (momentum z) := by
  have hf : |ToricCorner.shearShift s z.1.1| ≤ |z.1.1| := by
    rw [ToricCorner.shearShift, ToricCorner.wave, ← mul_assoc, mul_div_cancel₀ _ hs.ne',
      abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)
  have hj : |a.amt * ToricCorner.shearShift s z.1.1| < z.2.1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hf (abs_nonneg _)).trans_lt hz
  exact neg_lt_iff_pos_add'.mp (abs_lt.mp hj).1

/-- Identification where the shear frame is presented. -/
theorem eq_plain_of_law {z : Pair} {w : Pair → SignedCalibration (TangentFiber Pair)}
    (hs : 0 < s) (hq : 0 < shift a s (momentum z))
    (hw : ∀ᶠ y in 𝓝 z, ShearLaw a.amt s w y) :
    w z = ToricCorner.signedCalibration (a.plain s) (momentum z) := by
  have hq' : ∀ᶠ p in 𝓝 (momentum z), 0 < shift a s p :=
    (shift_contDiff a s).continuous.continuousAt.eventually (lt_mem_nhds hq)
  have hq'' : ∀ᶠ y in 𝓝 z, 0 < shift a s (momentum y) :=
    ToricCorner.continuous_momentum.continuousAt.eventually hq'
  have htor := ToricCorner.signedCalibration_law (f := a.plain s) (x := z)
    (hq'.mono fun _ hh => plain_contDiffAt hh)
    (hq'.mono fun _ hh => (plainFrame hs hh).good)
  refine hw.self_of_nhds.2.unique htor ?_ ?_ rfl ?_
  · filter_upwards [hq''] with y hy
    have fr := plainFrame hs hy
    rw [ToricCorner.MetricCoefficients.firstForm, fr.l, fr.c]
    rfl
  · filter_upwards [hq''] with y hy
    have fr := plainFrame hs hy
    rw [ToricCorner.MetricCoefficients.secondForm, fr.m, fr.c, inv_inv]
    rfl
  · filter_upwards [hw, hq''] with y hwy hy
    rw [hwy.1, ToricCorner.signedCalibration_q, weight_plain hs hy]
    rfl

/-- A source-side recipe already agrees with the toric calibration on the
overlap with transverse collar `i`. The seam amount is minus
the angular twist. We shrink around the overlap point to keep the
shifted momentum positive. -/
theorem source_toric {e : Seam} {w : Panels} {B : ℝ}
    (h : SourceConditions e w B) : ToricConditions w (fun i => -(e.twist i : ℝ)) := by
  intro i a ha z hz hp hq
  have hl : ∀ᶠ y in 𝓝 z, |a.amt| * |y.1.1| < y.2.1 := by
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa [hz] using hp)
  have hc := h.shear_cuff i hz hp hq
  change a.amt = -(e.twist i : ℝ) at ha
  rw [← ha] at hc
  have hs : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨pa, hpa, pb, hpb, hframe⟩ := eventually_prod_iff.mp hc
  filter_upwards [tendsto_fst.eventually hs, tendsto_fst.eventually hpa,
    tendsto_snd.eventually hl.eventually_nhds,
    tendsto_snd.eventually hpb.eventually_nhds.eventually_nhds]
    with sx hs' ha' hl' hb'
  filter_upwards [hl', hb'] with y hy hb
  exact eq_plain_of_law hs' (shift_pos_core hs' hy) (hb.mono fun _ hw => hframe ha' hw)

end Yamabe.Surgery.ProductGeometry.CollarSystem.Estimates

/-!
## Varying the transverse recipe

A criterion allowing change of the transverse
line recipe in the exact pin–cusped-pants product.
-/

namespace Yamabe.Surgery.ProductGeometry.CollarSystem
open Manifolds Filter Topology

theorem CollarConditions.mono {w : Panels} {B B' : ℝ}
    (h : CollarConditions w B) (hB : 0 < B) (hb : B ≤ B') : CollarConditions w B' where
  good := by
    intro z hz hp η he
    obtain ⟨C, hc, hw⟩ := h.good hz hp he
    refine ⟨C, hc, hw.mono fun _ hg => ?_⟩
    exact { hg with qlo := (inv_anti₀ hB hb).trans hg.qlo, qhi := hg.qhi.trans hb }
  band := @h.band

namespace Estimates

def axial (s : ℝ) (x : Face) : SurfaceCalibration (TangentFiber Face) :=
  (pinchedCollar s x.1.1).pull (ContinuousLinearMap.fst ℝ _ _)

def transverse (x : Face) : SurfaceCalibration (TangentFiber Face) :=
  (pantsStatic x.2).pull (ContinuousLinearMap.snd ℝ _ _)

abbrev Variation := ℝ → Face → SurfaceCalibration (TangentFiber Face)

def withVariation (v : Variation) (s : ℝ) (x : Face) : SignedCalibration (TangentFiber Face) :=
  (axial s x).pair (v s x)

/-- Pointwise estimates for replacing the second recipe of a pair. -/
structure Change {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b b' : SurfaceCalibration E) (K η : ℝ) : Prop where
  area : b'.area = b.area
  q : b'.weight = b.weight
  metric : ∀ v, b'.metric v v ≤ K * b.metric v v
  slope : b'.logDerivative = 0 ∨ b' = b
  tiny : ∀ n ∈ b'.phaseClass, UnitBallBound (a.metric + b'.metric) η n.2

/-- A good variation of the transverse factor. Here `K` may depend
on `z` and `η`. `band` asks for the original transverse factor
down to depth 0.6. -/
structure VariationBounds (v : Variation) : Prop where
  reg {s : ℝ} (hs : s ∈ Set.Ioo 0 1) {x : Face}
    (hx : x.2 ∈ interior Pants.core) (t : ℝ) :
      SurfaceCalibration.RegularAt (fun _ => v s) t x
  bounds {z : Face} (hz : z.2 ∈ interior Pants.core) {η : ℝ} (he : 0 < η) :
    ∃ K, 1 ≤ K ∧ ∀ᶠ sx in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 z,
      Change (axial sx.1 sx.2) (transverse sx.2) (v sx.1 sx.2) K η
  band {s : ℝ} (hs : s ∈ Set.Ioo 0 1) {x : Face}
    (hx : x.2 ∈ interior Pants.core) (hp : s ^ (0.6 : ℝ) ≤ x.1.1) :
      v s =ᶠ[𝓝 x] transverse

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem Change.refl {a b : SurfaceCalibration E} {η : ℝ}
    (hb : b.Flat) (he : 0 ≤ η) : Change a b b 1 η where
  area := rfl
  q := rfl
  metric v := by rw [one_mul]
  slope := Or.inr rfl
  tiny n hn := by
    rw [hb n hn]
    exact UnitBallBound.zero.mono he

theorem Change.pull {a b b' : SurfaceCalibration F} {K η : ℝ}
    (h : Change a b b' K η) (L : E →L[ℝ] F) :
    Change (a.pull L) (b.pull L) (b'.pull L) K η where
  area := congrArg (Alternating.pull L) h.area
  q := h.q
  metric v := h.metric (L v)
  slope := h.slope.imp (fun he => by simp [SurfaceCalibration.pull, he]) (congrArg (SurfaceCalibration.pull L))
  tiny := by
    rintro _ ⟨n, hn, rfl⟩
    exact (h.tiny n hn).pull L

end

theorem transverse_regular {x : Face} (hx : x.2 ∈ interior Pants.core) (t : ℝ) :
    SurfaceCalibration.RegularAt (fun _ => transverse) t x := by
  exact (pantsStatic_regular t ((Pants.interior_boundary _).mp hx)).snd

theorem transverse_flat (x : Face) :
    (transverse x).Flat :=
  (pantsStatic_flat x.2).pull _

theorem eventually_small :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo (0 : ℝ) 1 :=
  Ioo_mem_nhdsGT zero_lt_one

theorem eventually_int {z : Face} (hz : z.2 ∈ interior Pants.core) :
    ∀ᶠ x in 𝓝 z, x.2 ∈ interior Pants.core :=
  continuous_snd.continuousAt.eventually (isOpen_interior.mem_nhds hz)

theorem variation_band {v : Variation} (hv : VariationBounds v)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 1) {x : Face}
    (hx : x.2 ∈ interior Pants.core) (hp : s ^ (0.6 : ℝ) ≤ x.1.1) :
    withVariation v s =ᶠ[𝓝 x] cusped := by
  have hpx : s < x.1.1 :=
    (Real.self_lt_rpow_of_lt_one hs.1 hs.2 (by norm_num)).trans_le hp
  have hn : ∀ᶠ y in 𝓝 x, s < y.1.1 :=
    continuous_fst.fst.continuousAt.eventually (lt_mem_nhds hpx)
  filter_upwards [hv.band hs hx hp, hn] with y hy hp'
  rw [withVariation, hy, axial, pinchedCollar_cusp hs.1 (hp'.trans_le (le_abs_self _))]
  rfl

/-- Combining axial (normal) pin recipe and a good variation, at a
single point with explicit bounds. Only the transverse factor
can contribute weighted torsion. -/
theorem variation_good {v : Variation} (hv : VariationBounds v)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 1) {x : Face} (hx : x.2 ∈ interior Pants.core)
    {P Q K C η : ℝ} (hP : 0 < P) (hQ : 0 < Q) (he : 0 < η)
    (hc : P + Q ≤ C)
    (hch : Change (axial s x) (transverse x) (v s x) K (η / 10))
    (hpin : let a := pinchedCollar s x.1.1
            P⁻¹ ≤ a.weight ∧ a.weight ≤ P ∧ UnitBallBound a.metric P a.logDerivative)
    (htr : let b := pantsStatic x.2
           Q⁻¹ ≤ b.weight ∧ b.weight ≤ Q ∧ UnitBallBound b.metric Q b.logDerivative)
    (hn : ∀ u, x.1.1 ^ 2 * (pinchedCollar s x.1.1).metric u u ≤ C * ‖u‖ ^ 2)
    (ht : ∀ u, K * (pantsStatic x.2).metric u u ≤ C * Pants.metric x.2 u u) :
    CalibrationBoundsAt (withVariation v s) x (P * Q) C η := by
  have hp (t : ℝ) : SurfaceCalibration.RegularAt (fun _ => axial s) t x :=
    (pinchedCollar_regular hs.1 t).fst
  have ht' := hv.reg hs hx
  have hr := (hp 0).rep
  have hv' := (ht' 0).rep
  constructor
  · exact fun t => (hp t).pair (ht' t)
  · change (axial s x).area + (v s x).area = _
    rw [hch.area]
    change Alternating.pull _ (pinchedCollar s x.1.1).area + Alternating.pull _ (pantsStatic x.2).area = _
    rw [pinchedCollar_area hs.1, pantsStatic_area ((Pants.interior_boundary _).mp hx)]
    rfl
  · change (P * Q)⁻¹ ≤ (axial s x).weight * (v s x).weight
    rw [hch.q, mul_inv]
    exact mul_le_mul hpin.1 htr.1 (by positivity) ((inv_nonneg.mpr hP.le).trans hpin.1)
  · change (axial s x).weight * (v s x).weight ≤ _
    rw [hch.q]
    exact mul_le_mul hpin.2.1 htr.2.1 ((inv_nonneg.mpr hQ.le).trans htr.1) hP.le
  · have ha : UnitBallBound (axial s x).metric P (axial s x).logDerivative := hpin.2.2.pull _
    have hb : UnitBallBound (v s x).metric Q (v s x).logDerivative := by
      rcases hch.slope with hz | hz
      · rw [hz]
        exact UnitBallBound.zero.mono hQ.le
      · rw [hz]
        exact htr.2.2.pull _
    exact (SurfaceCalibration.testBound_l_pair hr hv' ha hb).mono hc
  · have ha : (axial s x).Flat := pinchedCollar_flat.pull _
    intro p hp
    refine UnitBallBound.mono
      (SurfaceCalibration.testBound_pair (A := 0) hr hv' ?_ hch.tiny p hp) (by linarith only [he])
    intro n hn
    rw [ha n hn]
    exact UnitBallBound.zero
  · intro u
    have hlow : (v s x).metric (u, 0) (u, 0) ≤ 0 := by
      apply (hch.metric _).trans
      change K * (pantsStatic x.2).metric 0 0 ≤ 0
      simp
    change x.1.1 ^ 2 * ((pinchedCollar s x.1.1).metric u u + (v s x).metric (u, 0) (u, 0)) ≤ _
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_of_nonpos_right hlow) (sq_nonneg _)) (hn u)
  · intro u
    change (pinchedCollar s x.1.1).metric 0 0 + (v s x).metric (0, u) (0, u) ≤ _
    rw [map_zero, zero_add]
    exact (hch.metric _).trans (ht u)

theorem divide_bound {K Q C y δ a b : ℝ}
    (h : y * a ≤ Q * b) (hK : 0 ≤ K) (hQ : 0 ≤ Q)
    (hd : 0 < δ) (hy : δ ≤ y) (hb : 0 ≤ b) (hc : K * Q / δ ≤ C) :
    K * a ≤ C * b := by
  have hp := hd.trans_le hy
  have ha : a ≤ Q * b / y := (le_div_iff₀' hp).mpr h
  calc
    _ ≤ K * (Q * b / y) := mul_le_mul_of_nonneg_left ha hK
    _ ≤ K * (Q * b / δ) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (mul_nonneg hQ hb) hd hy) hK
    _ = K * Q / δ * b := by ring
    _ ≤ C * b := mul_le_mul_of_nonneg_right hc hb

/-- The common estimates even with a controlled transverse variation. -/
theorem variation_ok :
    ∃ B, 1 ≤ B ∧ ∀ v : Variation, VariationBounds v → CollarConditions (withVariation v) B := by
  obtain ⟨P, hP, hpin⟩ := pinchedCollar_bounds
  obtain ⟨Q, hQ, htr⟩ := pantsStatic_bounds
  have hp := zero_lt_one.trans_le hP
  have hq := zero_lt_one.trans_le hQ
  refine ⟨P * Q, one_le_mul_of_one_le_of_one_le hP hQ, fun v hv => ⟨?_, ?_⟩⟩
  · intro z hz hi η he
    obtain ⟨K, hK, hk⟩ := hv.bounds hi (show 0 < η / 10 by positivity)
    have hiz : 0 < z.2.boundary ^ 2 := sq_pos_of_pos ((Pants.interior_boundary _).mp hi)
    obtain ⟨δ, hd, hd'⟩ := exists_between hiz
    have hn : ∀ᶠ x in 𝓝 z, |x.1.1| < 1 :=
      continuous_fst.fst.abs.continuousAt.eventually (gt_mem_nhds (by simp [hz]))
    have hy : ∀ᶠ x in 𝓝 z, δ < x.2.boundary ^ 2 :=
      ((Pants.continuous_boundary.comp continuous_snd).pow 2).continuousAt.eventually
        (lt_mem_nhds hd')
    let C := max (P + Q) (K * Q / δ)
    have hc : P + Q ≤ C := le_max_left ..
    have hpc : P ≤ C := (le_add_of_nonneg_right hq.le).trans hc
    refine ⟨C, hP.trans hpc, ?_⟩
    filter_upwards [tendsto_fst.eventually eventually_small,
      tendsto_snd.eventually (eventually_int hi),
      hk, tendsto_snd.eventually hn, tendsto_snd.eventually hy] with
      ⟨s, x⟩ hs hx hch hn' hy'
    obtain ⟨plo, phi, ps, pn⟩ := hpin s hs.1 x.1.1
    obtain ⟨qlo, qhi, qs, qt⟩ := htr x.2 ((Pants.interior_boundary _).mp hx)
    apply variation_good hv hs hx hp hq he hc hch ⟨plo, phi, ps⟩ ⟨qlo, qhi, qs⟩
    · exact fun u => (pn hs.2.le hn'.le u).trans
        (mul_le_mul_of_nonneg_right hpc (sq_nonneg _))
    · exact fun u => divide_bound (qt u) (zero_le_one.trans hK) hq.le hd hy'.le
        ((pantsHyper_rep _).nonneg _) (le_max_right ..)
  · intro z hi
    filter_upwards [tendsto_fst.eventually eventually_small,
      tendsto_snd.eventually (eventually_int hi)]
      with sx hs hx hdepth
    exact variation_band hv hs hx hdepth

end Estimates

end Yamabe.Surgery.ProductGeometry.CollarSystem

/-!
## Rotation side of thick seam

We perturb just the transverse recipe, using `DehnTwist.spin` on the
cuff annuli. The angle increment is minus that in the rotation part
of the seam identification. The cutoff changes slowly in the depth
scale (depth `d` means normal momentum `p = s ^ d`): fully on by
depth 1, fully off by depth 0.6. Thus the derivative with respect to
log normal momentum is small. The sleeve formula then yields small
torsion: at frozen cutoff the rotation pullback of the hyperbolic
sleeve has vanishing torsion, and with varying cutoff the error is
linear in the cutoff derivative. Only the transverse coframe
changes; the potential gets an exact phase correction, so the
curvature is fixed.
-/

namespace Yamabe.Surgery.ProductGeometry.CollarSystem.Estimates

open Manifolds Filter Topology
open scoped ContDiff

/-! ### Cutoff -/

def blend (s : ℝ) : ℝ → ℝ :=
  DehnTwist.twistCutoff (-Real.log s) 0.6 1

lemma neg_log_pos {s : ℝ} (hs : s ∈ Set.Ioo 0 1) : 0 < -Real.log s :=
  neg_pos.mpr (Real.log_neg hs.1 hs.2)

lemma blend_smooth {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    ContDiff ℝ ∞ (blend s) :=
  DehnTwist.twistCutoff_smooth (neg_log_pos hs) (by norm_num)

lemma blend_one {s p : ℝ} (hs : s ∈ Set.Ioo 0 1) (hp : p ≤ s) :
    blend s =ᶠ[𝓝 p] fun _ => 1 :=
  DehnTwist.twistCutoff_one (neg_log_pos hs) (by norm_num)
    (by simpa [ToricCorner.thin, Real.exp_log hs.1] using hp)

lemma blend_zero {s p : ℝ} (hs : s ∈ Set.Ioo 0 1)
    (hp : s ^ (0.6 : ℝ) ≤ p) :
    blend s =ᶠ[𝓝 p] fun _ => 0 :=
  DehnTwist.twistCutoff_zero (neg_log_pos hs) (by norm_num) (by
    rw [Real.rpow_def_of_pos hs.1] at hp
    simpa [ToricCorner.thin, mul_comm] using hp)

/-- Cutoff derivative small in the pin metric (it vanishes unless
that metric is cuspidal). -/
lemma blend_cost {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ p,
      UnitBallBound (pinchedCollar s p).metric δ (deriv (blend s) p • Cyl.dp) := by
  have hl : Tendsto (fun s : ℝ => -Real.log s) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  filter_upwards [eventually_small, hl.eventually (DehnTwist.eventually_twistCutoff
    (by norm_num : (0.6 : ℝ) < 1) hδ)] with s hs he
  intro p
  rcases le_or_gt p s with hp | hp
  · rw [(blend_one hs hp).deriv_eq, deriv_const, zero_smul]
    exact UnitBallBound.zero.mono hδ.le
  rw [pinchedCollar_cusp hs.1 (hp.trans_le (le_abs_self _))]
  have hpp := hs.1.trans hp
  refine ((cusp_dp hpp).smul _).mono ?_
  rw [mul_comm]
  simpa [blend, abs_mul, abs_of_pos hpp] using he p

/-! ### Negative rotation on a cylinder -/

def angle (e : Seam) (i : Fin 3) : ℝ → ℝ := - e.rotAdd i
def phase (e : Seam) (i : Fin 3) : ℝ → ℝ := - e.rotPhase i

lemma angle_smooth (e : Seam) (i : Fin 3) : ContDiff ℝ ∞ (angle e i) :=
  (e.contDiff_rotAdd i).neg

lemma phase_smooth (e : Seam) (i : Fin 3) : ContDiff ℝ ∞ (phase e i) :=
  (e.contDiff_rotPhase i).neg

lemma phase_deriv (e : Seam) (i : Fin 3) (p : ℝ) :
    deriv (phase e i) p = p * deriv (angle e i) p := by
  unfold phase angle
  rw [deriv.neg, deriv.neg, e.deriv_rotPhase, mul_neg]

lemma angle_const (e : Seam) (i : Fin 3) {p : ℝ} (h : p < Seam.rotLo ∨ Seam.rotHi < p) :
    deriv (angle e i) p = 0 ∧ phase e i p = 0 := by
  rcases h with h | h
  · have ha : angle e i =ᶠ[𝓝 p] fun _ => -e.rotFinal i := by
      filter_upwards [gt_mem_nhds h] with q hq
      simp [angle, e.rotAdd_of_lo i hq.le]
    exact ⟨ha.deriv_eq.trans (deriv_const ..), by simp [phase, e.rotPhase_of_lo i h.le]⟩
  · have ha : angle e i =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [lt_mem_nhds h] with q hq
      simp [angle, e.rotAdd_of_hi i hq.le]
    exact ⟨ha.deriv_eq.trans (deriv_const ..), by simp [phase, e.rotPhase_of_hi i h.le]⟩

/-- Variation of the transverse factor on a cuff. Here we use the
ordering (transverse, normal), swapping back when inserting. -/
def spun (e : Seam) (i : Fin 3) (s : ℝ) (z : Pair) : SurfaceCalibration (TangentFiber Pair) :=
  DehnTwist.spin 0 (angle e i) (phase e i) (blend s) z

def radialLine (s : ℝ) (z : Pair) : SurfaceCalibration (TangentFiber Pair) :=
  (pinchedCollar s z.2.1).pull (ContinuousLinearMap.snd ℝ _ _)

def restLine (z : Pair) : SurfaceCalibration (TangentFiber Pair) :=
  (cusp z.1.1).pull (ContinuousLinearMap.fst ℝ _ _)

lemma spun_regular (e : Seam) (i : Fin 3) {s : ℝ} (hs : s ∈ Set.Ioo 0 1)
    {z : Pair} (hp : 0 < z.1.1) (t : ℝ) :
    SurfaceCalibration.RegularAt (fun _ => spun e i s) t z :=
  DehnTwist.spin_regular (angle_smooth ..) (phase_smooth ..) (phase_deriv e i)
    (blend_smooth hs) (by positivity) _

/-- This fits the `Change` criterion for small enough pin width.
The slope is zero. Torsion is small in the product metric, due
to the slow cutoff (`blend_cost`). -/
lemma spun_bound (e : Seam) (i : Fin 3) {η : ℝ} (he : 0 < η) :
    ∃ K, 1 ≤ K ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z : Pair,
      0 < z.1.1 → z.1.1 < convertWidth →
      Change (radialLine s z) (restLine z) (spun e i s z) K η := by
  obtain ⟨K, hK, hb⟩ := DehnTwist.spin_bound 0 (angle_smooth e i) (phase_smooth e i)
    (Set.Icc 0 convertWidth) isCompact_Icc
  have hK' := zero_lt_one.trans_le hK
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_small, blend_cost (div_pos he hK')] with s hs hc
  intro z hp hq
  have h := hb (blend s) z ⟨hp.le, hq.le⟩ (by positivity) (DehnTwist.twistCutoff_mem ..)
  refine ⟨DehnTwist.spin_area, rfl, h.metric, Or.inl rfl, ?_⟩
  intro n hn
  have hsrep := (spun_regular e i hs hp 0).rep
  have hrrep : (radialLine s z).Representable :=
    pinchedCollar_rep.pull _
  rw [← show K * (η / K) = η by field_simp]
  refine h.torsion (div_pos he hK').le ?_ ?_ hn
  · exact fun v => le_add_of_nonneg_left (hrrep.nonneg v)
  · have hdo : UnitBallBound (radialLine s z).metric (η / K) (DehnTwist.db (blend s) z.2.1) :=
      (hc _).pull _
    exact hdo.mono_gram (fun v => le_add_of_nonneg_right (hsrep.nonneg v))

/-! ### Putting the spun line on the pants -/

/-- Transverse point within cuff `i`, on the exact cusp. -/
def LocalCollarCoordinates (i : Fin 3) (x : Face) : Prop :=
  0 < Pants.depth i x.2 ∧ Pants.depth i x.2 < convertWidth

/-- Transverse point away from the rotation. Together with the
pockets, this covers the transverse interior. -/
def Away (x : Face) : Prop := Seam.rotHi < x.2.boundary

/-- Coordinates to use `spun` on a pocket, transverse cuff first. -/
def chart (i : Fin 3) (x : Face) : Pair :=
  (Pants.inverseCollar i x.2, x.1)

open Classical in
def spinVariation (e : Seam) : Variation := fun s x =>
  if h : ∃ i, LocalCollarCoordinates i x then
    SurfaceCalibration.pullField (chart h.choose) (spun e h.choose s) x
  else transverse x

variable {x : Face} {i : Fin 3}

lemma width_lt : convertWidth < Klein.width := by
  norm_num [convertWidth, Klein.width]

lemma LocalCollarCoordinates.mem_band (h : LocalCollarCoordinates i x) : x.2 ∈ Pants.band i :=
  h.2.trans width_lt

lemma LocalCollarCoordinates.chart_range (h : LocalCollarCoordinates i x) :
    0 < (chart i x).1.1 ∧ (chart i x).1.1 < convertWidth := by
  simpa [LocalCollarCoordinates, chart, Pants.inverseCollar_fst _ _ h.mem_band] using h

lemma LocalCollarCoordinates.eventually (h : LocalCollarCoordinates i x) :
    ∀ᶠ y in 𝓝 x, LocalCollarCoordinates i y :=
  ((Pants.continuous_depth i).comp continuous_snd).continuousAt.eventually
    (Ioo_mem_nhds h.1 h.2)

lemma Away.eventually (h : Away x) : ∀ᶠ y in 𝓝 x, Away y :=
  (Pants.continuous_boundary.comp continuous_snd).continuousAt.eventually (lt_mem_nhds h)

lemma cover (hx : x.2 ∈ interior Pants.core) :
    (∃ i, LocalCollarCoordinates i x) ∨ Away x := by
  rcases lt_or_ge Seam.rotHi x.2.boundary with h | h
  · exact Or.inr h
  obtain ⟨i, hi⟩ := Pants.boundary_exists_band _ (h.trans_lt (by norm_num [Seam.rotHi, Klein.width]))
  rw [Pants.boundary_band i _ hi] at h
  exact Or.inl ⟨i, (Pants.interior_iff _).mp hx i,
    h.trans_lt (by norm_num [Seam.rotHi, convertWidth])⟩

lemma LocalCollarCoordinates.smoothAt (h : LocalCollarCoordinates i x) : SmoothAt ⊤ (chart i) x := by
  have hs := (Pants.cuff_invLocalDiffeomorphismAt i (Pants.inverseCollar_width _ _ h.mem_band)).inv_smoothAt
  rw [Pants.cuff_inverseCollar _ _ h.mem_band] at hs
  exact (hs.comp smoothAt_snd).prodMk smoothAt_fst

lemma LocalCollarCoordinates.variation (h : LocalCollarCoordinates i x) (e : Seam) (s : ℝ) :
    spinVariation e s x = SurfaceCalibration.pullField (chart i) (spun e i s) x := by
  have he : ∃ j, LocalCollarCoordinates j x := ⟨i, h⟩
  have hc : he.choose = i := by
    by_contra hh
    exact Set.disjoint_left.mp (Pants.disjoint_band _ _ hh) he.choose_spec.mem_band h.mem_band
  rw [spinVariation, dite_eq_left he, hc]

lemma cuff_cusp (i : Fin 3) {z : Cyl} (hp : 0 < z.1) (hq : z.1 < convertWidth) :
    SurfaceCalibration.pullField (Pants.cuff i) pantsStatic z = cusp z.1 := by
  have ha := (abs_of_pos hp).trans_lt hq
  rw [SurfaceCalibration.pullField, pantsStatic_cuff i (ha.trans width_lt),
    converted_cusp (abs_pos.mpr hp.ne') hp.ne' ha.le]

/-- Cusp transport from cylinder calculation back to pants. -/
lemma LocalCollarCoordinates.transport (h : LocalCollarCoordinates i x)
    {f : Pair → Cyl} (hf : SmoothAt ⊤ f (chart i x))
    (hp : 0 < (f (chart i x)).1) (hq : (f (chart i x)).1 < convertWidth)
    {k : Face → Pants} (hk : Pants.cuff i ∘ f ∘ chart i =ᶠ[𝓝 x] k) :
    ((cusp (f (chart i x)).1).pull (diff f (chart i x))).pull (diff (chart i) x) =
      SurfaceCalibration.pullField k pantsStatic x := by
  have hw := (abs_of_pos hp).trans_lt (hq.trans width_lt)
  rw [← cuff_cusp i hp hq, ← SurfaceCalibration.pullField_congr hk]
  have hc : SmoothAt ⊤ (Pants.cuff i) ((f ∘ chart i) x) := (Pants.cuff_invLocalDiffeomorphismAt i hw).smoothAt
  rw [SurfaceCalibration.pullField_comp hc (hf.comp h.smoothAt),
    SurfaceCalibration.pullField_comp hf h.smoothAt]
  rfl

lemma LocalCollarCoordinates.recovers (h : LocalCollarCoordinates i x) :
    Pants.cuff i (chart i x).1 = x.2 :=
  Pants.cuff_inverseCollar _ _ h.mem_band

lemma transverse_eq_pullField (x : Face) :
    transverse x = SurfaceCalibration.pullField Prod.snd pantsStatic x := by
  rw [SurfaceCalibration.pullField, diff_prod2]; rfl

lemma LocalCollarCoordinates.rest (h : LocalCollarCoordinates i x) :
    SurfaceCalibration.pullField (chart i) restLine x = transverse x := by
  rw [SurfaceCalibration.pullField, restLine, transverse_eq_pullField,
    ← diff_prod1 (chart i x)]
  exact h.transport smoothAt_fst h.chart_range.1 h.chart_range.2
    (h.eventually.mono fun _ hy => hy.recovers)

lemma LocalCollarCoordinates.radial (h : LocalCollarCoordinates i x) (s : ℝ) :
    SurfaceCalibration.pullField (chart i) (radialLine s) x = axial s x := by
  have hc := SurfaceCalibration.pullField_comp smoothAt_snd h.smoothAt (fun z : Cyl => pinchedCollar s z.1)
  rw [show Prod.snd ∘ chart i = Prod.fst from rfl] at hc
  unfold SurfaceCalibration.pullField at hc
  rw [diff_prod1, diff_prod2] at hc
  exact hc.symm

lemma LocalCollarCoordinates.rest_of (h : LocalCollarCoordinates i x) (e : Seam) (s : ℝ)
    (h0 : (blend s x.1.1 = 0 ∧ deriv (blend s) x.1.1 = 0) ∨
      Pants.depth i x.2 < Seam.rotLo ∨ Seam.rotHi < Pants.depth i x.2) :
    spinVariation e s x = transverse x := by
  rw [h.variation, ← h.rest, SurfaceCalibration.pullField, spun, DehnTwist.spin_zero]
  · rfl
  · rcases h0 with hb | hr
    · exact Or.inl hb
    · right
      rw [show (chart i x).1.1 = Pants.depth i x.2 from Pants.inverseCollar_fst _ _ h.mem_band]
      exact angle_const e i hr

lemma Away.variation (h : Away x) (e : Seam) (s : ℝ) :
    spinVariation e s x = transverse x := by
  by_cases hc : ∃ i, LocalCollarCoordinates i x
  · obtain ⟨i, hi⟩ := hc
    exact hi.rest_of _ _ (Or.inr (Or.inr (h.trans_eq (Pants.boundary_band i _ hi.mem_band))))
  · rw [spinVariation, dite_eq_right hc]

lemma rest_off (e : Seam) (s : ℝ)
    (hb : blend s x.1.1 = 0) (hd : deriv (blend s) x.1.1 = 0) :
    spinVariation e s x = transverse x := by
  by_cases hc : ∃ i, LocalCollarCoordinates i x
  · obtain ⟨i, hi⟩ := hc
    exact hi.rest_of _ _ (Or.inl ⟨hb, hd⟩)
  · rw [spinVariation, dite_eq_right hc]

lemma spinVariation_ok (e : Seam) : VariationBounds (spinVariation e) := by
  constructor
  · intro s hs x hx t
    have hct : Tendsto Prod.snd (𝓝 (t, x)) (𝓝 x) := continuous_snd.continuousAt
    rcases cover hx with ⟨i, hi⟩ | ha
    · have hr := spun_regular e i hs hi.chart_range.1 t
      apply (hr.pullFamily hi.smoothAt).congr
      exact hct.eventually
        (hi.eventually.mono fun _ hy => hy.variation e s)
    · apply (transverse_regular hx t).congr
      exact hct.eventually
        (ha.eventually.mono fun _ hy => hy.variation e s)
  · intro z hz η he
    rcases cover hz with ⟨i, hi⟩ | ha
    · obtain ⟨K, hK, hb⟩ := spun_bound e i he
      refine ⟨K, hK, ?_⟩
      filter_upwards [tendsto_fst.eventually hb, tendsto_snd.eventually hi.eventually]
        with sx hs hx
      rw [hx.variation, ← hx.rest, ← hx.radial]
      exact (hs _ hx.chart_range.1 hx.chart_range.2).pull _
    · refine ⟨1, le_rfl, ?_⟩
      filter_upwards [tendsto_snd.eventually ha.eventually] with sx hx
      rw [hx.variation]
      exact Change.refl (transverse_flat _) he.le
  · intro s hs x hx hp
    filter_upwards [continuous_fst.fst.continuousAt.eventually
      (blend_zero hs hp).eventually_nhds] with y hy
    change blend s =ᶠ[𝓝 y.1.1] fun _ => 0 at hy
    exact rest_off _ _ hy.self_of_nhds (hy.deriv_eq.trans (deriv_const ..))

/-! ### Endpoint and toric overlap -/

lemma spinVariation_one (e : Seam) (s : ℝ)
    (hb : blend s x.1.1 = 1) (hd : deriv (blend s) x.1.1 = 0)
    (hx : x.2 ∈ interior Pants.core) :
    spinVariation e s x = SurfaceCalibration.pullField (e.rotInv ∘ Prod.snd) pantsStatic x := by
  rcases cover hx with ⟨i, hi⟩ | ha
  · let f : Pair → Cyl := DehnTwist.rotate (angle e i) ∘ Prod.fst
    have hf : SmoothAt ⊤ f (chart i x) :=
      ((DehnTwist.rotate_smooth (angle_smooth e i)) _).comp smoothAt_fst
    rw [hi.variation, SurfaceCalibration.pullField, spun,
      DehnTwist.spin_one (z := chart i x) (angle_smooth e i) hb hd]
    apply hi.transport hf hi.chart_range.1 hi.chart_range.2
    filter_upwards [hi.eventually] with y hy
    change Pants.cuff i (f (chart i y)) = e.rotInv y.2
    have hw : |(chart i y).1.1| < Klein.width := Pants.inverseCollar_width _ _ hy.mem_band
    conv_rhs => rw [← hy.recovers, e.rotInv_cuff i hw]
    simp [f, DehnTwist.rotate, angle, sub_eq_add_neg]
  · rw [ha.variation, transverse_eq_pullField]
    apply Eq.symm
    apply SurfaceCalibration.pullField_congr
    filter_upwards [ha.eventually] with y hy
    exact e.rotInv_eq_self (le_of_lt hy)

/-- At depth 1, rotation fully on. This is needed as a germ at
the seam itself. -/
lemma target_endpoint (e : Seam) {s : ℝ} (hs : s ∈ Set.Ioo 0 1)
    {x : Face} (hz : x.1.1 = 0) (hx : x.2 ∈ interior Pants.core) :
    withVariation (spinVariation e) s =ᶠ[𝓝 x]
      SignedCalibration.pullField (Prod.map id e.rotInv : Face → Face) (static s) := by
  have hb := blend_one hs (hz.trans_le hs.1.le)
  filter_upwards [continuous_fst.fst.continuousAt.eventually hb.eventually_nhds,
    eventually_int hx] with y hy hi
  change blend s =ᶠ[𝓝 y.1.1] fun _ => 1 at hy
  rw [withVariation, spinVariation_one e s hy.self_of_nhds
    (hy.deriv_eq.trans (deriv_const ..)) hi]
  rw [SurfaceCalibration.pullField_comp (e.smooth_rotInv _) smoothAt_snd, SurfaceCalibration.pullField, SurfaceCalibration.pullField, diff_prod2]
  rw [SignedCalibration.pullField, static, diff_prodMap smoothAt_id ((e.smooth_rotInv _).of_le le_top),
    SurfaceCalibration.pull_prodMap, diff_id, SurfaceCalibration.pull_id]
  rfl

lemma target_cuff (e : Seam) (s : ℝ) (i : Fin 3)
    {z : Pair} (hp : 0 < z.2.1) (hq : z.2.1 < Seam.rotLo) :
    SignedCalibration.pullField (Prod.map id (Pants.cuff i) : Pair → Face)
      (withVariation (spinVariation e) s) z =
      SurfaceCalibration.prod (pinchedCollar s z.1.1) (cusp z.2.1) := by
  let x := (Prod.map id (Pants.cuff i) : Pair → Face) z
  have hc := hq.trans (show Seam.rotLo < convertWidth by norm_num [Seam.rotLo, convertWidth])
  have hw := (abs_of_pos hp).trans_lt (hc.trans width_lt)
  have hd : Pants.depth i x.2 = z.2.1 := Pants.depth_cuff i hw
  have hi : LocalCollarCoordinates i x := ⟨hd.symm ▸ hp, hd.symm ▸ hc⟩
  have he : withVariation (spinVariation e) s x =
      SurfaceCalibration.prod (pinchedCollar s z.1.1) (pantsStatic (Pants.cuff i z.2)) := by
    rw [withVariation, hi.rest_of e s (Or.inr (Or.inl (hd.trans_lt hq)))]
    rfl
  rw [SignedCalibration.pullField, he, diff_prodMap smoothAt_id ((Pants.cuff_invLocalDiffeomorphismAt i hw).smoothAt.of_le le_top),
    SurfaceCalibration.pull_prodMap, diff_id, SurfaceCalibration.pull_id, ← cuff_cusp i hp hc]
  rfl

lemma target_toric (e : Seam) :
    ToricConditions (withVariation (spinVariation e)) (fun _ => 0) := by
  intro i a ha z hz hp hq
  have ht : ∀ᶠ y in 𝓝 z, y.2.1 ∈ Set.Ioo 0 Seam.rotLo :=
    continuous_snd.fst.continuousAt.eventually (Ioo_mem_nhds hp hq)
  filter_upwards [tendsto_fst.eventually eventually_small,
    tendsto_snd.eventually ht.eventually_nhds] with sx hs hx
  filter_upwards [hx] with y hy
  rw [target_cuff _ _ _ hy.1 hy.2, weave_plain hs.1 (show 0 < ToricCorner.momentum y 1 from hy.1) ha]
  rfl

theorem exists_target :
    ∃ B, 1 ≤ B ∧ ∀ e : Seam, ∃ w,
      CollarConditions w B ∧
      ToricConditions w (fun _ => 0) ∧
      ∀ {s : ℝ}, s ∈ Set.Ioo 0 1 → ∀ {x : Face}, x.1.1 = 0 → x.2 ∈ interior Pants.core →
        w s =ᶠ[𝓝 x] SignedCalibration.pullField (Prod.map id e.rotInv : Face → Face) (static s) := by
  obtain ⟨B, hB, h⟩ := variation_ok
  exact ⟨B, hB, fun e =>
    ⟨_, h _ (spinVariation_ok e), target_toric e, target_endpoint e⟩⟩

end Yamabe.Surgery.ProductGeometry.CollarSystem.Estimates

/-!
## Assembling both sides of the thick seams

Where both interpolation parameters are fully on, the rotation
in the seam identification cancels, leaving the seam symmetry.
That preserves the baseline product (or flips it to the opposite
area). This proves agreement for germs.
-/

namespace Yamabe.Surgery.ProductGeometry.CollarSystem.Estimates

open Manifolds Filter Topology BlockPoint

theorem pullField_seamFlip (e : Seam) (s : ℝ) (x : Face) :
    SignedCalibration.pullField (seamFlip e) (static s) x = (static s x).signed e.sign := by
  unfold SignedCalibration.pullField seamFlip static
  have hm : SurfaceCalibration.pull (diff (mirror e) x.1) (pinchedCollar s (mirror e x.1).1) =
      (pinchedCollar s x.1.1).signed e.sign := by
    apply pinchedCollar_symm _ e.sign_cases
    intro v
    rw [diff_mirror, zsmul_eq_mul, neg_mul]
  have ht : SurfaceCalibration.pull (diff e.iso x.2) (pantsStatic (e.iso x.2)) =
      (pantsStatic x.2).signed e.sign := by
    unfold Seam.iso
    apply pantsStatic_symm
    rw [e.sign_cast]
    split <;> simp
  rw [diff_prodMap ((invLocalDiffeomorphismAt_mirror e _).smoothAt.of_le le_top) ((e.smooth_iso _).of_le le_top),
    SurfaceCalibration.pull_prodMap]
  change SurfaceCalibration.prod (SurfaceCalibration.pull _ (pinchedCollar s (mirror e x.1).1))
    (SurfaceCalibration.pull _ (pantsStatic (e.iso x.2))) = _
  rw [hm, ht, SurfaceCalibration.signed_prod]

theorem fits (e : Seam) {s : ℝ} {x : Face} (hz : x.1.1 = 0)
    {src tgt : Sewn}
    (hsrc : src =ᶠ[𝓝 x] SignedCalibration.pullField (shear Pants.area e.alpha) (static s))
    (htgt : tgt =ᶠ[𝓝 (seam e x)]
      SignedCalibration.pullField (Prod.map id e.rotInv : Face → Face) (static s)) :
    SignedCalibration.pullField (seam e) tgt =ᶠ[𝓝 x] fun y => (src y).signed e.sign := by
  let u : Face → Face := shear Pants.area e.alpha
  let r : Face → Face := Prod.map id e.rotInv
  have hc : r ∘ seam e = seamFlip e ∘ u := by
    funext y
    exact Prod.ext rfl (e.rotInv_rot (seamFlip e (u y)).2)
  have hu : SmoothAt ⊤ u x := (invLocalDiffeomorphismAt_shear_pants e hz).smoothAt
  have he := (invLocalDiffeomorphismAt_seam e hz).smoothAt
  have hr (z : Face) : SmoothAt ⊤ r z := smoothAt_fst.prodMk ((e.smooth_rotInv _).comp smoothAt_snd)
  filter_upwards [hsrc, he.continuousAt.eventually htgt,
    hu.eventually, he.eventually] with y hsy hty huy hey
  rw [hsy]
  calc
    SignedCalibration.pullField (seam e) tgt y
        = SignedCalibration.pullField (seam e) (SignedCalibration.pullField r (static s)) y :=
          congrArg (SignedCalibration.pull _) hty
    _ = SignedCalibration.pullField (r ∘ seam e) (static s) y :=
          (SignedCalibration.pullField_comp (hr _) hey _).symm
    _ = SignedCalibration.pullField u (SignedCalibration.pullField (seamFlip e) (static s)) y := by
          rw [hc]
          exact SignedCalibration.pullField_comp (invLocalDiffeomorphismAt_seamFlip e _).smoothAt huy _
    _ = (SignedCalibration.pullField u (static s) y).signed e.sign := by
          rw [SignedCalibration.pullField, pullField_seamFlip e s, SignedCalibration.pull_signed]
          rfl

public theorem exists_system : Nonempty MatchedCollars := by
  obtain ⟨A, hA, hsrc⟩ := exists_source
  obtain ⟨B, hB, htgt⟩ := exists_target
  choose src hs using hsrc
  choose tgt ht using htgt
  refine ⟨{
    B := max A B
    hB := hA.trans (le_max_left ..)
    source := src
    target := tgt
    source_ok := fun e => (hs e).ok.mono (zero_lt_one.trans_le hA) (le_max_left ..)
    target_ok := fun e => (ht e).1.mono (zero_lt_one.trans_le hB) (le_max_right ..)
    source_toric := fun e => source_toric (hs e)
    target_toric := fun e => (ht e).2.1
    fits := ?_
  }⟩
  intro e z hz hi
  filter_upwards [tendsto_fst.eventually eventually_small,
    tendsto_snd.eventually (eventually_int hi),
    (hs e).shear_fit hz hi] with sx hp hix hfit hz'
  apply fits e hz' (hfit hz')
  exact (ht e).2.2 hp (by rw [seam_fst, hz', neg_zero])
    ((seam_mem_interior e hz').mpr hix)

end Yamabe.Surgery.ProductGeometry.CollarSystem.Estimates

end

end OAI
