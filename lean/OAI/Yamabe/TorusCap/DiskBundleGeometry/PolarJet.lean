module

public import OAI.Yamabe.TorusCap.DiskBundle.GaussData
import OAI.Yamabe.TorusCap.DiskBundleGeometry.Algebra
import OAI.Yamabe.TorusCap.DiskBundleGeometry.TubeIdentities
import OAI.Yamabe.Manifolds.TorusBasic
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace OAI

/-!
First jets of the pulled solder and connection on the universal polar chart.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8
noncomputable section
namespace Yamabe.TorusCap.DiskBundleGeometry.PolarJet

open Manifolds DiskBundle Monopole Filter Set
open scoped Real Topology Yamabe.NormedInstances

private def cast (t : ℝ) : UnitAddCircle := t

private def wrap : PolarVec → ℝ × UnitAddCircle × CoreTorus :=
  Prod.map id (Prod.map cast (Prod.map cast cast))

public def chart : PolarVec → ℂ × CoreTorus := polar ∘ wrap

@[expose] public def theta (p : Slope) : Solder PolarVec E4 :=
  Solder.pull chart (ambient p)

@[expose] public def gamma (p : Slope) : Connection PolarVec SO4 :=
  Connection.pull chart (alphaAmbient p)

variable {n : ℕ∞}

private lemma localDiffeomorphismAt_wrap (z) : LocalDiffeomorphismAt n wrap z :=
  LocalDiffeomorphismAt.id.prodMap ((localDiffeomorphismAt_coe_circle _).prodMap ((localDiffeomorphismAt_coe_circle _).prodMap (localDiffeomorphismAt_coe_circle _)))

private lemma smooth_wrap : Smooth n wrap := fun z => (localDiffeomorphismAt_wrap z).smoothAt

private lemma diff_wrap (z v) : diff wrap z v = v := by
  let f (z : PolarVec) := z.2.1
  let a (z : PolarVec) := z.2.2.1
  let b (z : PolarVec) := z.2.2.2
  have hf : SmoothAt 1 f z := smoothAt_snd.fst
  have ha : SmoothAt 1 a z := smoothAt_snd.snd.fst
  have hb : SmoothAt 1 b z := smoothAt_snd.snd.snd
  have hc : Smooth 1 cast := smooth_coe_circle
  have dc (t) : diff cast t = .id ℝ ℝ := diff_coe_circle t
  change diff (fun t => (t.1,(cast ∘ f) t,(cast ∘ a) t,(cast ∘ b) t)) z v = v
  rw [diff_prodMk smoothAt_fst ((hc.comp_smoothAt hf).prodMk ((hc.comp_smoothAt ha).prodMk (hc.comp_smoothAt hb))),
    diff_prodMk (hc.comp_smoothAt hf) ((hc.comp_smoothAt ha).prodMk (hc.comp_smoothAt hb)),
    diff_prodMk (hc.comp_smoothAt ha) (hc.comp_smoothAt hb),
    diff_comp hc.smoothAt hf, diff_comp hc.smoothAt ha, diff_comp hc.smoothAt hb, dc,dc,dc]
  dsimp only [f,a,b]
  rw [diff_fst smoothAt_snd,diff_fst smoothAt_snd.snd,diff_snd smoothAt_snd.snd,diff_snd smoothAt_snd,
    diff_prod1,diff_prod2]
  rfl

public lemma exists_chart {w} (hw : 0 < radius w) : ∃ z : PolarVec, 0 < z.1 ∧ chart z = w :=
  ⟨(radius w,circleLog (arg w.1),circleLog w.2.1,circleLog w.2.2), hw, by
    simp [chart, wrap, cast, polar, radius, norm_mul_toCircle_arg]⟩

private def rotNeg (t : ℝ) := rot01 (-cast t)
private def mu (v : PolarVec) := v.2.1 + v.2.2.1 / 2

public lemma rd_chart {z : PolarVec} (hz : 0 < z.1) : radius (chart z) = z.1 := by
  rw [chart, Function.comp_apply, coordinate_identities.rd_polar]
  exact abs_of_pos hz

public lemma smooth_chart : Smooth n chart := tube_identities.sm_polar.comp smooth_wrap

public lemma chart_inv {z : PolarVec} (hz : 0 < z.1) : (diff chart z).IsInvertible := by
  have h : LocalDiffeomorphismAt 1 chart z :=
    (tube_identities.invLA_polar (z := wrap z) hz).localDiffeomorphismAt.comp (localDiffeomorphismAt_wrap z)
  exact ⟨h.diffEquiv,rfl⟩

private lemma diff_chart (z v) : diff chart z v = polarTan z.1 (cast z.2.1) v := by
  rw [chart, diff_comp tube_identities.sm_polar.smoothAt smooth_wrap.smoothAt, ContinuousLinearMap.comp_apply,
    tube_identities.diff_polar, diff_wrap]
  rfl

private lemma theta_apply (p) {z : PolarVec} (hz : 0 < z.1) (v) :
    theta p z v = rotNeg z.2.1 ((cigar p z.1).inPolar v) := by
  change ambient p _ (diff chart z v) = _
  rw [diff_chart]
  exact coordinate_identities.ambient_polar p (wrap z) hz v

private lemma gamma_apply (p) {z : PolarVec} (hz : 0 < z.1) (v) :
    gamma p z v = (2 * π * v.2.1 - deriv (profile p) z.1 * mu v) • gen01 := by
  change omega01 p _ (diff chart z v) • gen01 = _
  rw [diff_chart]
  exact congrArg (· • gen01) (coordinate_identities.omega01_polar p (wrap z) hz v)

/-! Derivative of the global frame rotation, in turns. -/

private lemma rotNeg_eq :
    rotNeg = fun t => ContinuousLinearMap.id ℝ E4 - Real.sin (2 * π * t) • firstPlaneGenerator
      + (1 - Real.cos (2 * π * t)) • (firstPlaneGenerator ∘L firstPlaneGenerator) := by
  funext t
  refine ContinuousLinearMap.ext fun v => ?_
  ext i
  rw [rotNeg, cast, rot01_apply, coordinate_identities.rotCos_neg, coordinate_identities.rotSin_neg,
    coordinate_identities.rotCos_coe, coordinate_identities.rotSin_coe]
  fin_cases i <;> simp [firstPlaneGenerator_apply] <;> ring

private lemma hasDerivAt_rotNeg (t) :
    HasDerivAt rotNeg ((-(2 * π)) • (rotNeg t ∘L firstPlaneGenerator)) t := by
  have hd := (hasDerivAt_id' t).const_mul (2 * π)
  have hr := ((hasDerivAt_const t (ContinuousLinearMap.id ℝ E4)).sub
    (hd.sin.smul_const firstPlaneGenerator)).add
      ((hd.cos.const_sub 1).smul_const (firstPlaneGenerator ∘L firstPlaneGenerator))
  rw [rotNeg_eq]
  convert! hr using 1
  refine ContinuousLinearMap.ext fun v => ?_
  ext i
  fin_cases i <;> simp [firstPlaneGenerator_apply] <;> ring

/-! First derivative: in the rotated-back coordinates, variation of θ
comes from the radius and from a frame rotation. -/

private def eone : E4 := E4.mk 0 1 0 0

private lemma hasDerivAt_inPolar (p) (v) (r : ℝ) :
    HasDerivAt (fun s => (cigar p s).inPolar v)
      ((deriv (profile p) r * mu v) • eone) r := by
  let b := coreFrame p (v.2.2.1 / 2, v.2.2.2)
  let c := E4.mk (-v.1) 0 b.1 b.2
  have hf := ((coordinate_identities.profile_spec p).smooth.differentiable (by simp) r).hasDerivAt
  convert! ((hf.mul_const (mu v)).smul_const eone).add_const c using 1
  funext s
  ext i
  fin_cases i <;> simp [c, b, Radial.inPolar, cigar, eone, mu]

private lemma dtheta (p) {z : PolarVec} (hz : 0 < z.1)
    (hd : DifferentiableAt ℝ (theta p) z) (u v) :
    fderiv ℝ (theta p) z u v = rotNeg z.2.1 (
      u.1 • ((deriv (profile p) z.1 * mu v) • eone)
        + u.2.1 • (-(2 * π)) • firstPlaneGenerator ((cigar p z.1).inPolar v)) := by
  have hf := (hasDerivAt_inPolar p v z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have hr := (hasDerivAt_rotNeg z.2.1).hasFDerivAt.comp (f := fun x => x.2.1) z
    (hasFDerivAt_snd (p := z) (𝕜 := ℝ)).fst
  have he := ((ContinuousLinearMap.apply ℝ E4 v).hasFDerivAt.comp z hd.hasFDerivAt).unique
    ((hr.clm_apply hf).congr_of_eventuallyEq (by
      filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hz)] with x hx
      exact theta_apply p hx v))
  simpa using ContinuousLinearMap.ext_iff.mp he u

/-- The pulled frame torsion vanishes with connection gamma. -/
public lemma torsion (J : OrthogonalAction.actionDerivative SO4 E4 gen01 = firstPlaneGenerator) (p)
    {z : PolarVec} (hz : 0 < z.1) (hd : DifferentiableAt ℝ (theta p) z) (u v) :
    fderiv ℝ (theta p) z u v + OrthogonalAction.actionDerivative SO4 E4 (gamma p z u) (theta p z v)
      = fderiv ℝ (theta p) z v u + OrthogonalAction.actionDerivative SO4 E4 (gamma p z v) (theta p z u) := by
  have h (w) : firstPlaneGenerator (rotNeg z.2.1 w) = rotNeg z.2.1 (firstPlaneGenerator w) := coordinate_identities.firstPlaneGenerator_rot _ _
  rw [dtheta p hz hd, dtheta p hz hd,
      theta_apply p hz, theta_apply p hz, gamma_apply p hz, gamma_apply p hz,
      map_smul, map_smul, J, smul_apply,
      smul_apply, h, h]
  simp only [← map_smul (rotNeg z.2.1), ← map_add (rotNeg z.2.1)]
  apply congrArg
  ext i
  fin_cases i <;> simp [firstPlaneGenerator_apply, eone, Radial.inPolar, cigar, mu] <;> ring

public lemma gamma_line (p) {z : PolarVec} (hz : 0 < z.1) (v) :
    ∃ t : ℝ, gamma p z v = t • gen01 := ⟨_, gamma_apply p hz v⟩

private lemma dgamma (p) {z : PolarVec} (hz : 0 < z.1) (u v) :
    fderiv ℝ (fun y => gamma p y v) z u =
      (u.1 * -(deriv (deriv (profile p)) z.1 * mu v)) • gen01 := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv (profile p)) :=
    (contDiff_infty_iff_deriv.mp (coordinate_identities.profile_spec p).smooth).2
  have h1 := ((hd.differentiable (by simp) z.1).hasDerivAt.mul_const (mu v))
    |>.const_sub (2 * π * v.2.1) |>.smul_const (gen01 : Lie SO4)
  have he : (fun y => gamma p y v) =ᶠ[𝓝 z]
      (fun r => (2 * π * v.2.1 - deriv (profile p) r * mu v) • gen01) ∘ Prod.fst := by
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hz)] with y hy
    exact gamma_apply p hy v
  rw [((h1.hasFDerivAt.comp z hasFDerivAt_fst).congr_of_eventuallyEq he).fderiv]
  simp [mul_smul]

/-- Exterior derivative part of curvature. -/
public lemma dgamma_skew (p) {z : PolarVec} (hz : 0 < z.1) (u v) :
    fderiv ℝ (fun y => gamma p y v) z u - fderiv ℝ (fun y => gamma p y u) z v
      = (-gauss p z.1 * area01 (theta p z u) (theta p z v)) • gen01 := by
  rw [dgamma p hz, dgamma p hz, coordinate_identities.deriv2_profile, ← sub_smul,
    theta_apply p hz, theta_apply p hz, rotNeg, coordinate_identities.area01_rot]
  apply congrArg (· • gen01)
  simp [Radial.inPolar, cigar, mu, area01]
  ring

end Yamabe.TorusCap.DiskBundleGeometry.PolarJet

end

end OAI
