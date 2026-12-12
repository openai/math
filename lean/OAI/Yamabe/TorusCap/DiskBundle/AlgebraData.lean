module

public import OAI.Yamabe.TorusCap.DiskBundle.Shift
public import OAI.Yamabe.TorusCap.Hexagonal.Frame

/-!
Elementary properties of rotations and radial coframes, cigar profile estimates,
determinants, and formulas in the different coordinates (near core; polar; collar).
-/

namespace OAI

@[expose] public noncomputable section
namespace Yamabe.TorusCap

open Monopole Manifolds
open scoped Real ComplexConjugate

/-- Generator of 01-rotations (per radian). -/
def firstPlaneGenerator : E4 →L[ℝ] E4 :=
  LinearMap.toContinuousLinearMap {
    toFun v := E4.mk (-v 1) (v 0) 0 0
    map_add' := by intros; ext i; fin_cases i <;> simp; ring
    map_smul' := by intros; ext i; fin_cases i <;> simp }

lemma firstPlaneGenerator_apply (v) : firstPlaneGenerator v = E4.mk (-v 1) (v 0) 0 0 := rfl

/-- 01-area form. -/
def area01 (x y : E4) : ℝ := x 0 * y 1 - x 1 * y 0

namespace DiskBundle

abbrev PolarVec := ℝ × ℝ × ℝ × ℝ

/-- Derivative in polar coordinates, angular parameter in turns. -/
def polarTan (r : ℝ) (u : UnitAddCircle) (v : PolarVec) : Vec :=
  ((AddCircle.toCircle u : ℂ) * (v.1 + Complex.I * ((2 * π * r * v.2.1 : ℝ) : ℂ)), v.2.2)

/-- Derivative of `cyl`. -/
def markedPolarTan (p : Slope) (z : ℝ × Tor3) (v : ℝ × (Fin 3 → ℝ)) : Vec :=
  polarTan z.1 (-z.2 1) (v.1, -v.2 1, v.2 0 + p.multiplicity * v.2 1, v.2 2 + p.index * v.2 1)

/-- Local polar coframe before rotating to global coframe. -/
def Radial.inPolar (d : Radial) (v : PolarVec) : E4 :=
  let a := v.2.2.1 / 2
  let b := d.frame (a, v.2.2.2)
  E4.mk (-d.vol * v.1) (d.mer * (v.2.1 + a)) b.1 b.2

lemma Radial.d2_apply (d : Radial) (v) : d.d2 v = d.frame (v.1 / 2, v.2) := by
  simp [Radial.d2, div_eq_inv_mul]

/-- Cigar coframe in polar coordinates before rotating to global. -/
def cigarPolar (p : Slope) (r : ℝ) (v : PolarVec) : E4 :=
  let b := coreFrame p (v.2.2.1 / 2, v.2.2.2)
  E4.mk (-cigarSpeed p r * v.1) (profile p r * (v.2.1 + cigarTwist p v.2.2)) b.1 b.2

end DiskBundle
open DiskBundle

structure DiskBundle.RotationIdentities : Prop where
  rotCos_coe (t : ℝ) : rotCos t = Real.cos (2 * π * t)
  rotSin_coe (t : ℝ) : rotSin t = Real.sin (2 * π * t)
  rotCos_add (u v) : rotCos (u + v) = rotCos u * rotCos v - rotSin u * rotSin v
  rotSin_add (u v) : rotSin (u + v) = rotSin u * rotCos v + rotCos u * rotSin v
  rotCos_neg (u) : rotCos (-u) = rotCos u
  rotSin_neg (u) : rotSin (-u) = -rotSin u
  rotCos_zero : rotCos 0 = 1
  rotSin_zero : rotSin 0 = 0
  rot_trig (u) : rotCos u ^ 2 + rotSin u ^ 2 = 1

  mat_rot01SO (u) : SO4.mat (rot01SO u) = rot01 u
  val_rot01SO (u x) : SO4.val (rot01SO u) x = rot01 u x
  det_rot01 (u) : (rot01 u).det = 1
  rot01_add (u v) : rot01 (u + v) = rot01 u * rot01 v
  rot01SO_zero : rot01SO 0 = 1
  rot01SO_add (u v) : rot01SO (u + v) = rot01SO u * rot01SO v
  rot01SO_neg (u) : rot01SO (-u) = (rot01SO u)⁻¹
  rot_old : rot .old = 1
  firstPlaneGenerator_rot (u x) : firstPlaneGenerator (rot01 u x) = rot01 u (firstPlaneGenerator x)
  area01_rot (u x y) : area01 (rot01 u x) (rot01 u y) = area01 x y

structure DiskBundle.ProfileBounds : Prop where
  speed_pos (p r) : 0 < cigarSpeed p r
  speed_smooth (p) : ContDiff ℝ (⊤ : ℕ∞) (cigarSpeed p)
  speed_small (p) {r} (hr : r ≤ 1 / 100) : cigarSpeed p r = 1
  speed_large (p) {r} (hr : 3 / 5 ≤ r) : cigarSpeed p r = 1
  profile_spec (p) : Profile p (profile p)
  slope_smooth (p) : ContDiff ℝ (⊤ : ℕ∞) (profileSlope p)
  slope_small (p) {r} (hr : r < 1 / 100) : profileSlope p r = 2 * π
  slope_large (p) {r} (hr : 3 / 5 < r) : profileSlope p r = 0
  gauss_small (p) {r} (hr : r < 1 / 100) : gauss p r = 0
  gauss_large (p) {r} (hr : 3 / 5 < r) : gauss p r = 0
  gauss_nonneg (p r) : 0 ≤ gauss p r
  gauss_pos (p) : ∃ r ∈ Set.Ioo (0 : ℝ) (3 / 4), 0 < gauss p r
  continuous_gauss (p) : Continuous (gauss p)
  deriv_profile (p r) : deriv (profile p) r = cigarSpeed p r * profileSlope p r
  deriv_slope (p r) : deriv (profileSlope p) r = -gauss p r * (cigarSpeed p r * profile p r)

structure DiskBundle.DeterminantIdentities : Prop where
  det_coframeMap (d : Radial) (w) : ((d.coframeMap w) ∘L std.symm).det = d.det (radius w)
  invertible_coframeMap (d : Radial) (w) (h : d.det (radius w) ≠ 0) :
    (d.coframeMap w).IsInvertible
  det_pos (d : Radial) {r} (hr : 0 ≤ r) (hm : 0 < r → 0 < d.mer)
    (hv : 0 < d.vol) (hf : 0 < d.frame.det) : 0 < d.det r
  det_shear (p w) : (cigarShear p w).det = 1
  det_coreFrame_pos (p) : 0 < (coreFrame p).det
  det_cigar (p) {r} (hr : 0 ≤ r) : 0 < (cigar p r).det r

structure CoordinateIdentities :
    Prop extends DiskBundle.RotationIdentities, DiskBundle.ProfileBounds, DiskBundle.DeterminantIdentities where
  rd_polar (z) : radius (polar z) = |z.1|
  arg_polar (z) (hz : 0 < z.1) : arg (polar z).1 = z.2.1
  solder_euclidean (d : Radial) (w) (hm : d.mer = 2 * π * radius w) (hv : d.vol = 1) (v) :
    d.coframeMap w v =
      let z : ℂ := -conj v.1 + π * Complex.I * conj w.1 * v.2.1
      let b := d.frame (v.2.1 / 2, v.2.2)
      E4.mk z.re z.im b.1 b.2
  solder_flat (d : Radial) (w) (hm : d.mer = 2 * π * radius w) (hv : d.vol = 1) (v) :
    d.coframeMap w v = std (v.1 + π * Complex.I * w.1 * v.2.1, d.frame (v.2.1 / 2, v.2.2))
  solder_polar (d : Radial) (z : ℝ × UnitAddCircle × CoreTorus) (hz : 0 < z.1) (v) :
    d.coframeMap (polar z) (polarTan z.1 z.2.1 v) = rot01 (-z.2.1) (d.inPolar v)
  ambient_polar (p) (z : ℝ × UnitAddCircle × CoreTorus) (hz : 0 < z.1) (v) :
    ambient p (polar z) (polarTan z.1 z.2.1 v) =
      rot01 (-z.2.1) (cigarPolar p z.1 v)
  darg_polar (z : ℝ × UnitAddCircle × CoreTorus) (hz : 0 < z.1) (v) :
    darg (polar z) (polarTan z.1 z.2.1 v) = v.2.1
  omega01_polar (p) (z : ℝ × UnitAddCircle × CoreTorus) (hz : 0 < z.1) (v) :
    omega01 p (polar z) (polarTan z.1 z.2.1 v) =
      2 * π * v.2.1 - profileSlope p z.1 * (v.2.1 + cigarTwist p v.2.2)
  omega01_small (p w) (hw : radius w < 1 / 100) (v) :
    omega01 p w v = -(2 * π) * cigarTwist p v.2
  solder_cyl (p) (d : Radial) (z : ℝ × Tor3) (hz : 0 < z.1) (v) :
    d.coframeMap (markedPolar p z) (markedPolarTan p z v) = rot01 (z.2 1)
      (d.inPolar (v.1, -v.2 1, v.2 0 + p.multiplicity * v.2 1, v.2 2 + p.index * v.2 1))
  -- On cylindrical part (including collar), global coframe = shift × Hexagonal coframe
  -- (note Hex's first coordinate is s=1−r, not r).
  shift_cyl (p) (z : ℝ × Tor3) (hz : 3 / 5 ≤ z.1) (v) :
    ambient p (markedPolar p z) (markedPolarTan p z v) =
      SO4.val (shift p (z.2 1)) (Hexagonal.frameL (-v.1, v.2))
  rot_normal (p) : SO4.val (rot p) E4.e0 = E4.e0
  rot_tilt (p) : 0 < SO4.val (rot p) E4.e1 1

end Yamabe.TorusCap

end

end OAI
