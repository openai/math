module

public import OAI.Yamabe.TorusCap.DiskBundle.Tube
public import OAI.Yamabe.Rn.Coordinates
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
Radial coframes on the disk times the core torus. The meridian determines the two
rotations and the shear used in the cigar coframe.
-/

namespace OAI

@[expose] public noncomputable section
namespace Yamabe.TorusCap

open Manifolds
open scoped Real

def rotCos (u : UnitAddCircle) : ℝ := (AddCircle.toCircle u : ℂ).re
def rotSin (u : UnitAddCircle) : ℝ := (AddCircle.toCircle u : ℂ).im

/-- Rotation in coordinates 0,1 by u turns CCW. -/
@[no_expose] def rot01 (u : UnitAddCircle) : E4 →L[ℝ] E4 :=
  LinearMap.toContinuousLinearMap {
    toFun v := E4.mk
      (rotCos u * v 0 - rotSin u * v 1)
      (rotSin u * v 0 + rotCos u * v 1) (v 2) (v 3)
    map_add' := by intros; ext i; fin_cases i <;> simp <;> ring
    map_smul' := by intros; ext i; fin_cases i <;> simp <;> ring }

lemma rot01_apply (u : UnitAddCircle) (v : E4) :
    rot01 u v = E4.mk
      (rotCos u * v 0 - rotSin u * v 1)
      (rotSin u * v 0 + rotCos u * v 1) (v 2) (v 3) := by rfl

namespace DiskBundle

/-- Tangent vectors to DiskBundle (or its ambient). -/
abbrev Vec := ℂ × ℝ × ℝ

/-- Reference coframe: NEGATIVE w.r.t. complex × core. -/
@[no_expose] def std : Vec ≃L[ℝ] E4 :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun v := E4.mk (-v.1.re) v.1.im v.2.1 v.2.2
    invFun w := (⟨-w 0, w 1⟩, w 2, w 3)
    left_inv := by intro v; simp
    right_inv := by intro w; simp
    map_add' := by intros; ext i; fin_cases i <;> simp; ring
    map_smul' := by intros; ext i; fin_cases i <;> simp }

lemma std_apply (v : Vec) :
    std v = E4.mk (-v.1.re) v.1.im v.2.1 v.2.2 := by rfl

lemma std_symm_apply (w : E4) :
    std.symm w = (⟨-w 0, w 1⟩, w 2, w 3) := by rfl

/-- Radial coefficients and torus coframe, pointwise. On the complement
of the core, the coframe has a simple formula in polar coordinates;
`vol` scales −dr, `mer` scales the twisted angle, `frame` acts on (da/2,db).
"Coframe" loosely: nonsingularity depends on the coefficients.
-/
structure Radial where
  mer : ℝ
  vol : ℝ
  frame : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)

namespace Radial
variable (d : Radial)

-- Diagonal blocks relative to a Cartesian basis rotated into the radial direction:
def d0 (r : ℝ) : ℝ := if r = 0 then 1 else d.vol
def d1 (r : ℝ) : ℝ := if r = 0 then 1 else d.mer / (2 * π * r)

def d2 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  d.frame ∘L ((2 : ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ..)

@[no_expose] def block (r : ℝ) : E4 →L[ℝ] E4 :=
  LinearMap.toContinuousLinearMap {
    toFun v :=
      let w := d.d2 (v 2, v 3)
      E4.mk (d.d0 r * v 0) (d.d1 r * (v 1 + π * r * v 2)) w.1 w.2
    map_add' := by
      intro x y
      have h : ((x + y) 2, (x + y) 3) = (x 2, x 3) + (y 2, y 3) := by rfl
      simp only [h, map_add]; ext i; fin_cases i <;> simp <;> ring
    map_smul' := by
      intro a x
      have h : ((a • x) 2, (a • x) 3) = a • (x 2, x 3) := by rfl
      simp only [h, map_smul]; ext i; fin_cases i <;> simp <;> ring }

lemma block_apply (r : ℝ) (v : E4) :
    d.block r v =
      let w := d.d2 (v 2, v 3)
      E4.mk (d.d0 r * v 0) (d.d1 r * (v 1 + π * r * v 2)) w.1 w.2 := by rfl

/-- Global radial coframe. Cartesian formula via rotating into the radial frame,
applying a block shear and scaling, and rotating back. -/
def coframeMap (w : ℂ × CoreTorus) : Vec →L[ℝ] E4 :=
  rot01 (-arg w.1) ∘L d.block (radius w) ∘L rot01 (arg w.1) ∘L std

def det (r : ℝ) : ℝ := d.d0 r * d.d1 r * d.frame.det / 2

end Radial

/-!
### Cigar data

In polar coordinates the coframe (before rotating to make it global) is
`(−S dr, F (dφ + tw(da,db)), frame(da/2,db))`.

We compute `tw` and `frame` from a pair of rotations aligning the meridian
direction in the Hex metric. For the old filling no rotations are needed,
`tw(da,db)=da/2`, and we are literally in the setting of `Radial.coframeMap`.
-/

def secondLongitudeLength : ℝ := 2 / Real.sqrt 3

namespace MeridianAlignment
variable (p : Slope)

-- Components of the meridian in orthonormal coordinates.
def first := (p.multiplicity : ℝ) / 2
def second := Real.sqrt 3 * (-1 + first p)
def third := secondLongitudeLength * p.index

-- Length after projecting to 12.
def projectedNorm := Real.sqrt (first p ^ 2 + second p ^ 2)

end MeridianAlignment

open MeridianAlignment

/-- Meridian length in the Hex metric. -/
def meridianLength : Slope → ℝ
  | .old => 1
  | .new k => Real.sqrt (projectedNorm (.new k) ^ 2 + third (.new k) ^ 2)

/-- First diagonal coefficient in the triangular frame. -/
def firstLongitudeLength : Slope → ℝ
  | .old => Real.sqrt 3
  | .new k => Real.sqrt 3 / projectedNorm (.new k)

namespace MeridianAlignment
variable (p : Slope)

lemma one_le_first : 1 ≤ first p := by
  have : 2 ≤ p.multiplicity := by cases p <;> simp [Slope.multiplicity]
  unfold first
  rw [le_div_iff₀ (by norm_num), one_mul]
  exact_mod_cast this

lemma first_le_projectedNorm : first p ≤ projectedNorm p :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

lemma one_le_lenMer : 1 ≤ meridianLength p := by
  cases p with
  | old => exact le_rfl
  | new k =>
    refine (one_le_first (.new k)).trans ((first_le_projectedNorm _).trans ?_)
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

lemma first_pos : 0 < first p := one_pos.trans_le (one_le_first p)
lemma projectedNorm_pos : 0 < projectedNorm p := (first_pos p).trans_le (first_le_projectedNorm p)
lemma lenMer_pos : 0 < meridianLength p := one_pos.trans_le (one_le_lenMer p)

-- First rotate in 12 to clear component 2; then in 13 to clear component 3.
-- Here s12, s13 are minus the sines (i.e. we rotate clockwise).
def cos12 := first p / projectedNorm p
def sin12 := second p / projectedNorm p
def cos13 := projectedNorm p / meridianLength p
def sin13 := third p / meridianLength p

def projectedLongitude := cos12 p + sin12 p * Real.sqrt 3

end MeridianAlignment

/-- Last two components of coframe: `coreFrame(da/2,db)`. -/
def coreFrame : Slope → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)
  | .old =>
    (firstLongitudeLength .old • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (secondLongitudeLength • ContinuousLinearMap.snd ℝ ℝ ℝ)
  | .new k =>
    let p := Slope.new k
    (firstLongitudeLength p • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((-sin13 p * projectedLongitude p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (cos13 p * secondLongitudeLength) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Angular twist, acting on the pair (da,db). -/
def cigarTwist : Slope → (ℝ × ℝ) →L[ℝ] ℝ
  | .old => (2 : ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ
  | .new k =>
    let p := Slope.new k
    (cos13 p * projectedLongitude p / 2 / meridianLength p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (sin13 p * secondLongitudeLength / meridianLength p) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Shear before using `Radial.coframeMap`, to additionally twist the disk angle. -/
def cigarShear : Slope → (ℂ × CoreTorus) → Vec →L[ℝ] Vec
  | .old, _ => .id ℝ Vec
  | .new k, w =>
    ContinuousLinearMap.id ℝ Vec +
      ((cigarTwist (.new k) - cigarTwist .old) ∘L ContinuousLinearMap.snd ℝ ℂ (ℝ × ℝ)).smulRight
        ((Complex.I * w.1 * (2 * π : ℝ), 0) : Vec)

/-- Auxiliary step function for inserting length in the radial direction. -/
structure RadialStep (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) f
  small {r} : r < 1 / 4 → f r = 0
  large {r} : 1 / 2 < r → f r = 1
  mono : Monotone f

def radialStep : ℝ → ℝ := Classical.epsilon RadialStep

/-- Radial arclength for a new filling. -/
def stretchedRadius (k : ℕ) (r : ℝ) : ℝ :=
  r + meridianLength (.new k) * radialStep r

/-- Radial length coefficient S. -/
def cigarSpeed : Slope → ℝ → ℝ
  | .old => fun _ => 1
  | .new k => deriv (stretchedRadius k)

variable (p : Slope)

/-- Conditions on a cigar meridian circumference function. -/
structure Profile (F : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) F
  small {r} : r ≤ 1 / 100 → F r = 2 * π * r
  large {r} : 3 / 5 ≤ r → F r = meridianLength p
  pos {r} : 0 < r → 0 < F r
  concave : Antitone (fun r => deriv F r / cigarSpeed p r)

/-- The radial profile of the cigar. -/
def profile : ℝ → ℝ := Classical.epsilon (Profile p)

/-- Derivative of the profile w.r.t. radial arclength. -/
def profileSlope (r : ℝ) : ℝ := deriv (profile p) r / cigarSpeed p r

/-- Gauss curvature (division gives zero at r=0). -/
def gauss (r : ℝ) : ℝ := -deriv (profileSlope p) r / (cigarSpeed p r * profile p r)

/-- Radial data for the cigar. -/
def cigar (r : ℝ) : Radial where
  mer := profile p r
  vol := cigarSpeed p r
  frame := coreFrame p

/-- Cigar coframe, continuing indefinitely (cylinder extension). -/
def ambient (w : ℂ × CoreTorus) : Vec →L[ℝ] E4 :=
  (cigar p (radius w)).coframeMap w ∘L cigarShear p w

/-- Global solder on the cap. -/
def coframe (w : DiskBundle) : Vec →L[ℝ] E4 :=
  ambient p (val w)

end DiskBundle
end Yamabe.TorusCap

end

end OAI
