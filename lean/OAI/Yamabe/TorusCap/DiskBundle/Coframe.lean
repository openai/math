module

public import OAI.Yamabe.TorusCap.DiskBundle.Tube
public import OAI.Yamabe.Rn.Coordinates
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Analysis.Calculus.ContDiff.Defs

namespace OAI

/-!
Cigar coframe.
-/

set_option autoImplicit false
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

/-- Rotation in coordinates 1,2 by u turns CCW. -/
@[no_expose] def rot12 (u : UnitAddCircle) : E4 →L[ℝ] E4 :=
  LinearMap.toContinuousLinearMap {
    toFun v := E4.mk (v 0)
      (rotCos u * v 1 - rotSin u * v 2)
      (rotSin u * v 1 + rotCos u * v 2) (v 3)
    map_add' := by intros; ext i; fin_cases i <;> simp <;> ring
    map_smul' := by intros; ext i; fin_cases i <;> simp <;> ring }

lemma rot12_apply (u : UnitAddCircle) (v : E4) :
    rot12 u v = E4.mk (v 0)
      (rotCos u * v 1 - rotSin u * v 2)
      (rotSin u * v 1 + rotCos u * v 2) (v 3) := by rfl

namespace DiskBundle

abbrev Vec := ℂ × ℝ × ℝ

/-- Reference coframe: NEGATIVE w.r.t. complex × core. -/
@[no_expose] def std : Vec ≃L[ℝ] E4 :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun v := E4.mk (-v.1.re) v.1.im v.2.1 v.2.2
    invFun w := (⟨-w 0,w 1⟩, w 2, w 3)
    left_inv := by intro v; simp
    right_inv := by intro w; simp
    map_add' := by intros; ext i; fin_cases i <;> simp; ring
    map_smul' := by intros; ext i; fin_cases i <;> simp }

lemma std_apply (v : Vec) :
    std v = E4.mk (-v.1.re) v.1.im v.2.1 v.2.2 := by rfl

lemma std_symm_apply (w : E4) :
    std.symm w = (⟨-w 0,w 1⟩, w 2, w 3) := by rfl

/-- Radial coefficients and torus frame, pointwise. -/
structure Radial where
  mer : ℝ
  vol : ℝ
  frame : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)

namespace Radial
variable (d : Radial)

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
      have h : ((x+y) 2, (x+y) 3) = (x 2,x 3) + (y 2,y 3) := by rfl
      simp only [h, map_add]; ext i; fin_cases i <;> simp <;> ring
    map_smul' := by
      intro a x
      have h : ((a • x) 2, (a • x) 3) = a • (x 2,x 3) := by rfl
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

def meridianLength : Slope → ℝ
  | .old => 1
  | .new => Real.sqrt 3

def firstLongitudeLength : Slope → ℝ
  | .old => Real.sqrt 3
  | .new => 1

def secondLongitudeLength : ℝ := 2 / Real.sqrt 3

def delta : Slope → ℝ
  | .old => 0
  | .new => -1/12

variable (p : Slope)

structure Profile (F : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) F
  small {r} : r ≤ 1/100 → F r = 2 * π * r
  large {r} : 3/5 ≤ r → F r = meridianLength p
  pos {r} : 0 < r → 0 < F r
  concave : Antitone (deriv F)

def profile : ℝ → ℝ := Classical.epsilon (Profile p)

/-- Gauss curvature (division gives zero at r=0). -/
def gauss (r : ℝ) : ℝ := -deriv (deriv (profile p)) r / profile p r

def coreFrame : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (firstLongitudeLength p • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (secondLongitudeLength • ContinuousLinearMap.snd ℝ ℝ ℝ)

def cigar (r : ℝ) : Radial where
  mer := profile p r
  vol := 1
  frame := coreFrame p

def ambient (w : ℂ × CoreTorus) : Vec →L[ℝ] E4 :=
  (cigar p (radius w)).coframeMap w

/-- Global solder on the cap. -/
def coframe (w : DiskBundle) : Vec →L[ℝ] E4 :=
  ambient p (val w)

end DiskBundle
end Yamabe.TorusCap

end

end OAI
