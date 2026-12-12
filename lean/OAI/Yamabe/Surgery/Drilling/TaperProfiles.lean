module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
The interpolation first changes the meridian profile, then stretches the radial
direction and expands the torus. The cutoffs keep the outer coframe fixed.
-/

namespace OAI

@[expose] public section

noncomputable section
namespace Yamabe.Surgery.Drilling.Taper

namespace Profiles

open Real

local notation "Mat" => (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)

/-- Cigar interpolation parameter in time. -/
def cigarTime (t : ℝ) : ℝ := smoothTransition (3 * t)

/-- Stretch parameter. -/
def stretchTime (t : ℝ) : ℝ := smoothTransition (3 * t - 1)

/-- Growth parameter. -/
def expansionTime (t : ℝ) : ℝ := smoothTransition (3 * t - 2)

/-- First-stage interpolation, concentrated on the inner disk. -/
def blend (t r : ℝ) : ℝ := cigarTime t * smoothTransition (6 - r)

def bump (r : ℝ) : ℝ :=
  smoothTransition (4 * (r - 2)) * smoothTransition (4 * (4 - r))

/-- Radial length coefficient. -/
def axial (R t r : ℝ) : ℝ :=
  1 + stretchTime t * bump r * exp (0.75 * R)

/-- Smooth hinge, nonnegative and ≤ x⁺. -/
def smoothPosPart (x : ℝ) : ℝ := x * smoothTransition (4 * x)

/-- Smooth clipping to [0, R], for R ≥ 1. -/
def smoothClip (R y : ℝ) : ℝ := smoothPosPart y + (R - y) - smoothPosPart (R - y)

/-- Taper log-coordinate. -/
def logCoord (R r : ℝ) : ℝ := R * (3.5 - r)

/-- Scale factor for the torus matrix. -/
def torusScale (R t r : ℝ) : ℝ :=
  exp (-R + expansionTime t * smoothClip R (logCoord R r))

def entryMatrix (a b c d : ℝ) : Mat :=
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y := ContinuousLinearMap.snd ℝ ℝ ℝ
  (a • x + b • y).prod (c • x + d • y)

/-- Torus matrix at flat end, up to scale. -/
def corner : Mat := (1 / 40 : ℝ) • entryMatrix 8 (-21) (-3) 8

/-- Torus frame on the disk bundle. -/
def hex : Mat := entryMatrix (√3) 0 0 (2 / √3)

/-- Interpolating shape matrices (with positive determinant throughout [0,1]). -/
def shape (a : ℝ) : Mat := (1 - a) • corner + a • hex

/-- Torus matrix in variables da/2, db. -/
def frame (R t r : ℝ) : Mat := torusScale R t r • shape (blend t r)

end Profiles

/-- Torus matrix at the flat end. -/
def flatMatrix (R : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  Real.exp (-R) • Profiles.corner

end Yamabe.Surgery.Drilling.Taper

end

end

end OAI
