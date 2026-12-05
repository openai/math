module

public import OAI.Yamabe.Surgery.CoframeLine
public import OAI.Yamabe.Surgery.ProductGeometry.SurfaceCylinder
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace OAI

/-!
# Cuff profiles on surfaces

This file contains pointwise definitions for weighted torsion-free cylinder recipes.
Coordinates are signed momentum and angle (measured in turns).
-/

@[expose] public section
noncomputable section

namespace Yamabe.Surgery.ProductGeometry

open Manifolds

/-- Circumference function in a Fermi collar of a geodesic of length `|c|`. -/
def hyperH (c p : ℝ) : ℝ := Real.sqrt (p^2+c^2)

/-- Hyperbolic Fermi (or cusp if `c=0`) line recipe. -/
def hyper (c p : ℝ) : SurfaceCalibration (ℝ×ℝ) :=
  SurfaceCalibration.ofFrame (complexPair ((hyperH c p)⁻¹ • Cyl.dp) (hyperH c p • Cyl.dt)) 1 0 0

abbrev cusp := hyper 0

def hyperU (c p : ℝ) : ℝ := (p^2+c^2)⁻¹

def hyperV (c p : ℝ) : ℝ := Real.log (hyperH c p)

namespace Profile

def frame (U : ℝ → ℝ) (p : ℝ) : Alternating (ℝ×ℝ) ℂ 1 :=
  complexPair (Real.sqrt (U p) • Cyl.dp) ((Real.sqrt (U p))⁻¹ • Cyl.dt)

def q (U V : ℝ → ℝ) (p : ℝ) : ℝ := Real.exp (V p) * Real.sqrt (U p)

def logSlope (U : ℝ → ℝ) (p : ℝ) : ℝ := p * U p + deriv U p / (2 * U p)

end Profile

/-- Profile recipe with metric coefficient `U`, weight parameter `V`.
Valid under smoothness, `U > 0`, `V'=p U`. -/
def profile (U V : ℝ → ℝ) (p : ℝ) : SurfaceCalibration (ℝ×ℝ) :=
  SurfaceCalibration.ofFrame (Profile.frame U p) (Profile.q U V p) (Profile.logSlope U p • Cyl.dp) 0

end Yamabe.Surgery.ProductGeometry

end

end

end OAI
