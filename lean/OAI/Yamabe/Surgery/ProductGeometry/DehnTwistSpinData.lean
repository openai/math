module

public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Surgery.ProductGeometry.SurfaceProfileData
public import OAI.Yamabe.Surgery.CoframeFamily

namespace OAI

/-!
# Interpolating a Dehn twist

Rank-one coframe on a pair of cylinders. Coordinates (p,t,u,θ).
Compared to the hyperbolic cylinder coframe, rotates the first cylinder
(shears dt) with cutoff b on the second.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Yamabe.Surgery.ProductGeometry.DehnTwist

open Yamabe.Manifolds Set
open scoped ContDiff

abbrev V := (ℝ × ℝ) × ℝ × ℝ

/-- Full rotation. -/
def rotate (g : ℝ → ℝ) (z : Cyl) : Cyl :=
  (z.1, z.2 + (g z.1 : UnitAddCircle))

/-- Cutoff derivative on the second cylinder, pulled to both. -/
def db (b : ℝ → ℝ) (u : ℝ) : Alternating V ℝ 1 :=
  (deriv b u • Cyl.dp).pull (ContinuousLinearMap.snd ℝ _ _)

/-- Explicit coframe and torsion. G' = p g'. -/
def spin (L : ℝ) (g G b : ℝ → ℝ) (z : Cyl × Cyl) : SurfaceCalibration V :=
  let p := z.1.1
  let u := z.2.1
  let H := Real.sqrt (p^2 + L^2)
  let dp : Alternating V ℝ 1 := Cyl.dp.pull (ContinuousLinearMap.fst ℝ _ _)
  let dt : Alternating V ℝ 1 := Cyl.dt.pull (ContinuousLinearMap.fst ℝ _ _)

  let e := complexPair (H⁻¹ • dp) (H • (dt + (b u * deriv g p) • dp))
  SurfaceCalibration.ofFrame e 1 0 (Complex.I • (db b u ⋏ᵣ ((H * deriv g p) • complexPair dp 0 + G p • e)))

structure SpinBound (C L : ℝ) (g G b : ℝ → ℝ) (z : Cyl × Cyl) : Prop where
  metric (v : V) :
    (spin L g G b z).metric v v ≤ C * (hyper L z.1.1).metric v.1 v.1
  torsion {m : Gram V} {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hm : ∀ v, (spin L g G b z).metric v v ≤ m v v)
    (hd : UnitBallBound m δ (db b z.2.1))
    {en : Alternating V ℂ 1 × Alternating V ℂ 2} (hen : en ∈ (spin L g G b z).phaseClass) :
    UnitBallBound m (C * δ) en.2

end Yamabe.Surgery.ProductGeometry.DehnTwist

end

end OAI
