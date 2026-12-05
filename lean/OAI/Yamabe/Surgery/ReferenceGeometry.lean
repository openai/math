module

public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Localization.GeometricBounds
public import OAI.Yamabe.Localization.GeometricInequalities
public import OAI.Yamabe.Surgery.Drilling.AnnulusGeometry
public import OAI.Yamabe.Surgery.Drilling.CapChart

namespace OAI

/-! # Reference geometry geometry

A closed family before drilling; ramp/Hardy hypotheses packaged by Energy's
`HybridGeometry.GeometricEstimates`, etc. Includes exceptional corner profile and presentation.
-/

set_option autoImplicit false

public noncomputable section
namespace Yamabe.Surgery

open Manifolds _root_.OAI.Yamabe.Localization Set Drilling
open scoped Yamabe.NormedInstances

/-- Reference geometry constants, allowed to depend on tolerance but uniform in scale. -/
structure ReferenceConstants where
  maxDepth : ℝ
  depth : 2 ≤ maxDepth
  bound : ℝ
  one_le : 1 ≤ bound
  slack : ℝ
  pos : 0 < slack
  slack_le : slack ≤ 0.001
  radius : ℝ
  radius_pos : 0 < radius
  profile : Drilling.CornerProfile

venue X (Rn 4)

/-- Data promised for large `R`, with bound `B` fixed before tolerance `η`.
The family is parametrized by threshold `D`, used from maxDepth down to 1.01.
Guard scale = exp(-D * R), slack = exp(-ε * R).

This promise describes the geometry globally, and the exceptional chart
on a ball of radius uniform in `R`, large compared to the exp(-R) pin core. -/
structure ReferenceGeometry (o : Orientation X) (b : ℝ → HybridGeometry X)
    (B η : ℝ) (U : ReferenceConstants) (R : ℝ) (raw : AmbientCapPoint → X) : Prop where
  le : B ≤ U.bound
  orientation : o.Regular
  cornerChart : DoubleCornerChart U.radius raw
  pure (D : ℝ) (x : X) : (b D).σ x = 1
  good : HybridGeometry.RegularFamily o b
  bound (D : ℝ) : (b D).Bound B U.bound
  volume (D : ℝ) : (b D).g.volumeMeasure.real univ = Energy.volumeTarget
  strong (D : ℝ) : D ∈ Icc 1.01 U.maxDepth →
    (b D).GeometricEstimates η U.bound (Real.exp (-D * R)) (Real.exp (-U.slack * R))
  initial : (b U.maxDepth).FullyCalibrated η U.bound (Real.exp (-U.maxDepth * R)) (Real.exp (-U.slack * R))
  terminal : (b 1.01).VanishingTransitionMarker η U.bound (Real.exp (-1.01 * R)) (Real.exp (-U.slack * R))
  corner (D : ℝ) : U.profile.LocalModel U.radius R raw o (b D)

end Yamabe.Surgery

end

end OAI
