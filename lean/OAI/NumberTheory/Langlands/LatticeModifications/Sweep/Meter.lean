module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Dial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rate gauges for normalized small static operations

The meter gives a scale for when a movement error will be small:
at fixed (primary) height, small aperture AND width suffice.
Equivalently, at fixed aperture and width, all large heights suffice.

One meter can be used uniformly in a network of displays.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

structure Meter where
  g : ℝ
  R : ℝ

def Meter.OK (m : Meter) : Prop := 1 ≤ m.g ∧ 1 ≤ m.R

/-- Requested small movement at parameters
`(z, aperture a, static width b)`. -/
structure Meter.Small (m : Meter) (z : ℍ) (a b δ : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ 1
  scale : m.R * (a + |b|) ≤ z.im * δ ^ m.g

/-- Phase/mass/charge movement, output normalized by r. -/
structure Drift {C D : TriCat.{0}} (P : Price C) (Q : Price D)
    (r δ : ℝ) (v : C) (w : D) : Prop where
  lower {p} : P.Ge p v → Q.Ge (p-δ) w
  upper {p} : P.Low p v → Q.Low (p+δ) w
  mass : r * Q.mass w ≤ (1+δ) * P.mass v
  charge : ‖↑r * Q.Z w - P.Z v‖ ≤ δ * P.mass v

def Meter.Clutches (m : Meter) (X Y : Dial)
    (f : X.C.Obj → Y.C.Obj) (a b r : ℝ) : Prop :=
  ∀ (z : ℍ) δ, m.Small z a b δ →
    ∀ v, Drift (X.price z) (Y.price z) r δ v (f v)

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
