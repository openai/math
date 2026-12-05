module

public import OAI.Yamabe.Localization.HybridGeometry
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
public import OAI.Yamabe.Monopole.OrbitDistancesDef
public import OAI.Yamabe.Monopole.KineticEnergyDef

namespace OAI

/-!
# Localization energy densities, guard and conclusions
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section

namespace Yamabe.Localization.Energy
open Manifolds Monopole
open MeasureTheory Set Filter Topology
open scoped Yamabe.NormedInstances

venues X E

/-- Density of the distance to the regular orbit. -/
def regularOrbitDensity (b : HybridGeometry X) (q : Equation X) (z : Configuration X) (x : X) : ℝ :=
  b.energyCutoff x * ((b.kahlerData x).distRegularOrbit (q.solderForm x) (z.v x)) ^ 2

/--
Our clamp criterion. To scale to the unit interval as in a test guard,
one may divide by the energy threshold.
-/
def regularOrbitIntegral (b : HybridGeometry X) (q : Equation X) (z : Configuration X) : ℝ :=
  ∫ x, regularOrbitDensity b q z x ∂q.metric.volumeMeasure

/-- Density of the distance to the union of the three orbits. -/
def orbitDistanceDensity (b : HybridGeometry X) (q : Equation X) (z : Configuration X) (x : X) : ℝ :=
  b.energyCutoff x * ((b.kahlerData x).distCalibratedOrbits (q.solderForm x) (z.v x)) ^ 2

def orbitDistanceIntegral (b : HybridGeometry X) (q : Equation X) (z : Configuration X) : ℝ :=
  ∫ x, orbitDistanceDensity b q z x ∂q.metric.volumeMeasure

/-- Density of kinetic energy plus ordinary-equation cost. -/
def actionDensity (b : HybridGeometry X) (q : Equation X) (B : Bundle X SpinGaugeGroup)
    (z : Configuration X) (x : X) : ℝ :=
  q.kineticDensity B z x + (1 - b.energyCutoff x) * (‖z.v x‖ ^ 4 + ‖q.Fplus B z.A x‖ ^ 2)

def actionIntegral (b : HybridGeometry X) (q : Equation X) (B : Bundle X SpinGaugeGroup)
    (z : Configuration X) : ℝ :=
  ∫ x, actionDensity b q B z x ∂q.metric.volumeMeasure

/-- Error density allowed in the ramp region. -/
def transitionDensity (b : HybridGeometry X) (q : Equation X) (z : Configuration X) (r : X → ℝ)
    (ρ : ℝ) (x : X) : ℝ :=
  r x * b.energyCutoff x ^ 8 * max 0 ((b.kahlerData x).distRegularOrbit (q.solderForm x) (z.v x) - ρ)

def transitionIntegral (b : HybridGeometry X) (q : Equation X) (z : Configuration X) (r : X → ℝ)
    (ρ : ℝ) : ℝ :=
  ∫ x, transitionDensity b q z r ρ x ∂q.metric.volumeMeasure

/-- Energy estimate conclusions for one piece. -/
structure EnergyBounds (b : HybridGeometry X) (q : Equation X) (B : Bundle X SpinGaugeGroup)
    (z : Configuration X) (L ε : ℝ) : Prop where
  spin (x) : ‖z.v x‖ ≤ L
  sd (x) : ‖q.Fplus B z.A x‖ ≤ L
  kineticDensity : (∫ x, q.kineticDensity B z x ∂q.metric.volumeMeasure) ≤ ε
  spin_int : (∫ x, (1 - b.energyCutoff x) * ‖z.v x‖ ^ 4 ∂q.metric.volumeMeasure) ≤ ε
  sd_int : (∫ x, (1 - b.energyCutoff x) * ‖q.Fplus B z.A x‖ ^ 2 ∂q.metric.volumeMeasure) ≤ ε
  asd : (∫ x, ‖q.Fminus B z.A x‖ ^ 2 ∂q.metric.volumeMeasure) ≤ ε
  clamp : regularOrbitIntegral b q z ≤ ε / 2

end Yamabe.Localization.Energy

end

end OAI
