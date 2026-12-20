module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Momentum
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

/-- Uniform measure on the interval (0,1]. -/
def intervalLaw : Measure ℝ := volume.restrict (Set.Ioc 0 1)

/-- Rayleigh radius from a uniform variable by inverse tail. -/
def rayleigh (u : ℝ) : ℝ := Real.sqrt (-2 * Real.log u)

/-- Radial mixing law for ν. -/
def radialLaw (t : ℝ) : Measure ℝ :=
  ENNReal.ofReal (2 / t) • Measure.sum fun n : ℕ =>
    intervalLaw.map fun u => t * rayleigh u / (n + (1 : ℝ))

/-- Inverse radial coordinate formula for Λ. -/
def scaleInv (r : ℝ) : ℝ := Real.sqrt (2 * Real.pi) / r

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- Scale standard Gaussians according to the given law,
discarding any mass at zero. -/
def blend (law : Measure ℝ) : Measure E :=
  (((stdGaussian E).prod law).map (fun p : E × ℝ => p.2 • p.1)).restrict {0}ᶜ

/-- Momentum at positive scale t. Its hinge integral at x, test
`max 0 (⟪x,z⟫ - a)` with a > 0, is
`‖x‖ * -log (1 - exp (-a/(t*‖x‖)))`. -/
def ν (t : ℝ) : Measure E :=
  blend E (radialLaw t)

/-- Homogeneous limiting momentum. -/
def Λ : Measure E :=
  (((stdGaussian E).prod (volume.restrict (Set.Ioi 0))).map
    (fun p : E × ℝ => scaleInv p.2 • p.1)).restrict {0}ᶜ

end OAI.NumberTheory.RankCircuits.Momentum
