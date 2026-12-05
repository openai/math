module
public import OAI.Yamabe.Gauge.AugmentedEquation
public import OAI.Yamabe.Gauge.Configuration
public import OAI.Yamabe.Dirac.SobolevOperators
public import OAI.Yamabe.Gauge.OperatorPair

namespace OAI

/-!
# Augmented operator on Sobolev spaces
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Gauge

open Yamabe.Manifolds Yamabe.Monopole Yamabe.Dirac Yamabe.Sobolev Yamabe.Elliptic

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (B : Bundle X SpinGaugeGroup) (θ : Solder X E4) (A : Connection X AdjointGaugeGroup)
variable (m : ℕ)

abbrev diracDomain := (B.push fullSymbol.ρ).SobolevSections m
abbrev diracTarget := (B.push fullSymbol.τ).SobolevSections m

/-- Configuration bundle coordinates → Dirac source coordinates. -/
def sobolevDomainIdentification : ConfigurationSpace B m →L[ℝ] diracDomain B m :=
  B.configDifferences.mapSobolev (B.push fullSymbol.ρ) m (domainIdentification θ)

/-- Output-plus-gauge coordinates → Dirac target coordinates. -/
def sobolevTargetIdentification :
    OutputSpace B m × B.gaugeAlgebraBundle.SobolevSections m →L[ℝ] diracTarget B m :=
  (B.equationTarget.sum B.gaugeAlgebraBundle).mapSobolev (B.push fullSymbol.τ) m (fun _ => targetIdentification.toContinuousLinearMap) ∘L
    B.equationTarget.sumSobolev B.gaugeAlgebraBundle m

/-- Sobolev principal monopole operator. References LC spin and gauge A. -/
def Principal : ConfigurationSpace B (m+1) →L[ℝ] OutputSpace B m :=
  sobolevOperator m B.configDifferences B.equationTarget (principalOp B θ A)

/-- Signed Coulomb row. -/
def Row : ConfigurationSpace B (m+1) →L[ℝ] B.gaugeAlgebraBundle.SobolevSections m :=
  sobolevOperator m B.configDifferences B.gaugeAlgebraBundle (row B θ A)

/-- Orbit derivative at (A,0). -/
def sobolevOrbitDerivative : B.gaugeAlgebraBundle.SobolevSections
    (m+1) →L[ℝ] ConfigurationSpace B m :=
  sobolevOperator m B.gaugeAlgebraBundle B.configDifferences (orbitDerivative B A)

/-- Augmented operator. -/
def sobolevAugmentedOperator : ConfigurationSpace B
    (m+1) →L[ℝ] OutputSpace B m × B.gaugeAlgebraBundle.SobolevSections m :=
  (Principal B θ A m).prod (Row B θ A m)

/-- Dirac operator modeling sobolevAugmentedOperator. -/
abbrev fullDirac : diracDomain B (m+1) →L[ℝ] diracTarget B m :=
  fullSymbol.sobolevOperator m θ B (joinedConnection B θ A)

/-- Gauge pair of principal operator and reference orbit derivative. -/
def principalPair : OperatorPair (B.gaugeAlgebraBundle.SobolevSections (m+2))
    (ConfigurationSpace B (m+1)) (OutputSpace B m) where
  L := sobolevOrbitDerivative B A (m+1)
  D := Principal B θ A m

end Yamabe.Gauge

end

end

end OAI
