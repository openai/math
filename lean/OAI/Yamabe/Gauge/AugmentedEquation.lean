module
public import OAI.Yamabe.Gauge.DiracRepresentation
public import OAI.Yamabe.Monopole.Linearization

namespace OAI

/-!
# Raw augmented operator
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Gauge

open Yamabe.Manifolds Yamabe.Monopole Yamabe.Dirac
open ContinuousLinearMap

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (B : Bundle X SpinGaugeGroup) (θ : Solder X E4) (A : Connection X AdjointGaugeGroup)

/-- Change frames from configurations to Dirac triple. -/
def domainIdentification (x : X) : ConfigurationFiber X →L[ℝ] AugmentedDomain :=
  ((compL ℝ E4 E GaugeAlgebra).flip (θ x).inverse).prodMap (.id ℝ Spinor)

/-- Inverse change of frames. -/
def inverseDomainIdentification (x : X) : AugmentedDomain →L[ℝ] ConfigurationFiber X :=
  ((compL ℝ E E4 GaugeAlgebra).flip (θ x)).prodMap (.id ℝ Spinor)

open ContinuousLinearEquiv in
/-- Reorder outputs to Dirac triple. -/
def targetIdentification : (EquationFiber × GaugeAlgebra) ≃L[ℝ] AugmentedTarget :=
  ((prodAssoc ℝ (DualityComponents GaugeAlgebra) Spinor GaugeAlgebra).trans
    ((ContinuousLinearEquiv.refl ℝ (DualityComponents GaugeAlgebra)).prodCongr (prodComm ℝ Spinor GaugeAlgebra))).trans
    (prodAssoc ℝ (DualityComponents GaugeAlgebra) GaugeAlgebra Spinor).symm

/-- Combined connection for principal operators:
Levi–Civita solder plus gauge. -/
abbrev joinedConnection : Connection X SpinGaugeGroup := joinConn (θ.leviCivita B.rotationBundle) A

/-- Coulomb row: positive divergence. -/
def row (u : Configuration X) : X → GaugeAlgebra :=
  gradientSymbol.neg θ B (joinedConnection B θ A) (fun x => (domainIdentification θ x (u x)).1)

/-- Augmented operator. -/
def augmentedOperator (u : Configuration X) (x : X) : EquationFiber × GaugeAlgebra :=
  (principalOp B θ A u x, row B θ A u x)

/-- Orbit tangent operator at `(A,0)`. -/
def orbitDerivative (v : X → GaugeAlgebra) : Configuration X :=
  Configuration.pair (- B.gaugeAlgebraBundle.covariantDerivative (Connection.ad AdjointGaugeGroup A) v) 0

/-- Principal symbol of `augmentedOperator`. -/
def augmentedSymbol (x : X) (ξ : E →L[ℝ] ℝ) (u : ConfigurationFiber X) :
    EquationFiber × GaugeAlgebra :=
  targetIdentification.symm (fullSymbol.principalSymbol θ x ξ (domainIdentification θ x u))

def principalSymbol (x : X) (ξ : E →L[ℝ] ℝ) (u : ConfigurationFiber X) : EquationFiber :=
  (augmentedSymbol θ x ξ u).1

def rowSymbol (x : X) (ξ : E →L[ℝ] ℝ) (u : ConfigurationFiber X) : GaugeAlgebra :=
  (augmentedSymbol θ x ξ u).2

def orbitSymbol (_x : X) (ξ : E →L[ℝ] ℝ) (v : GaugeAlgebra) : ConfigurationFiber X :=
  (-ξ.smulRight v, 0)

omit [FiniteDimensional ℝ E] in
theorem domainIdentification_apply (x : X) (u : ConfigurationFiber X) :
    domainIdentification θ x u = (u.1 ∘L (θ x).inverse, u.2) := rfl

omit [FiniteDimensional ℝ E] in
theorem inverseDomainIdentification_apply (x : X) (u : AugmentedDomain) :
    inverseDomainIdentification θ x u = (u.1 ∘L θ x, u.2) := rfl

theorem targetIdentification_apply (v : EquationFiber × GaugeAlgebra) :
    targetIdentification v = ((v.1.1, v.2), v.1.2) := rfl

theorem targetIdentification_symm_apply (v : AugmentedTarget) :
    targetIdentification.symm v = ((v.1.1, v.2), v.1.2) := rfl

end Yamabe.Gauge

end

end

end OAI
