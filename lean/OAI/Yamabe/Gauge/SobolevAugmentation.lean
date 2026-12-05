module
public import OAI.Yamabe.Gauge.SobolevOperator
public import OAI.Yamabe.Gauge.SmoothAugmentation
public import OAI.Yamabe.Sobolev.Domain
import OAI.Yamabe.Dirac.Fredholm
import OAI.Yamabe.Elliptic.SobolevOperator
import OAI.Yamabe.Manifolds.Bundle.SobolevSections
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity

namespace OAI

/-!
# Augmentation identities on Sobolev spaces
-/

public section

noncomputable section

set_option autoImplicit false
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Gauge

open Yamabe.Manifolds Yamabe.Monopole Yamabe.Dirac Yamabe.Sobolev Yamabe.Elliptic
open Function

sobModels X E
variable [CompactSpace X]
variable {m : ℕ} [HighOrder m]

private theorem order_one : (1 + 4 : ℕ∞) ≤ m := by
  exact_mod_cast (le_trans (by decide : (1 : ℕ) + 4 ≤ 16) (high_order m))

variable {B : Bundle X SpinGaugeGroup} (hB : B.Regular ⊤)
include hB
include E

section
variable {θ : Solder X E4} {A : Connection X AdjointGaugeGroup}
  (hθ : B.rotationBundle.SmoothSolder ⊤ θ) (hA : B.adjointGaugeBundle.SmoothConnection ⊤ A)

private theorem sobolev_targetIdentification :
    ((B.equationTarget.sum B.gaugeAlgebraBundle).hom (B.push fullSymbol.τ)).SobolevSection m (fun _ => targetIdentification.toContinuousLinearMap) :=
  (targetIdentification_vSm (B := B)).sob ((hB.equationTarget.sum hB.gaugeAlgebraBundle).hom (hB.push _))

private theorem out_sumH_eq :
    B.equationTarget.sumSobolev B.gaugeAlgebraBundle m = (Bundle.sobolevSumEquiv hB.equationTarget hB.gaugeAlgebraBundle m).toContinuousLinearMap :=
  Bundle.sumSobolev_eq _

theorem bijective_sobolevTargetIdentification :
    Bijective (sobolevTargetIdentification B m) := by
  rw [sobolevTargetIdentification, out_sumH_eq hB]
  exact (Bundle.bijective_mapSobolev (hB.equationTarget.sum hB.gaugeAlgebraBundle) (hB.push _) (sobolev_targetIdentification hB)
    (fun _ => targetIdentification.bijective)).comp (Bundle.sobolevSumEquiv hB.equationTarget hB.gaugeAlgebraBundle m).bijective

theorem sobolevTargetIdentification_apply
    (v : OutputSpace B m × B.gaugeAlgebraBundle.SobolevSections m) (x : X) :
    sobolevTargetIdentification B m v x = targetIdentification (v.1 x, v.2 x) := by
  rw [sobolevTargetIdentification, ContinuousLinearMap.comp_apply,
    Bundle.mapSobolev_apply (hB.equationTarget.sum hB.gaugeAlgebraBundle) (hB.push _) (sobolev_targetIdentification hB),
    out_sumH_eq hB]
  rfl

include hθ

private theorem sobolev_domainIdentification :
    (B.configDifferences.hom (B.push fullSymbol.ρ)).SobolevSection m (domainIdentification θ) :=
  (domainIdentification_vSm hθ).sob (hB.configDifferences.hom (hB.push _))

theorem bijective_sobolevDomainIdentification :
    Bijective (sobolevDomainIdentification B θ m) :=
  Bundle.bijective_mapSobolev hB.configDifferences (hB.push _) (sobolev_domainIdentification hB hθ) (bijective_domainIdentification hθ)

theorem sobolevDomainIdentification_apply (u : ConfigurationSpace B m) (x : X) :
    sobolevDomainIdentification B θ m u x = domainIdentification θ x (u x) :=
  Bundle.mapSobolev_apply hB.configDifferences (hB.push _) (sobolev_domainIdentification hB hθ) u x

include hA

theorem Principal_apply (u : ConfigurationSpace B (m+1)) (x : X) :
    Principal B θ A m u x = principalOp B θ A u x :=
  (isOp_principal hB hθ hA).sobolevOperator_apply hB.configDifferences hB.equationTarget u x

theorem Row_apply (u : ConfigurationSpace B (m+1)) (x : X) :
    Row B θ A m u x = row B θ A u x :=
  (isOp_row hB hθ hA).sobolevOperator_apply hB.configDifferences hB.gaugeAlgebraBundle u x

omit hθ in
theorem sobolevOrbitDerivative_apply (v : B.gaugeAlgebraBundle.SobolevSections (m+1)) (x : X) :
    sobolevOrbitDerivative B A m v x = orbitDerivative B A v x :=
  (isOp_orbitDerivative hB hA).sobolevOperator_apply hB.gaugeAlgebraBundle hB.configDifferences v x

/-- The full Dirac operator is exactly principal-plus-row
after solder and output reordering. -/
theorem full_aug :
    fullDirac B θ A m ∘L sobolevDomainIdentification B θ (m+1) =
      sobolevTargetIdentification B m ∘L sobolevAugmentedOperator B θ A m := by
  refine ContinuousLinearMap.ext fun u => HilbertSections.ext fun x => ?_
  have hu := u.property.smoothSection hB.configDifferences order_one
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    fullDirac, fullSymbol.H_apply m hB hθ (joinedConnection_cSm hB hθ hA),
    funext (sobolevDomainIdentification_apply hB hθ u), full_augmentedOperator (A := A) hB hθ (hu x),
    sobolevTargetIdentification_apply hB, sobolevAugmentedOperator, ContinuousLinearMap.prod_apply,
    Principal_apply hB hθ hA, Row_apply hB hθ hA]
  rfl

/-- Coulomb row times infinitesimal action is the connection Laplacian
(here packaged as Dirac square of the negative-gradient spec). -/
theorem row_sobolevOrbitDerivative :
    Row B θ A m ∘L sobolevOrbitDerivative B A (m+1) =
      gradientSymbol.sobolevLaplacian m θ B (joinedConnection B θ A) := by
  refine ContinuousLinearMap.ext fun v => HilbertSections.ext fun x => ?_
  have hv := v.property.smoothSection hB.gaugeAlgebraBundle order_one
  have hJ := joinedConnection_cSm hB hθ hA
  have hgrad : gradientSymbol.operator θ B (joinedConnection B θ A) v =
      fun y => (domainIdentification θ y (sobolevOrbitDerivative B A (m+1) v y)).1 := by
    funext y
    rw [sobolevOrbitDerivative_apply hB hA]
    exact grad_orbitDerivative (A := A) (θ := θ) (hv y)
  exact (Row_apply hB hθ hA _ x).trans <| Eq.symm <|
    (congrFun (gradientSymbol.oppositeSobolev_apply m hB hθ hJ _) x).trans <|
      congrArg (fun u => gradientSymbol.neg θ B (joinedConnection B θ A) u x)
        ((gradientSymbol.H_apply (m+1) hB hθ hJ v).trans hgrad)

end

section
variable {T : Type} [TopologicalSpace T] [Space T]
  {θ : T → Solder X E4} {A : T → Connection X AdjointGaugeGroup}
  (hθ : B.rotationBundle.SolderFamily ⊤ θ) (hA : B.adjointGaugeBundle.ConnectionFamily ⊤ A)
include hθ hA

theorem smooth_Principal :
    Smooth ⊤ (fun t => Principal B (θ t) (A t) m) :=
  smoothOn_univ.mp ((isOpFamily_principal hB hθ hA).sobolevOperator_smooth hB.configDifferences hB.equationTarget)

theorem smooth_Row :
    Smooth ⊤ (fun t => Row B (θ t) (A t) m) :=
  smoothOn_univ.mp ((isOpFamily_row hB hθ hA).sobolevOperator_smooth hB.configDifferences hB.gaugeAlgebraBundle)

theorem smooth_sobolevAugmentedOperator :
    Smooth ⊤ (fun t => sobolevAugmentedOperator B (θ t) (A t) m) :=
  (smooth_Principal hB hθ hA).clm_prod (smooth_Row hB hθ hA)

end

end Yamabe.Gauge

end
end
end OAI
