module
public import OAI.Yamabe.Gauge.SobolevAugmentation
public import OAI.Yamabe.Gauge.ConfigurationAction
public import OAI.Yamabe.Gauge.MonopoleMap
public import OAI.Yamabe.Degree.GaugeDegree
public import OAI.Yamabe.Monopole.BackgroundDefs
import OAI.Yamabe.Manifolds.Bundle.SobolevConfigs
import OAI.Yamabe.Gauge.SobolevEquation
import OAI.Yamabe.Degree.Linearization
import OAI.Yamabe.Gauge.ActionDifferential
import OAI.Yamabe.Monopole.Background
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Dirac.Fredholm
import OAI.Yamabe.Gauge.PairIndex
import OAI.Analysis.Fredholm.CompactOperators
import OAI.Analysis.Fredholm.QuasiIsomorphism
import OAI.Yamabe.Manifolds.Bundle.VectorSections

namespace OAI

/-!
# Gauge orbit augmentation and Fredholm pair
-/

public section

noncomputable section

set_option autoImplicit false
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Gauge

open Yamabe.Manifolds Yamabe.Monopole Yamabe.Dirac Yamabe.Sobolev Yamabe.Elliptic

sobModels X E
variable [CompactSpace X]
variable {B : Bundle X SpinGaugeGroup} [Fact (B.Regular ⊤)] {m : ℕ} [HighOrder m]
variable {θ : Solder X E4} {A : Connection X AdjointGaugeGroup}
  (hθ : B.rotationBundle.SmoothSolder ⊤ θ) (hA : B.adjointGaugeBundle.SmoothConnection ⊤ A)

include hA

theorem sobolevOrbitDerivative_eq_velocity {x : ConfigurationSpace B m}
    (hx : configuration x = Configuration.pair A 0) :
    sobolevOrbitDerivative B A m = (configurationAction B m).velocity x := by
  have hB : B.Regular ⊤ := Fact.out
  refine ContinuousLinearMap.ext fun v => HilbertSections.ext fun p => ?_
  exact (sobolevOrbitDerivative_apply hB hA v p).trans <| Eq.symm <| (congrFun (configurationAction_velocity x v) p).trans (by
    rw [hx]
    exact Prod.ext rfl (map_zero (Spinor.act (v p))))

theorem compact_velocity_sub_sobolevOrbitDerivative (x : ConfigurationSpace B m) :
    IsCompactOperator ⇑((configurationAction B m).velocity x - sobolevOrbitDerivative B A m) := by
  -- Compare at (A,0), an actual point of affine configuration space.
  have hs : B.SmoothConfig ⊤ (Configuration.pair A 0) := .mk hA Bundle.smoothSection_zero
  rw [sobolevOrbitDerivative_eq_velocity hA (config_toConfigurationSpace (sobolevConfig_of_xSm hs))]
  exact (configurationAction B m).compact_velocity_sub (configurationAction_rep_good B m) _ _

theorem near_principalPair {q : Equation X} (hq : q.RegularBackground B.rotationBundle)
    (x : ConfigurationSpace B (m+1)) :
    (Degree.linearization (configurationAction B (m+1)) (monopoleMap B q m) x).AgreeModuloCompact (principalPair B q.solderForm A m) :=
  ⟨compact_velocity_sub_sobolevOrbitDerivative hA x, compact_fderiv_Q_sub_Principal B m hq hA x⟩

include hθ

theorem principalPair_compact :
    IsCompactOperator ⇑((principalPair B θ A m).D.comp (principalPair B θ A m).L) := by
  -- Compare to the genuine linearization for the ordinary equation;
  -- covariance implies compactness of the latter composed with velocity.
  let q : Equation X := Equation.ordinary B.rotationBundle θ
  have hB : B.Regular ⊤ := Fact.out
  have hq : q.RegularBackground B.rotationBundle := Equation.good_ordinary hB.rotationBundle hθ
  have hd : Degree.Equivariant (configurationAction B (m+1)) (outputRepresentation B m) (monopoleMap B q m) :=
    Q_act B m hq
  exact (near_principalPair hA hq (0 : ConfigurationSpace B (m+1))).compact (hd.compact (outputRepresentation_good B m) 0)

variable [Boundaryless X]

theorem fredholm_row_sobolevOrbitDerivative :
    (Row B θ A m ∘L sobolevOrbitDerivative B A (m+1)).IsFredholm := by
  have hB : B.Regular ⊤ := Fact.out
  rw [row_sobolevOrbitDerivative hB hθ hA]
  exact (gradientSymbol.lap_fredholm m hB hθ (joinedConnection_cSm hB hθ hA)).1

theorem index_row_sobolevOrbitDerivative :
    (Row B θ A m ∘L sobolevOrbitDerivative B A (m+1)).index = 0 := by
  have hB : B.Regular ⊤ := Fact.out
  rw [row_sobolevOrbitDerivative hB hθ hA]
  exact (gradientSymbol.lap_fredholm m hB hθ (joinedConnection_cSm hB hθ hA)).2

theorem fredholm_row_velocity (x : ConfigurationSpace B (m+1)) :
    (Row B θ A m ∘L (configurationAction B (m+1)).velocity x).IsFredholm := by
  refine (fredholm_row_sobolevOrbitDerivative hθ hA).of_compact_sub ?_
  rw [← ContinuousLinearMap.comp_sub]
  exact (compact_velocity_sub_sobolevOrbitDerivative hA x).clm_comp _

omit [Boundaryless X] in
private theorem quasi_aug :
    (sobolevAugmentedOperator B θ A m).IsQuasiIso (fullDirac B θ A m) (sobolevDomainIdentification B θ (m+1)) (sobolevTargetIdentification B m) :=
  .of_bijective (bijective_sobolevDomainIdentification Fact.out hθ) (bijective_sobolevTargetIdentification Fact.out)
    (fun u => DFunLike.congr_fun (full_aug Fact.out hθ hA) u)

theorem fredholm_sobolevAugmentedOperator :
    (sobolevAugmentedOperator B θ A m).IsFredholm :=
  (quasi_aug hθ hA).isFredholm_iff.mpr
    (fullSymbol.fredholm m Fact.out hθ (joinedConnection_cSm Fact.out hθ hA))

theorem principalPair_good :
    (principalPair B θ A m).IsFredholm :=
  OperatorPair.isFredholm_of_row (principalPair_compact hθ hA) (fredholm_row_sobolevOrbitDerivative hθ hA) (fredholm_sobolevAugmentedOperator hθ hA)

/-- Augmentation formula: gauge quotient virtual dimension equals
Dirac index of the augmented spec. -/
theorem index_principalPair :
    (principalPair B θ A m).index = (fullDirac B θ A m).index := by
  calc
    _ = (sobolevAugmentedOperator B θ A m).index - (Row B θ A m ∘L sobolevOrbitDerivative B A (m+1)).index :=
      (principalPair_good hθ hA).index_of_row (fredholm_row_sobolevOrbitDerivative hθ hA)
    _ = _ := by rw [index_row_sobolevOrbitDerivative hθ hA, sub_zero]; exact (quasi_aug hθ hA).index_eq

end Yamabe.Gauge

end
end
end OAI
