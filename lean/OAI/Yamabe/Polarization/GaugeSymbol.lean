module

public import OAI.Yamabe.Polarization.SobolevSpaces
public import OAI.Yamabe.Degree.ComplexDegree
public import OAI.Yamabe.Gauge.ConfigurationAction
public import OAI.Yamabe.Gauge.MonopoleMap
public import OAI.Yamabe.Monopole.BackgroundDefs
import OAI.Yamabe.Index.PrincipalIntertwiners
import OAI.Yamabe.Index.EllipticSymbol
import OAI.Yamabe.Elliptic.AdjointDef
import OAI.Yamabe.Elliptic.SmoothKernel
import OAI.Yamabe.Sobolev.Domain
import OAI.Yamabe.Index.SymbolInvariance
import OAI.Yamabe.Gauge.FredholmAugmentation
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Manifolds.Bundle.ConnectionExistence

/-!
A polarization makes the linearized gauge action and equation complex linear modulo compact
operators.
-/

namespace OAI

public section
noncomputable section

set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

namespace Yamabe.Polarization
open Manifolds Sobolev Monopole Gauge Index.GaugeSign

namespace IsPolarization

sobModels X E
variable [CompactSpace X]
variable {B : Bundle X SpinGaugeGroup} [hB : Fact (B.Regular ⊤)] {p : X → SymbolAction} (hp : IsPolarization B p)

theorem equation_complex_symbol {q : Equation X} (hq : q.RegularBackground B.rotationBundle)
    (m : ℕ) [HighOrder m] :
    Degree.EssentiallyComplexSymbol (configurationAction B (m+1)) (monopoleMap B q m)
      (hp.gaugeStructure (m+2)) (hp.fieldStructure (m+1)) (hp.equationStructure m) := by
  obtain ⟨A, hA⟩ := hB.out.adjointGaugeBundle.exists_conn
  have hθ : B.rotationBundle.SmoothSolder ⊤ q.solderForm := fun x => hq.solder x (Set.mem_univ _)
  intro z
  refine OperatorPair.EssentiallyComplex.near ?_ (near_principalPair hA hq z).symm
  constructor
  · change EssentiallyComplexLinear (sobolevOrbitDerivative B A (m+1)) (hp.gaugeStructure (m+2)) _
    rw [EssentiallyComplexLinear, gaugeStructure_toL, fieldStructure_toL]
    exact Index.compact_comm hB.out.gaugeAlgebraBundle hB.out.configDifferences hB.out.gaugeAlgebraBundle hB.out.configDifferences
      (isOp_orbitDerivative hB.out hA) (isOp_orbitDerivative hB.out hA)
      hp.ga hp.toIsSymbolSymmetry.config_smooth (intertwines_orbit_symbol p) (m+1)
  · change EssentiallyComplexLinear (Principal B q.solderForm A m) _ _
    rw [EssentiallyComplexLinear, fieldStructure_toL, equationStructure_toL]
    exact Index.compact_comm hB.out.configDifferences hB.out.equationTarget hB.out.configDifferences hB.out.equationTarget
      (isOp_principal hB.out hθ hA) (isOp_principal hB.out hθ hA)
      hp.toIsSymbolSymmetry.config_smooth hp.toIsSymbolSymmetry.out_smooth (intertwines_equation_symbol q.solderForm hp.toIsSymbolSymmetry) m

end IsPolarization
end Yamabe.Polarization

end

end

end OAI
