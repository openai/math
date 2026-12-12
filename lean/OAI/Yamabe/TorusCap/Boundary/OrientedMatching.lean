module

public import OAI.Yamabe.TorusCap.Boundary.CuttingData
public import OAI.Yamabe.TorusCap.ComplexBoundaryProblem
public import OAI.Yamabe.Fredholm.LieSubgroups
import OAI.Yamabe.Gauge.RegularAction

/-!
Signed matching expresses equality of degrees for the cut and closed problems in
corresponding regions.
-/

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap
open Manifolds

variable {p : BoundaryAction} {jpG : ComplexStructure (Lie p.GaugeGroup)} {jpTr : ComplexStructure p.TraceSpace}

/-- Open subgroup version of gauge cut, with complex data unchanged. -/
abbrev InteriorProblem.ComplexData.cut {i : InteriorProblem p} (ji : i.ComplexData jpG jpTr)
    (U : OpenSubgroup i.GaugeGroup) : (i.cut U.inclG).ComplexData jpG jpTr where
  gaugeStructure := ji.gaugeStructure
  fieldStructure := ji.fieldStructure
  equationStructure := ji.equationStructure
  trace_commutes := ji.trace_commutes
  gaugeTrace_commutes ξ := by
    change (i.gaugeTrace.comp U.inclG).dLie _ = jpG ((i.gaugeTrace.comp U.inclG).dLie _)
    rw [SmoothGroupHom.dLie_comp, U.dLie_inclG]
    exact ji.gaugeTrace_commutes ξ
  symbol z := by
    refine ⟨?_, (ji.symbol z).2⟩
    change EssentiallyComplexLinear ((i.action.pull U.inclG).velocity z) _ _
    rw [Gauge.AffineAction.pull_velocity, U.dLie_inclG]
    exact (ji.symbol z).1

/-- Match of signed degrees along the closing-up comparison.
We include here surjectivity of the closed boundary row
linearization at zero, to readily deduce that inclusion on
row targets is complex-linear. -/
def Boundary.Cutting.OrientedMatching (c : InteriorProblem p) (j : InteriorProblem (p.prod p))
    (cfg : c.Configurations → j.Configurations) (jc : c.ComplexData jpG jpTr)
    (jj : j.ComplexData (jpG.prod jpG) (jpTr.prod jpTr)) : Prop :=
  ∀ ⦃w : BoundarySubgroup p⦄ (r : BoundaryTarget w) (s : BoundaryTarget w.diag)
    (b : p.TraceSpace → r.Target) (t : (p.prod p).TraceSpace → s.Target),
    ConnectedSpace w.GroupType → Boundary.Cutting.Rows r s b t → r.Valid b → s.Valid t →
    c.IsEquivariantProblem → j.IsEquivariantProblem → c.Fredholm r b → j.Fredholm s t →
    ∀ (K : Set j.Configurations), j.IsIsolatedSolutionLocus w.diag t K → c.IsIsolatedSolutionLocus w b (cfg ⁻¹' K) →
    ∀ (jw : w.ComplexData jpG) (jr : ComplexStructure r.Target) (js : ComplexStructure s.Target),
    r.ComplexLinearRow b jpTr jr → s.ComplexLinearRow t (jpTr.prod jpTr) js →
    Function.Surjective (fderiv ℝ b 0) →
    c.signedCount jc jw r b jr (cfg ⁻¹' K) = j.signedCount jj jw.diag s t js K

end Yamabe.TorusCap

end

end

end OAI
