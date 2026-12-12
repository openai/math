module

public import OAI.Yamabe.TorusCap.BoundaryPolarization
public import OAI.Yamabe.TorusCap.ComplexBoundaryProblem
public import OAI.Yamabe.TorusCap.ChamberDegree.RowWeakConditions

/-!
Complex structures for the parallel gauge subgroup and the weak boundary equation.
-/

namespace OAI

public noncomputable section
namespace Yamabe.TorusCap
open Monopole

abbrev parallelStructure (t : TorusAngles) : (parallelSubgroup t).ComplexData gaugeTraceStructure :=
  ⟨centralizerStructure t.roots, para_centralizerStructure t⟩

abbrev parallelTorusStructure : torusSubgroup.ComplexData gaugeTraceStructure :=
  ⟨centralizerStructure ∅, paraT_centralizerStructure⟩

theorem ChamberDegree.weak_complexLinear (t : TorusAngles) :
    (weakBoundaryTarget t).ComplexLinearRow (weakRow t) traceStructure (weakStructure t) := by
  intro z v
  change fderiv ℝ (weakRow t) z (traceStructure v) = weakStructure t (fderiv ℝ (weakRow t) z v)
  rw [fderiv_weakRow, weakLin_traceStructure]

end Yamabe.TorusCap

end

end OAI
