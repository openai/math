module

public import OAI.Yamabe.TorusCap.ChamberDegree.ExteriorFlag
public import OAI.Yamabe.TorusCap.ParallelPolarization

/-!
Signed exterior degrees for the weak and flag boundary conditions with compatible
polarizations.
-/

namespace OAI

public section
noncomputable section

namespace Yamabe.TorusCap.ChamberDegree

open Yamabe.Monopole Yamabe.TorusCap.Chambers

abbrev flagStructure (c : Chamber) (t : TorusAngles) : ComplexStructure (FlagD c t) :=
  (weakStructure t).prod ((discardedSpinorStructure c t).prod (discardedRootStructure t))

lemma flagLin_traceStructure (c : Chamber) (t : TorusAngles) (u : TangentialTrace) :
    flagLin c t (traceStructure u) = flagStructure c t (flagLin c t u) := by
  simp only [flagLin_apply, flagStructure, weakLin_traceStructure, TangentialTrace.w_traceStructure, TangentialTrace.z_traceStructure,
    LowModes.wLow_spinorStructure, LowModes.zLow_transverseStructure, ComplexStructure.prod_apply]

lemma flagIncl_flagStructure (c : Chamber) (t : TorusAngles) (v : FlagD c t) :
    flagIncl c t (flagStructure c t v) = traceStructure (flagIncl c t v) := by
  apply TangentialTrace.ext_split t <;> simp [flagIncl_apply, flagStructure]

lemma flag_complexLinear (c : Chamber) (t : TorusAngles) :
    (flagBoundaryTarget c t).ComplexLinearRow (flagRow c t) traceStructure (flagStructure c t) := by
  intro u v
  rw [fderiv_flagRow, flagLin_traceStructure]

namespace ExteriorData

variable (e : ExteriorData)

/-- Signed analogue of `weakDegree`. At matter-nonresonant labels in the
alcove with `DegreeHypotheses`: signed count, or zero if undefined. -/
@[expose] def signedWeakDegree (j : e.i.ComplexData gaugeTraceStructure traceStructure) (t : TorusAngles) : ℤ :=
  e.i.signedCount j (parallelStructure t) (weakBoundaryTarget t) (weakRow t) (weakStructure t) (e.U t)

/-- Signed analogue of `flagDegree`. At axial parameters in the closed
chamber with `DegreeHypotheses`: signed count, or zero if undefined. -/
@[expose] def signedFlagDegree (j : e.i.ComplexData gaugeTraceStructure traceStructure) (c : Chamber) (t : TorusAngles) : ℤ :=
  e.i.signedCount j parallelTorusStructure (flagBoundaryTarget c t) (flagRow c t) (flagStructure c t) (e.U t)

namespace DegreeHypotheses

variable {e} (he : e.DegreeHypotheses) (j : e.i.ComplexData gaugeTraceStructure traceStructure)
include he

lemma symbol_weak (t : TorusAngles) :
    Degree.EssentiallyComplexSymbol (e.i.constrainedAction (parallelSubgroup t)) (e.i.equationWithTrace (weakRow t))
      (j.gauge (parallelStructure t)) j.fieldStructure (j.equationStructure.prod (weakStructure t)) :=
  j.augmented_complex_symbol (r := weakBoundaryTarget t) (parallelStructure t) (weakStructure t) he.good (valid_weak t) (weak_complexLinear t)

lemma symbol_flag (c : Chamber) (t : TorusAngles) :
    Degree.EssentiallyComplexSymbol (e.i.constrainedAction torusSubgroup) (e.i.equationWithTrace (flagRow c t))
      (j.gauge parallelTorusStructure) j.fieldStructure (j.equationStructure.prod (flagStructure c t)) :=
  j.augmented_complex_symbol (r := flagBoundaryTarget c t) parallelTorusStructure (flagStructure c t) he.good (valid_flag c t) (flag_complexLinear c t)

end DegreeHypotheses
end ExteriorData
end Yamabe.TorusCap.ChamberDegree

end

end

end OAI
