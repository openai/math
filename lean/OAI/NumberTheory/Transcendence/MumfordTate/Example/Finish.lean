module

public import OAI.NumberTheory.Transcendence.MumfordTate.Example.LogProof
public import OAI.NumberTheory.Transcendence.MumfordTate.K.GeometricDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodDlog

/-!
# Example assembly
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Example

open Groups AlgebraicGeometry Cell

theorem LogExample.assemblyStep [K.GeometricTheory] [DlogTheory]
    [RSys.GradeTheory.{0}] [RSys.IntersectionTheory.{0}] [GmPeriodDlog] :
    LogExample :=
  logExample K.GeometricTheory.category

end OAI.NumberTheory.Transcendence.MumfordTate.Example
