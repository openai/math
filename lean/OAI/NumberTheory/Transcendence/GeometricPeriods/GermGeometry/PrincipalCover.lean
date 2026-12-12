module

public import OAI.NumberTheory.Transcendence.GeometricPeriods.Core.Bases

/-!
# Coverage of principal opens on marks
-/

public section

namespace OAI.NumberTheory.Transcendence.GeometricPeriods.GermGeometry

open PeriodBounds.MarkedSystems

class Cove : Prop where
  covers {H J : Hall} (f : Pass H J) (h : f.Principal) :
    Set.range f.lift = J.loc ⁻¹' Set.range f.pt ∧ DenseRange f.lift

end OAI.NumberTheory.Transcendence.GeometricPeriods.GermGeometry
