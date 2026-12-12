module

public import OAI.NumberTheory.Transcendence.MumfordTate.Companions.Theorem
public import OAI.NumberTheory.Transcendence.MumfordTate.F.TheoremTrace
public import OAI.NumberTheory.Transcendence.MumfordTate.Companions.Claims
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysTheory
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ModelTheorem
import OAI.NumberTheory.Transcendence.MumfordTate.F.Claims
import OAI.NumberTheory.Transcendence.MumfordTate.Padic.Corroborate

/-!
# Theorems C and F: specialization
-/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate

open Deep Groups

namespace F

theorem TraceTheorem.assemblyStep [AbsoluteComparison] [SysTheory] [G.ModelTheorem] :
    TraceTheorem :=
  claims (G.ModelTheorem.final comparisonPP)

end F

namespace Companions

theorem CompanionsTheorem.assemblyStep
    [AbsoluteComparison] [SysTheory] [G.ModelTheorem] [FrameRule.Reduction] [Geo.Mixed]
    [StructureTheory] [Chevalley] [TangentTheory] (hf : FilteredClaim) :
    CompanionsTheorem :=
  claims hf (G.ModelTheorem.final comparisonPP)

theorem FilteredClaim.assemblyStep : FilteredClaim := by
  intro K _ n _ _ X hx p ι i
  exact Set.ext fun x => (hx.ddR_filtered i x).symm

end Companions

end OAI.NumberTheory.Transcendence.MumfordTate
