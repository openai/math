module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Hodge
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate
import OAI.NumberTheory.Transcendence.MixedTate.Nori.HodgeAPI
import OAI.NumberTheory.Transcendence.MixedTate.Nori.NSysSteps

/-! # Tate on comparison systems from Nori -/

open AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.MixedTate
open MumfordTate

public theorem NHodgeTate.assemblyStep [ArchTateTheory] : NHodgeTate := by
  rw [NHodgeTate, ← gm_frames_nsys, Cell.Frames.hodge_dual_nsys, gm_dual_hsys]

end OAI.NumberTheory.Transcendence.MixedTate
