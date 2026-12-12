module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.Measured
import OAI.NumberTheory.Transcendence.Arith.Local.Frob

/-!
# Local input to measured traces
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.F

open Arith.Local

public theorem LocalFacts.assemblyStep : LocalFacts :=
  fun _ _ _ _ => ⟨exists_geoFrobK .., resDeg_le_finrank ..⟩

end OAI.NumberTheory.Transcendence.MumfordTate.F
