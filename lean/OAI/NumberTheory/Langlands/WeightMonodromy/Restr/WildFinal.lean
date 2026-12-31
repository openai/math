module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.WildResult

import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.AssemblyClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.EngineClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.ReelFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Unpack

/-!
# Restriction closure

Import only in closure files.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

theorem wildRestrictionThm : WildRestrictionThm := by
  exact (Packet.engineTheorem.target Packet.reelTheorem).toWild assemblyThm

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
