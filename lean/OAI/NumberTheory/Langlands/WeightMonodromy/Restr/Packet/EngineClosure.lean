module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Engine

import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.EngineGlue
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.RigClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.ChartFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.ChamberClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.PatchClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.EarlyFinishClosure
import OAI.NumberTheory.Langlands.AR.UltraClosure
import OAI.NumberTheory.Langlands.Serre.AbelClosure

/-!
# Engine closure

Import only in closure files.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

theorem engineTheorem : EngineTheorem := by
  have := chartAPI
  have := AR.ultraAPI
  exact engine_glue hubAPI (rig_thm patchThm) earlyFinishThm

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
