module

import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkMore
public import OAI.NumberTheory.Transcendence.MumfordTate.Example.Frames
public import OAI.NumberTheory.Transcendence.Deep.Leading.LogGamma
import OAI.NumberTheory.Transcendence.MumfordTate.Example.Classes
import OAI.NumberTheory.Transcendence.Curves.Dlog
import OAI.NumberTheory.Transcendence.MixedTate.AV.XPairExtract

/-!
# Relative dlog evaluation and filtration degree
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Example
open AlgebraicGeometry Cell Geo

theorem DlogTheory.assemblyStep [ArchTheory] [LogComparison] [LogGammaInj] : DlogTheory where
  dlog_F k _ _ _ marks := pairForm_mem_FD ((Gm k).extendsLog_dlog _) (cycle_dlogRel marks)
  dlog_period _ _ _ _ s marks L j :=
    Gm.relValue_period_pairForm s (cycle_dlogRel marks) (L.path j) _ (L.coord_path j)

end OAI.NumberTheory.Transcendence.MumfordTate.Example
