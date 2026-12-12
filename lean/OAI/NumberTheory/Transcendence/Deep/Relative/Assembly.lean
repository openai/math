module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.SupplyAssembly
public import OAI.NumberTheory.Transcendence.Deep.Relative.Witness
import OAI.NumberTheory.Transcendence.Deep.Relative.Reflect

/-!
# Assembling the vertical period matrix

From primitive comparison, continuity and the reader input,
we have produced a pool (the basin) and verified all conditions to
obtain the vertical matrix. Here we conclude.
-/

namespace OAI.NumberTheory.Transcendence.Deep.Rel

public theorem FullVertical.assemblyStep [SchemeU.Facts] [Tray.Poincare.{0}]
    [NcfFacts] [Reader] [PM.Primitive.{0, 0}] [ValCellDescent.{0, 0, 0}]
    [EtCellContinuous.{0}] : FullVertical := by
  intro pp hm S I _ _ K T e p hp M hf l hl
  exact vertical pp T e M hf l
    (fun _ D m _ => basin K D m)
    (fun _ D m _ => basin_bright T D m)
    (fun _ D m _ => basin_stable D m)
    (fun _ D m _ b => basin_reflects D pp m b)
    (fun m _ => basin_notes M m)

end OAI.NumberTheory.Transcendence.Deep.Rel
