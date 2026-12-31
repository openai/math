module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Assembly

import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.AssemblyBoxes
import OAI.NumberTheory.Langlands.AR.BoxesClosure
import OAI.NumberTheory.Langlands.AR.WarehouseClosure
import OAI.Logic.Langlands.Deliver
import OAI.Logic.Langlands.RealizationClosure
import OAI.NumberTheory.Langlands.IsSylv.SylvProof
import OAI.NumberTheory.Langlands.Serre.AbelClosure

/-!
# Assembly closure

Import only in closure files.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

theorem assemblyThm : AssemblyThm := by
  exact assembly_of_boxes (AR.boxesThm AR.warehouseThm)

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
