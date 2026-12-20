module

public import OAI.NumberTheory.ShaFiniteness.Rebuild.Theory
public import OAI.NumberTheory.ShaFiniteness.Via.Theory
import OAI.NumberTheory.ShaFiniteness.Rebuild.Section
import OAI.NumberTheory.ShaFiniteness.Rebuild.Fold

public section

namespace OAI.NumberTheory.ShaFiniteness

theorem rebuildTheory [TapeTheory] [CabinetPortalTheory] : RebuildTheory where
  rebuild P _ h := by
    obtain ⟨S, rfl, ⟨T⟩⟩ := CabinetPortalTheory.create P.free h.cabinets
    exact (Pack.Portal.image T).finish (fun _ hf => Pack.Portal.budget T hf)

end OAI.NumberTheory.ShaFiniteness
