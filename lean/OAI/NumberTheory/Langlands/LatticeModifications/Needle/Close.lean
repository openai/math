module

public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Announce
import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Workroom

/-! Passive repair closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

public theorem law : Law := by
  exact ⟨fun shop _ _ good mv ml _ gv gs => replace shop good mv ml gv gs⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
