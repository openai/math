module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fuse
import OAI.NumberTheory.Langlands.LatticeModifications.Fusion.Capstone

/-! Fuse principle for shallow deformations. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

open Wall

theorem fuse : Crown.Fuse := by
  exact Fusion.fuse

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
