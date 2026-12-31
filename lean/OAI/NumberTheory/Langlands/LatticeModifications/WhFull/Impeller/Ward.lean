module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Cinder
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Select
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Ladder
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Drive

/-!
Closure: broad word pricing and aggregate payment.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller

theorem sootLaw : SootLaw := by
  exact ⟨send, earn, carry, through⟩

theorem leaseClass : LeaseClass := by
  constructor
  intro I M s p x y P k sq m a b f ha hb hg
  exact carry k.toAdjusted k.full (earn k sq) ha hb hg

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller
