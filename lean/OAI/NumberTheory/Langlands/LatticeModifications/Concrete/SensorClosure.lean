module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Sensor
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.SensorProof
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TrimClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure

/-!
# Packet entry recovery (closure)
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Set _root_.CategoryTheory AG Space

open Wall Lightbox
open scoped AG.Concrete

theorem lightbox_sensor (R : Roster) : Sensor R := by
  have := chowField R.k R.p
  exact sensor R

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
