module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Clip
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.ClipProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.SensorClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TrimClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure

/-!
# Packed center compatibility (closure)
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Set _root_.CategoryTheory AG Space

open Wall Lightbox
open scoped AG.Concrete

theorem lightbox_clip {R : Roster} {S : Shape R} (c : S.Center) :
    ∃ _ : Good (pt R.k), Clip c := by
  have := chowField R.k R.p
  have := lightbox_sensor R
  exact ⟨inferInstance, clip c⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
