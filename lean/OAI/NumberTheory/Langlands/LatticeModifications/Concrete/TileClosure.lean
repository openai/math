module

public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileConcrete
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
import OAI.NumberTheory.Langlands.LatticeModifications.TileOrientation.Canonical
import OAI.NumberTheory.Langlands.LatticeModifications.PanelCanonical
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Grass.Closure

/-!
# Closure: tile orientation
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG
open scoped AG.Concrete

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) [Finite E]

@[scoped instance 100]
theorem threadLaws [Grass.API] : ThreadLaws p k n E := by
  have := chowField k p
  exact threadLaws_if p k n E (TileOrientation.canonical ..)
    (TileOrientation.threadLaws p k n E)

@[scoped instance 100]
theorem tileOrientationLaws : TileOrientationLaws p k n E := by
  have := chowField k p
  let := chain.canonical p k n E
  have : PanelNormalization p k n E := chain.canonical_normalized p k n E
  have := chain.chainLaws p k n E
  exact TileOrientation.laws p k n E


end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
