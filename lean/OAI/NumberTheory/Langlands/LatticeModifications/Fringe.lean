module

public import OAI.NumberTheory.Langlands.LatticeModifications.Order
public import OAI.NumberTheory.Langlands.LatticeModifications.LatStandard
public import OAI.NumberTheory.Langlands.AG.ChartedDefs

/-! # Perfected projectivity of bounded lattice pieces -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
    (n : ℕ)

/-- Closed ball around standard, one factor. -/
def lat.fringe (a : ℕ) : Subsp (lat p k n) where
  mem x := Within a x (lat.std ..)
  map φ _ h := by simpa only [lat.map_std] using h.map (lat.shrinkHom_map φ)

class FringeLaw : Prop where
  pqp (a : ℕ) : PerfectQP (lat.fringe p k n a).space
  uc (a : ℕ) : UniversallyClosed (lat.fringe p k n a).space.toPt

end OAI.NumberTheory.Langlands.LatticeModifications
