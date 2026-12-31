module

public import OAI.NumberTheory.Langlands.LatticeModifications.ThreadLaws

/-!
# Choice of tile orientation

Given Chow and orientation data (not assuming laws), fix a tile
orientation. Satisfies laws for the concrete Chow theory in our
field range (to be shown in closure). For closures / signatures
involving the choice; normal development uses abstract classes.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG

namespace Concrete
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type)
  [ChowBM k] [Biv (Space k)] [Orientation k]

def tileWorks (t : TileOrientation p k n E) : Prop :=
  letI := t
  ∀ [Finite E] [Grass.API], ThreadLaws p k n E

opaque tileKit :
    { t : TileOrientation p k n E // (∃ t₀, tileWorks p k n E t₀) → tileWorks p k n E t } :=
  letI : Nonempty (TileOrientation p k n E) := ⟨⟨fun _ => 0⟩⟩
  ⟨Classical.epsilon (tileWorks p k n E),fun h => Classical.epsilon_spec h⟩

scoped instance (priority := 100) tileOrientation : TileOrientation p k n E :=
  (tileKit p k n E).1

theorem threadLaws_if [Finite E] [Grass.API] (t : TileOrientation p k n E)
    (h : letI := t; ThreadLaws p k n E) :
    letI := tileOrientation p k n E
    ThreadLaws p k n E :=
  (tileKit p k n E).property ⟨t,h⟩

end Concrete

end OAI.NumberTheory.Langlands.LatticeModifications
