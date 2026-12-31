module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasOrientation
public import OAI.NumberTheory.Langlands.LatticeModifications.LatStandard
public import OAI.NumberTheory.Langlands.AG.FrameMass

/-! Homotopy in the standard fibre -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p]
  [PerfectRing k p] (n : ℕ) (E : Type)
  [BM (Space k)] [Biv (Space k)] [JetOrientation p k n E]

class DropHomotopy : Prop where
  drop (σ : Equiv.Perm E) (w : List (Step n E)) (l : ℕ) :
    FiberHomotopy (latSpace.stdHom ..) (pb.snd ..)
      (returnLeg.orientDrop w l (latSpace.F p k n 1 σ) (𝟙 _))

end OAI.NumberTheory.Langlands.LatticeModifications
