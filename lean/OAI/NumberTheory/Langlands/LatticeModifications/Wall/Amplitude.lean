module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Element
public import OAI.NumberTheory.Langlands.AG.GD.Stellar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
    {Y : Special O} {A B C : R.Alg}


/-- Radius sufficient up to J translates. -/
def Shape.Eclipses (S : Shape R) (a : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [Algebra R.k K] [IsAlgClosed K]
    [PerfectRing (CommAlgCat.of R.k K) R.p] (b : Badge S (CommAlgCat.of R.k K)),
    ∃ j : R.JAll, S.PoleBound (j • b).pole a

namespace Reading
variable (r : Reading D O) (s : Y.gd.Pixel)

/-- Weak test of "ample on compact pieces". Used on the rational
representative of the ray. -/
def PieceAmple (L : EPicR s.gd) : Prop :=
  ∃ a, S.Eclipses a ∧ Dense {d | (r.piece s a d).gd.Stellar (EPicR.pull (r.sliceMap s a d) L)}

def PieceGenerated (L : EPicR s.gd) : Prop :=
  ∃ a, S.Eclipses a ∧ Dense {d | (r.piece s a d).gd.Radiant (EPicR.pull (r.sliceMap s a d) L)}

lemma PieceAmple.generated {s : Y.gd.Pixel} {L : EPicR s.gd} {r : Reading D O}
    (h : r.PieceAmple s L) : r.PieceGenerated s L := by
  obtain ⟨a,ha,g⟩ := h
  exact ⟨a,ha,g.mono (fun _ h => h.radiant)⟩

end Reading

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
