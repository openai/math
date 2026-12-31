module

public import OAI.NumberTheory.Langlands.AG.API

/-! Glue request for Portrait radius windows. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait

open AG Space _root_.CategoryTheory

def Glue : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharP k p]
    [PerfectRing k p]
    {X : Space k}, QcSepScheme X → UniversallyClosed X.toPt → Charted X →
    ∀ (L : QC.Line X),
      (∀ Z ∈ irreducibleComponents X.Pt, Ample (L.pull (X.red Z).ι)) →
        Ample L

end OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait
