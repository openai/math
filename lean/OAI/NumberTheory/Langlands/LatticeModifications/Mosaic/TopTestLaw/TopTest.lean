module

public import OAI.NumberTheory.Langlands.LatticeModifications.TileOrientation
public import OAI.NumberTheory.Langlands.AG.Integrate

/-!
# Top-degree test on tile fibers

API law. Companion to MossLaw (proof in SilkProof).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

open CategoryTheory AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) [BM (Space k)] [Biv (Space k)] [TileOrientation p k n E]

class TopTestLaw : Prop where
  top_test {w : List (Step n E)} (a : Mosaic w)
    {X : Space k} {x : X ⟶ a.tile p k} {z : pt k ⟶ latSpace p k n E}
    (P : IsPullback x (toPt X) (a.tileBase p k) z)
    (u : A X) (h : u.HasDegree (a.dim : ℤ))
    (hz : ((a.tileOrient p k).base P).integral u = 0) : u = 0


end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
