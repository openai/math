module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Moss
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Thread
public import OAI.NumberTheory.Langlands.LatticeModifications.Eye
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.NormalLaws

/-!
# Tile excess recognition and normal formula
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
open _root_.CategoryTheory AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {w : List (Step n E)} (a : Mosaic w)
  [Grass.API]

def frill : QC (a.tile p k) :=
  (QC.pull (a.thread p k)).obj (a.nilradical (latSpace.red p k n))

lemma frill_rank : (a.frill p k).HasRank a.dim :=
  (a.hasRank_nilradical ..).pull _

variable [ChowBM k] [Biv (Space k)] [Orientation k]

/-- On this trial, nilradical Chern classes equal the universal c-polynomials. -/
def WellLit {X : Space k} (f : X ⟶ a.tile p k) : Prop :=
  ∀ j, A.pull f (chern (a.frill p k) j) = a.c (a.tint p k f) j

variable [TileOrientation p k n E] [ChainOrientation p k n E]

variable (n E) in
class LoomFrillLaw : Prop where
  eye_lit {w : List (Step n E)} (a : Mosaic w) (σ : E ≃ E)
    (l : ℕ) (hl : 1 ≤ l) :
      a.WellLit p k (a.iris p k σ l)
  fixed_lit {w : List (Step n E)} (a : Mosaic w)
    {X : Space k} (f : X ⟶ a.tile p k)
    {z : pt k ⟶ latSpace p k n E}
    (h : f ≫ a.tileBase p k = toPt _ ≫ z) :
      a.WellLit p k f
  weft_recognize {w : List (Step n E)} (a : Mosaic w)
    (α : Op (a.tileChain p k)) (h : α.HasDegree a.dim)
    (e : α.base (a.tileChain_self ..) = chern (a.frill p k) a.dim) :
      α = a.weft p k

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
