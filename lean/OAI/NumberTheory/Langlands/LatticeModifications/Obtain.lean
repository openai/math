module

public import OAI.NumberTheory.Langlands.LatticeModifications.PushPD
public import OAI.NumberTheory.Langlands.AG.QC.Sec
public import OAI.NumberTheory.Langlands.AG.Orientation

/-!
# Obtaining classes supported where endpoints agree
-/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space uBranch

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) [ChowBM k] [Biv (Space k)] [Orientation k]
  [JetOrientation p k n E] [ChainOrientation p k n E] [MarkerOrientation p k n E]

class Obtain : Prop where
  line (σ : Equiv.Perm E) {w : List (Step n E)} (d : QC.Line (chain p k w)) (s : d.sheaf.Sec)
    (h : ∀ {R : CommAlgCat.{0} k} [PerfectRing R p] (x : chain p k w R),
       s.eval x = 0 → x.src = x.tgt)
    {a t l : ℕ} (r : MarkRange w a t l) :
    ∃ x : Op (bounded p k σ w a).toPt, x.HasDegree (1 - wordDim w) ∧
      (bounded.pd t l x).post (pieceProject ..) (Category.comp_id _) =
        A.pull (returnLeg.path ..) (c1 d)

end OAI.NumberTheory.Langlands.LatticeModifications
