module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Strand

/-!
# API: orientation-preserving combs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory
variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

class JointRawLaw (S : Shape R) : Prop where
  oriented {l : ℕ} [NeZero l] (x : S.atlas l (baseAlg R.k)) (c : Comb x)
    (P : Set (S.atlas l (baseAlg R.k))) (h : c.Sound P)
    (eq : (S.strand l).thenAs (flatOp c.inc) (Subsingleton.elim .. : _ = toPt c.X) =
      (S.strand l).thenAs (flatOp c.jointRaw) (Subsingleton.elim ..)) :
    c.Oriented

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
