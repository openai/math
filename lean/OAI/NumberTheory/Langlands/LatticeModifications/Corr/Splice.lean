module

public import OAI.NumberTheory.Langlands.LatticeModifications.Transpose

/-! # Concatenation of pairs -/

@[expose] public section
noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Corr
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type}
    (u v r s : List (Step n E))

def splice :
    pb (pair.fst p k r s ≫ chain.src ..) (pair.fst p k u v ≫ chain.tgt ..) ⟶
      pair p k (u ++ r) (v ++ s) :=
  pair.lift
    (chain.append (pb.snd .. ≫ pair.fst ..) (pb.fst .. ≫ pair.fst ..)
      (by rw [Category.assoc, Category.assoc, pb.condition]))
    (chain.append (pb.snd .. ≫ pair.snd ..) (pb.fst .. ≫ pair.snd ..)
      (by rw [Category.assoc, ← pair.condition_tgt,
          Category.assoc, ← pair.condition_src, pb.condition]))
    (by simp [pair.condition_src])
    (by simp [pair.condition_tgt])

variable (n E) [BM (Space k)] [Biv (Space k)] [ChainOrientation p k n E]

structure SpliceRule : Prop where
  outer_proper (u v w : List (Step n E)) : BProper (outer (n := n) (E := E) p k u v w)
  splice_proper (u v r s : List (Step n E)) : BProper (splice (n := n) (E := E) p k u v r s)
  compose {u v w : List (Step n E)} (α : Corr p k u v) (β : Corr p k v w) :
    rel (thenCorr α β) = Op.bind (pair.snd ..) (outer ..) rfl (rel α) β
  concat {u v r s : List (Step n E)} (α : Corr p k u v) (β : Corr p k r s) :
    rel (tensor α β) =
      Op.bind (pair.fst .. ≫ chain.tgt ..) (splice ..) rfl (rel α) (rel β)

end OAI.NumberTheory.Langlands.LatticeModifications.Corr
