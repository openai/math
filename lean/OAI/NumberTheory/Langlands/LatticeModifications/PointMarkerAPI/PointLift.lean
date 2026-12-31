module

public import OAI.NumberTheory.Langlands.LatticeModifications.BranchGeometry
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Lifting markers at geometric points -/

@[expose] public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space uBranch

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
  [PerfectRing k p] (n : ℕ) (E : Type)

class PointMarkerAPI : Prop where
  lift_full {K : Type} [Field K] [Algebra k K] [IsAlgClosed K] {σ : Equiv.Perm E}
      {w : List (Step n E)} {a : ℕ} {t l : ℕ∞}
      (r : MarkRange w a t l)
      (d : uBranch p k σ w t l (CommAlgCat.of k K))
      (hd : (marked.piece p k σ w a).mem ((result ..).app d)) :
    ∃ y, (lower p k σ w le_top le_top).app y = d
  basic_iff {K : Type} [Field K] [Algebra k K] [IsAlgClosed K] {σ : Equiv.Perm E}
      {w : List (Step n E)} {a : ℕ} {t l : ℕ∞}
      (r : MarkRange w a t l) (b : BasicBound p k σ w a)
      (x : uAtlas p k σ w l (CommAlgCat.of k K)) (q) :
    point x q ∈ uAtlas.basic p k σ w l ↔ ∃ d, (pieceProject p k σ w a t l).app d = x

end OAI.NumberTheory.Langlands.LatticeModifications
