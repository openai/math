module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedWheel
public import OAI.NumberTheory.Langlands.LatticeModifications.PushPD
public import OAI.NumberTheory.Langlands.LatticeModifications.BoundedAction
public import OAI.NumberTheory.Langlands.LatticeModifications.Transpose
public import OAI.NumberTheory.Langlands.AG.BlowupDefect

/-! # Sweeping an operation through a gear -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space uGear Corr

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) [Finite E]
  [ChowBM k] [Biv (Space k)]
  [JetOrientation p k n E] [ChainOrientation p k n E] [MarkerOrientation p k n E]

class MarkerSweepLaw : Prop where
  sweep {σ : E ≃ E} {A u v B : List (Step n E)} {a t l : ℕ}
      (r : MarkRange (A ++ (u ++ B)) a t l)
      (r' : MarkRange (A ++ (v ++ B)) a t l)
      (c : Corr p k u v) (x : Op (bounded p k σ (A ++ (v ++ B)) a).toPt) :
    bounded.pd t l (bounded.act (transpose (left A (right B c))) x) =
      (Op.base c (core_isPullback ..)).cutPush (rim_pb ..)
        ((bounded.pd t l x).base (spoke_pb p k σ r r'))

end OAI.NumberTheory.Langlands.LatticeModifications
