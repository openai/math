module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Move
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductTower

/-!
# Generic embeddings over moves
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} {T : Tower B} {I J K : Type} {x : I} {y : J} {z : K}

variable [B.R.NeutralTensor] [Finite I] [Finite J] [Finite K] {X : B.R.N}

namespace Move

variable (m : Move T x y) (n : Move T y z)

/-- The prescribed effect on generic wire cuts. -/
def emb : (T.prod I).Emb (T.prod J) :=
  (T.reindex m.f).comp (T.act m.shift)

theorem emb_eq (p : (T.prod I).pred X) :
    m.emb p = T.reindex m.f (T.act m.shift p) := rfl

theorem emb_seq (p : (T.prod I).pred X) :
    (m.seq n).emb p = n.emb (m.emb p) := by
  rw [emb_eq, emb_eq, emb_eq, act_reindex]
  unfold seq
  change T.reindex (m.f.trans n.f) (T.act (m.shift * (n.shift ∘ m.f)) p) = _
  rw [reindex_trans]
  simp
  exact (T.action _).act_mul_app _ _ _

@[simp] theorem emb_motion (g : I → T.Z) :
    (motion (x := x) g).emb = T.act g := by
  unfold emb motion
  simp

@[simp] theorem emb_id (p : (T.prod I).pred X) :
    (id (x := x)).emb p = p := by simp [id]

end Move
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
