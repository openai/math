module

public import OAI.NumberTheory.Langlands.RankUL
public import OAI.NumberTheory.Langlands.PacketArray
import OAI.NumberTheory.Langlands.RankUL.ULOps

@[expose] public section

namespace OAI.NumberTheory.Langlands.RankUL

open ArithmeticIntersections.Packet

variable {I : Type*} {U : UFrame I} {S : I → RawPP Mat}
  {L : ∀ i, (S i).Length ℝ} {T : RankPP Mat ℝ}
  (Q : RankUL U L T) {a b : Mat}

@[simp] theorem cls_cols (b : Mat) (p : ∀ i, (S i).pred a) :
    Q.cls (fun i => (S i).cols b (p i)) =
      T.cols b (Q.cls p) := by
  simp [RawPP.cols, cls_finset_inf]

@[simp] theorem cls_rows (a : Mat) (q : ∀ i, (S i).pred b) :
    Q.cls (fun i => (S i).rows a (q i)) =
      T.rows a (Q.cls q) := by
  simp [RawPP.rows, cls_finset_inf]

@[simp] theorem cls_rect (p : ∀ i, (S i).pred a) (q : ∀ i, (S i).pred b) :
    Q.cls (fun i => (S i).rect (p i) (q i)) =
      T.rect (Q.cls p) (Q.cls q) := by
  simp [RawPP.rect]

@[simp] theorem cls_corect (p : ∀ i, (S i).pred a) (q : ∀ i, (S i).pred b) :
    Q.cls (fun i => (S i).corect (p i) (q i)) =
      T.corect (Q.cls p) (Q.cls q) := by
  simp [RawPP.corect]

end OAI.NumberTheory.Langlands.RankUL
