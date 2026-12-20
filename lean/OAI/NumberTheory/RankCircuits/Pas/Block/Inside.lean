module
public import OAI.NumberTheory.RankCircuits.Pas.Block.Bundle
public import OAI.NumberTheory.RankCircuits.Pas.Board.Matrix
public import OAI.NumberTheory.RankCircuits.Square.Fields

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.NF
open Pas NSA

variable (k : NF) {S I : Obj.{0}}

@[internal] def bundle (A : S ⟶ᵢ k.mat I I) :
    k.mat (S ×ᵢ I) (S ×ᵢ I) := ★(Pas.bundle A)

variable (I)

@[internal] def strand (P : k.mat S S) : k.mat (S ×ᵢ I) (S ×ᵢ I) :=
  ★(Pas.strand I P)

/-- Spectator integer strand. -/
@[internal] def hawser (P : zMat S) : k.mat (S ×ᵢ I) (S ×ᵢ I) :=
  k.strand I ★(icast _ P)


lemma strand_add (P Q : k.mat S S) :
    k.strand I (P+Q) = k.strand I P + k.strand I Q := by
  standardize
  exact Pas.strand_add ..

lemma hawser_add (P Q : zMat S) :
    k.hawser I (P+Q) = k.hawser I P + k.hawser I Q := by
  standardize
  rw [← Pas.strand_add]; congr 1; ext; simp [icast_apply]

lemma strand_one : k.strand I (1:k.mat S S) = 1 := by
  standardize
  classical
  convert Pas.strand_one I (S:=S)

lemma hawser_one [HIdx S] : k.hawser I (1:zMat S) = 1 := by
  standardize
  rw [icast_one]
  classical
  convert Pas.strand_one I (S:=S) (R:=k.K)

lemma strand_mul [HFinite S] [i:HFinite I] (P Q : k.mat S S) :
    k.strand I (P*Q) = k.strand I P * k.strand I Q := by
  standardize with i
  let := Fintype.ofFinite I
  let := Fintype.ofFinite S
  convert Pas.strand_mul I P Q


lemma hawser_mul [HIdx S] [HFinite I] (P Q : zMat S) :
    k.hawser I (P*Q) = k.hawser I P * k.hawser I Q := by
  rw [hawser,hawser,hawser, ← strand_mul]
  congr 1
  standardize
  convert icast_mul ..

lemma hawser_ok (P : zMat S) : OK (k.hawser I P) := by
  standardize
  exact integral_strand _ (integral_icast _ _)

lemma hawser_ht [s : HFinite S] [i : HFinite I] (P : zMat S) :
    ht (k.hawser I P) ≤ zHt P := by
  standardize with s i
  let := Fintype.ofFinite S
  exact (rowHt_strand ..).trans_eq (icast_zHeight ..)

lemma hawser_slide [s : HFinite S] [i : HFinite I]
    (P : zMat S) (A B : S ⟶ᵢ k.mat I I)
    (h : ∀ i j, P i j ≠ 0 → A j = B i) :
    k.hawser I P * k.bundle A = k.bundle B * k.hawser I P := by
  standardize with h s i
  let := Fintype.ofFinite I
  let := Fintype.ofFinite S
  convert strand_slide (icast _ P) A B ?_
  intro x y he; apply h; contrapose! he; simp [icast_apply,he]


end OAI.NumberTheory.RankCircuits.Square.NF
