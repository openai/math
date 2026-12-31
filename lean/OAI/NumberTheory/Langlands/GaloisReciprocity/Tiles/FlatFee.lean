module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
public import OAI.NumberTheory.Langlands.ScoreClip
import OAI.NumberTheory.Langlands.LovaszConcave
import OAI.NumberTheory.Langlands.Degree.HNAlgebra

/-!
Fees with total zero. Subadditivity and clipping on all flags.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

variable {S : Static} {X : Screen S} {A : Alphabet} {p : Fee X}

lemma neutral_degree (h : p.total = 0) (A : Alphabet) : (p.degree A).Neutral :=
  ⟨p.nonpos, by rw [← Degree.coe_total,p.total_degree,h,neg_zero,EReal.coe_zero]⟩

lemma neutral_fee_add (h : p.total = 0) (x y : X.Flag A) :
    p.pay (x+y) ≤ p.pay x + p.pay y := by
  have n := neutral_degree h A
  have nt (x : X.Flag A) : (p.degree A).lovasz x ≠ ⊤ :=
    ((n.lovasz_nonpos x).trans_lt (by simp)).ne
  unfold Fee.pay
  rw [← sub_eq_add_neg, ← EReal.neg_add, EReal.neg_le_neg_iff]
  · refine Degree.lovasz_superadd_l2 _ ?_ x.l2 y.l2
    rw [n.hn_eq_zero]; exact Score.bounded_zero.l2
  · exact Or.inr (nt _)
  · exact Or.inl (nt _)

lemma neutral_fee_play (h : p.total = 0) (x : X.Flag A) (y : S.Flag A) :
    p.pay (x + X.play y) ≤ p.pay x :=
  (neutral_fee_add h _ _).trans_eq (by simp [h])

private lemma truncate (h : p.total = 0) (x : X.Flag A) (c : ℝ) :
    p.pay (x ⊓ Score2.constant c) ≤ p.pay x ∧
    p.pay (x ⊔ Score2.constant c) ≤ p.pay x := by
  have n := neutral_degree h A
  have g := n.supermodular_lovasz x (Score.constant c)
  rw [Degree.lovasz_constant, p.total_degree,h,neg_zero,mul_zero,EReal.coe_zero,add_zero] at g
  exact ⟨EReal.neg_le_neg_iff.mpr (g.trans <|
      (add_le_add (n.lovasz_nonpos _) le_rfl).trans_eq (zero_add _)),
    EReal.neg_le_neg_iff.mpr (g.trans <|
      (add_le_add le_rfl (n.lovasz_nonpos _)).trans_eq (add_zero _))⟩

lemma neutral_fee_clip (h : p.total = 0) (x : X.Flag A) (a b : ℝ) :
    p.pay (x.clip a b) ≤ p.pay x :=
  (truncate h _ a).2.trans (truncate h x b).1

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
