module

public import OAI.NumberTheory.Langlands.BiproductWidth
public import OAI.NumberTheory.Langlands.Normalized
import OAI.NumberTheory.Langlands.Score.WidthSupport
import OAI.NumberTheory.Langlands.IsoA.MapNorm
import OAI.NumberTheory.Langlands.Score.OverlapCost

/-! Displacement and the direct-of-head operator. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]

namespace Score

variable {S : Type*} [Finite S] {X : S → C}

/-- Read the heads and join them back up. -/
def reread (F : Score (Sb (bipro X))) (o : LinearOrder S) : Score (Sb (bipro X)) :=
  direct (F.head o)

variable {F G : Score (Sb (bipro X))}

lemma L2.reread (hf : F.L2) (o : LinearOrder S) : (F.reread o).L2 :=
  (l2_direct _).mpr (hf.head o)

lemma d2_reread_le (hf : F.L2) (hg : G.L2) (o : LinearOrder S) :
    (F.reread o).d2 (G.reread o) ≤ F.d2 G := by
  let := Fintype.ofFinite S
  exact le_of_sq_le_sq ((d2_direct_sq (hf.head o) (hg.head o)).le.trans
    (sum_d2_head_sq_le hf hg o)) (Real.sqrt_nonneg _)

lemma nd2_reread_le (hf : F.L2) (hg : G.L2) (o : LinearOrder S) :
    (F.reread o).nd2 (G.reread o) ≤ F.nd2 G :=
  div_le_div_of_nonneg_right (d2_reread_le hf hg o) (Real.sqrt_nonneg _)

end Score

namespace IsoA

variable {X : C} {F : Score (Sb X)}

/-- Squared-cost triangle for commuting isomorphisms where reversing
the second cannot decrease diagonal displacement. -/
lemma nd2_trans_sq (hf : F.L2) (a b : IsoA X X)
    (hc : a.trans b = b.trans a)
    (hge : F.nd2 ((a.trans b).score F) ≤ F.nd2 ((a.trans b.symm).score F)) :
    F.nd2 ((a.trans b).score F) ^ 2 ≤
      F.nd2 (a.score F) ^ 2 + F.nd2 (b.score F) ^ 2 := by
  have hi (i : IsoA X X) : (i.score F).L2 := (i.l2_score_iff F).mpr hf
  have h₁ : (a.score F).nd2 ((a.trans b).score F) = F.nd2 (b.score F) := by
    rw [hc, trans_score, nd2_score]
  have h₂ : ((a.trans b).score F).nd2 (b.score F) = F.nd2 (a.score F) := by
    rw [trans_score, nd2_score, Score.nd2_comm]
  have hd := Score.nd2_squared_diagonals hf (hi a) (hi (a.trans b)) (hi b)
  rw [h₁, h₂, Score.nd2_comm (b.score F) F] at hd
  rw [trans_score a F b.symm, ← b.nd2_score F (b.symm.score _), score_symm_score,
    Score.nd2_comm (b.score F)] at hge
  linear_combination hd / 2 + (pow_le_pow_left₀ (Score.nd2_nonneg ..) hge 2) / 2

end IsoA
end OAI.NumberTheory.Langlands
