module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Gross
public import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Cauchy estimates for normalized earnings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {X Y F G : Score L}

lemma pair_quad (hx : X.L2) (hy : Y.L2) (hf : F.L2) (hg : G.L2) :
    |X.npair F - X.npair G - Y.npair F + Y.npair G| ≤ X.nd2 Y * F.nd2 G := by
  have h := pairing_quadrilateral (⟨_,hx⟩ : Score2 L) ⟨_,hy⟩ ⟨_,hf⟩ ⟨_,hg⟩
  simp only [Score2.pairing_eq,Score2.dist_eq] at h
  unfold Score.npair Score.nd2
  rw [← sub_div, ← sub_div, ← add_div, abs_div, abs_of_nonneg (rk_nonneg _),
    div_mul_div_comm, Real.mul_self_sqrt (rk_nonneg _)]
  exact div_le_div_of_nonneg_right h (rk_nonneg _)

lemma pair_sub (hx : X.L2) (hy : Y.L2) (hf : F.L2) :
    |X.npair F - Y.npair F| ≤ X.nd2 Y * F.nd2 0 := by
  simpa [Score.npair] using pair_quad hx hy hf Score.bounded_zero.l2

lemma pair_le (hx : X.L2) (hf : F.L2) :
    X.npair F ≤ X.nd2 0 * F.nd2 0 := by
  simpa [Score.npair] using (abs_le.mp (pair_sub hx Score.bounded_zero.l2 hf)).2

lemma nmean_sub (hx : X.L2) (hy : Y.L2) :
    |X.nmean - Y.nmean| ≤ X.nd2 Y := by
  let F := (Score.constant 1 : Score L)
  have e : F.nd2 0 ^ 2 ≤ 1 := by
    rw [Score.nd2_zero_sq]
    simpa [F,Score.npair] using div_self_le_one (rk (⊤ : L))
  have k : F.nd2 0 ≤ 1 := by nlinarith only [e]
  have p := (pair_sub hx hy (Score.bounded_constant 1).l2).trans
    (mul_le_of_le_one_right (X.nd2_nonneg _) k)
  simpa [Score.nmean,Score.npair] using p

lemma nmean_le (hx : X.L2) : |X.nmean| ≤ X.nd2 0 := by
  simpa [Score.nmean] using nmean_sub hx Score.bounded_zero.l2

lemma earn_sub_le (d g : L → ℝ) (hx : X.L2) (hy : Y.L2) (hf : F.L2) (hg : G.L2) :
    earn d F X - earn g F Y ≤ earn d G X - earn g G Y + X.nd2 Y * F.nd2 G := by
  unfold earn
  linarith only [(abs_le.mp (pair_quad hx hy hf hg)).2, Score.nd2_sq hx hf,
    Score.nd2_sq hy hf, Score.nd2_sq hx hg, Score.nd2_sq hy hg]

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
