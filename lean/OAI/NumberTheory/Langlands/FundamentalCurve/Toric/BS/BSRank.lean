module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSCall
import OAI.NumberTheory.Langlands.Score.D1Add
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Rank metric on bounded scores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}

namespace BS

lemma mean_strictMono : StrictMono (mean (A := A)) := by
  intro F G h
  by_contra! e
  have : G.s.mean ≤ F.s.mean := (div_le_div_iff_of_pos_right A.rk_pos).mp e
  exact h.ne <| ext (Score.eq_of_le_of_mean_ge F.l1 G.l1 h.le this)

instance : Ranked (BS A) := ⟨mean, mean_strictMono, mean_modular⟩

variable (F G H : BS A)

lemma gap_call (t : ℝ) : gap G (F.addConst t) = F.call G t := by
  rw [gap_eq, sup_comm]; rfl

lemma gap_call_zero : gap G F = F.call G 0 := by rw [← gap_call, addConst_zero]

lemma d₁_call : F.d₁ G = F.call G 0 + G.call F 0 := by
  unfold call
  rw [addConst_zero, addConst_zero, sup_comm G]
  unfold d₁ Score.nd1 mean Score.nmean
  rw [Score.d1_via_sup_mean F.l1 G.l1, add_div, sub_div, sub_div]
  rfl

lemma d₁_eq : F.d₁ G = rdist F G := by
  rw [d₁_call, ← gap_call_zero, ← gap_call_zero, add_comm]; rfl

lemma d₁_of_le {F G : BS A} (h : F ≤ G) :
    F.d₁ G = G.mean - F.mean := by rw [d₁_eq]; exact rdist_of_le h

lemma d₁_sup : (F ⊔ H).d₁ (G ⊔ H) ≤ F.d₁ G := by
  rw [d₁_eq, d₁_eq]
  simpa using (le_add_of_nonneg_right (rdist_nonneg ..)).trans (rdist_sup_add_rdist_inf F H G H)

lemma d₁_inf : (F ⊓ H).d₁ (G ⊓ H) ≤ F.d₁ G := by
  rw [d₁_eq, d₁_eq]
  simpa using (le_add_of_nonneg_left (rdist_nonneg ..)).trans (rdist_sup_add_rdist_inf F H G H)

lemma call_le_d₁ : F.call G 0 ≤ F.d₁ G := by
  rw [d₁_call]; exact le_add_of_nonneg_right (call_nonneg ..)

lemma d₁_mix (K : BS A) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (F.mix G t).d₁ (H.mix K t) ≤ (1-t)*F.d₁ H + t*G.d₁ K := by
  rw [d₁_call, d₁_call, d₁_call]
  linarith [call_mix F G H K ht 0, call_mix H K F G ht 0]

end BS
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
