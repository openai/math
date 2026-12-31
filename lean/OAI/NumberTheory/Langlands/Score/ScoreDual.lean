module

public import OAI.NumberTheory.Langlands.ScoreLaw
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# Dual scores

Reverse each cut in the opposite lattice and negate scores; note
the swap of closed/open level conventions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Score

open OrderDual MeasureTheory Set

variable {L : Type*} [CompleteLattice L] (F G : Score L)

def dual : Score Lᵒᵈ where
  ge t := toDual (F.gt (-t))
  ge_eq t := by
    change F.gt (-t) = ⨆ s, ⨆ (_ : s < t), F.gt (-s)
    refine le_antisymm ?_ (iSup₂_le fun s h => F.gt_antitone (neg_le_neg h.le))
    rw [F.gt_eq]
    refine iSup₂_le fun u hu => ?_
    exact le_iSup₂_of_le (-u) (by simpa using neg_lt_neg hu) (by simp)
  iSup_ge_eq_top := by
    change (⨅ t, F.gt (-t)) = ⊥
    rw [neg_surjective.iInf_comp, iInf_gt_eq_bot]
  iInf_ge_eq_bot := by
    change (⨆ t, F.gt (-t)) = ⊤
    rw [neg_surjective.iSup_comp, iSup_gt_eq_top]

@[simp] theorem ge_dual (t : ℝ) : F.dual.ge t = toDual (F.gt (-t)) := rfl

@[simp] theorem gt_dual (t : ℝ) : F.dual.gt t = toDual (F.ge (-t)) := by
  change (⨅ s, ⨅ (_ : t < s), F.gt (-s)) = F.ge (-t)
  refine le_antisymm ?_ (le_iInf₂ fun s h => F.ge_le_gt (neg_lt_neg h))
  rw [F.ge_eq_iInf_gt]
  exact le_iInf₂ fun u hu => iInf₂_le_of_le (-u) (by simpa using neg_lt_neg hu) (by simp)

theorem dual_dual : F.dual.dual = F := by
  apply Score.ext
  funext t
  rw [ge_dual, gt_dual, neg_neg]
  rfl

@[simp] theorem dual_le_dual : F.dual ≤ G.dual ↔ G ≤ F := by
  rw [le_def, le_iff_gt (F := G)]
  constructor
  · intro h t
    specialize h (-t)
    rw [ge_dual, ge_dual, neg_neg] at h
    exact h
  · exact fun h t => h (-t)

@[simp] theorem dual_constant (a : ℝ) :
    (constant a : Score L).dual = constant (-a) := by
  apply Score.ext
  funext t
  rw [ge_dual, gt_constant, ge_constant]
  rcases le_or_gt t (-a) with h|h
  · have : a ≤ -t := by simpa using neg_le_neg h
    rw [ite_eq_right (not_lt.mpr this), ite_eq_left h, toDual_bot]
  · have : -t < a := by simpa using neg_lt_neg h
    rw [ite_eq_left this, ite_eq_right h.not_ge, toDual_top]

theorem InRange.dual {F : Score L} {a b : ℝ} (h : F.InRange a b) :
    F.dual.InRange (-b) (-a) := by
  simpa [InRange, ← dual_constant] using And.intro h.2 h.1

variable [Ranked L] [CutOK L]

theorem pairLaw_dual :
    F.dual.pairLaw G.dual = (F.pairLaw G).map Neg.neg := by
  refine pairLaw_unique _ _ ⟨inferInstance, fun s t => ?_⟩
  let a : Set (ℝ × ℝ) := {p | -s < p.1}
  let b : Set (ℝ × ℝ) := {p | -t < p.2}
  have ha : UpperEvent a := (F.realizes_fst G).event_gt (-s)
  have hb : UpperEvent b := (F.realizes_snd G).event_gt (-t)
  have ua : (F.pairGrid G).cut a = F.gt (-s) := (F.realizes_fst G).cut_gt _
  have ub : (F.pairGrid G).cut b = G.gt (-t) := (F.realizes_snd G).cut_gt _
  have e (x y : ℝ) : x ≤ -y ↔ y ≤ -x := by
    constructor <;> intro h <;> simpa using neg_le_neg h
  have pre : Neg.neg ⁻¹' (Ici s ×ˢ Ici t) = (a ∪ b)ᶜ := by
    ext p
    simp only [a, b, mem_preimage, mem_prod, mem_Ici, Prod.fst_neg, Prod.snd_neg,
      mem_compl_iff, mem_union, mem_ofPred, not_or, not_lt]
    rw [e, e t]
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    pre, measureReal_compl (ha.union hb).meas, pairLaw_real_univ, ← law_pairGrid,
    ← Grid.rk_cut _ (ha.union hb), Grid.cut_union _ ha hb, ua, ub,
    ge_dual, ge_dual, ← toDual_sup, rk_toDual, Ranked.dualOffset_eq, rk_bot, zero_add]

@[simp] theorem pair_dual : F.dual.pair G.dual = F.pair G := by
  rw [pair, pair, pairLaw_dual, integral_map (by fun_prop) (by fun_prop)]
  simp

private theorem negs (a b : ℝ) : -a - -b = -(a-b) := by rw [neg_sub_neg, neg_sub]

@[simp] theorem d1_dual : F.dual.d1 G.dual = F.d1 G := by
  rw [d1, d1, pairLaw_dual, integral_map (by fun_prop) (by fun_prop)]
  simp only [Prod.fst_neg, Prod.snd_neg, negs, abs_neg]

@[simp] theorem d2_dual : F.dual.d2 G.dual = F.d2 G := by
  rw [d2, d2, pairLaw_dual, integral_map (by fun_prop) (by fun_prop)]
  simp only [Prod.fst_neg, Prod.snd_neg, negs, neg_sq]

end OAI.NumberTheory.Langlands.Score
