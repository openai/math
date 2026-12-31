module

public import OAI.NumberTheory.Langlands.RankedInterval
public import OAI.NumberTheory.Langlands.LatticeModifications.Lower

/-!
# Lowers on intervals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


variable {α : Type*} [Lattice α] [Ranked α]
  {a b : α} {h : a ≤ b}

lemma rankIcc_gap (x y : RankIcc h) : gap x y = gap x.val y.val := by
  rw [gap_eq, gap_eq, RankIcc.rk_eq, RankIcc.rk_eq, RankIcc.val_sup, sub_sub_sub_cancel_right]

variable [Lowers α]

instance : Lowers (RankIcc h) where
  lower t x := ⟨lower t x.val ⊔ a, le_sup_right, sup_le ((lower_le ..).trans x.upper) h⟩
  lower_le _ x := sup_le (lower_le ..) x.lower
  lower_sup t x y := by
    apply RankIcc.ext
    change lower t (x.val ⊔ y.val) ⊔ a = (lower t x.val ⊔ a) ⊔ (lower t y.val ⊔ a)
    rw [lower_sup, sup_sup_sup_comm _ a, sup_idem]
  lower_nonpos ht x := RankIcc.ext (by
    change lower _ x.val ⊔ a = x.val
    rw [lower_nonpos ht, sup_eq_left.mpr x.lower])
  lower_add {s t} hs ht x := RankIcc.ext (by
    change lower (s+t) x.val ⊔ a = lower s (lower t x.val ⊔ a) ⊔ a
    rw [lower_add hs ht, lower_sup, sup_assoc, sup_eq_right.mpr (lower_le ..)])
  gap_lower_le t x y := by
    rw [rankIcc_gap, rankIcc_gap]
    refine le_trans ?_ (gap_lower_le t x.val y.val)
    rw [gap_eq]
    simp only
    rw [sup_assoc, sup_eq_right.mpr le_sup_right, ← gap_eq]
    exact gap_anti_right le_sup_left _

lemma rankIcc_lower (x : RankIcc h) (t : ℝ) :
    (lower t x).val = lower t x.val ⊔ a := rfl

lemma rankIcc_clip (x y : RankIcc h) (t : ℝ) :
    clip x y t = clip x.val y.val t := by
  rw [clip, clip, rankIcc_gap, rankIcc_gap, rankIcc_lower, gap_eq (lower t _ ⊔ a), sup_assoc,
    sup_eq_right.mpr y.lower, ← gap_eq]

variable [OrderBot α]

lemma rankIcc_lower_bot (x : RankIcc (bot_le (a := b))) (t : ℝ) :
    (lower t x).val = lower t x.val := by rw [rankIcc_lower, sup_bot_eq]

end OAI.NumberTheory.Langlands.LatticeModifications
