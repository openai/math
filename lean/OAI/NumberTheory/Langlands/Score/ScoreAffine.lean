module

public import OAI.NumberTheory.Langlands.Score.Score

/-!
# Levels of affine transforms
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Score

variable {L : Type*} [CompleteLattice L] (F : Score L)

theorem ge_map_eq_of_inverse {φ ψ : ℝ → ℝ}
    (hφ : Monotone φ)
    (h : ∀ s t, s < φ t ↔ ψ s < t)
    (h' : ∀ s t, φ t < s ↔ t < ψ s) (a : ℝ) :
    (F.map φ hφ).ge a = F.ge (ψ a) := by
  have hgt (s) : (F.map φ hφ).gt s = F.gt (ψ s) := by
    simp only [gt_map, h]; rfl
  have inv (t) : ψ (φ t) = t :=
    le_antisymm (not_lt.mp <| by rw [← h']; exact lt_irrefl _)
      (not_lt.mp <| by rw [← h]; exact lt_irrefl _)
  have hinv (s) : φ (ψ s) = s :=
    le_antisymm (not_lt.mp <| by rw [h]; exact lt_irrefl _)
      (not_lt.mp <| by rw [h']; exact lt_irrefl _)
  calc
    _ = ⨅ s < a, (F.map φ hφ).gt s := ge_eq_iInf_gt ..
    _ = ⨅ s < a, F.gt (ψ s) := by simp only [hgt]
    _ = ⨅ t < ψ a, F.gt t := by
      refine le_antisymm (le_iInf₂ fun t ht => ?_) (le_iInf₂ fun s hs => ?_)
      · refine iInf₂_le_of_le (φ t) ((h' a t).mpr ht) ?_
        rw [inv]
      · exact iInf₂_le (ψ s) ((h s (ψ a)).mp (by rwa [hinv]))
    _ = _ := (ge_eq_iInf_gt ..).symm

@[simp] theorem ge_addConst (a t : ℝ) :
    (F.addConst a).ge t = F.ge (t - a) :=
  F.ge_map_eq_of_inverse (ψ := (· - a)) _ (fun _ _ => sub_lt_iff_lt_add.symm)
    (fun _ _ => lt_sub_iff_add_lt.symm) t

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem gt_addConst (a t : ℝ) :
    (F.addConst a).gt t = F.gt (t - a) := by
  simp only [addConst, gt_map, ← sub_lt_iff_lt_add]
  rfl

theorem ge_scale {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (F.scale a).ge t = F.ge (t / a) :=
  F.ge_map_eq_of_inverse (ψ := (· / a)) _
    (fun s v => by rw [div_lt_iff₀' ha, max_eq_left ha.le])
    (fun s v => by rw [lt_div_iff₀' ha, max_eq_left ha.le]) t

theorem gt_scale {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (F.scale a).gt t = F.gt (t / a) := by
  simp only [scale, gt_map, max_eq_left ha.le, ← div_lt_iff₀' ha]
  rfl

theorem scale_neg_or_zero {a : ℝ} (ha : a ≤ 0) :
    F.scale a = 0 := by
  ext t
  simp only [scale, zero_def, ge_constant, map]
  change (⨅ s < t, ⨆ u, ⨆ (_ : s < max a 0 * u), F.ge u) = _
  simp only [max_eq_right ha, zero_mul]
  split
  next h =>
    apply top_unique
    exact le_iInf₂ fun s hs => by simp [hs.trans_le h]
  next h =>
    apply bot_unique
    exact iInf₂_le_of_le 0 (not_le.mp h) (by simp)

end OAI.NumberTheory.Langlands.Score
