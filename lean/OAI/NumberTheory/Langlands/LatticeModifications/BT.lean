module
public import OAI.NumberTheory.Langlands.LatticeModifications.Lower
public import OAI.NumberTheory.Langlands.BTBasic

/-!
# Lowering by a real shift
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {Λ : Type*} [Lattice Λ] [Ranked Λ]

lemma clip_inf_self [Lowers Λ] (x y : Λ) (s : ℝ) :
    clip x (x ⊓ y) s = clip x y s := by
  unfold clip gap
  rw [← inf_assoc, inf_idem, ← inf_assoc, inf_eq_left.mpr (lower_le s x)]

lemma clip_inf_le [Lowers Λ] {m x : Λ} (h : x ≤ m) (y : Λ) (s : ℝ) :
    clip m (x ⊓ y) s ≤ clip m x s + clip m y s :=
  (clip_triangle m x _ _).trans (add_le_add le_rfl
    ((clip_inf_self x y s).le.trans (clip_mono_left h y s)))

variable [BT Λ]

instance (priority := low) : Lowers Λ where
  lower s x := shift x (-max s 0)
  lower_le _ _ := shift_le _ (neg_nonpos.mpr (le_max_right ..))
  lower_sup _ _ _ := shift_sup ..
  lower_nonpos hs x := by rw [max_eq_right hs, neg_zero, shift_zero]
  lower_add hs ht x := by
    rw [max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg hs ht),
      neg_add_rev, shift_shift]
  gap_lower_le _ _ _ := (gap_shift_shift ..).le

theorem lower_eq_shift (x : Λ) {s : ℝ} (hs : 0 ≤ s) :
    lower s x = shift x (-s) := by
  change shift x (-max s 0) = _
  rw [max_eq_left hs]

end OAI.NumberTheory.Langlands.LatticeModifications
