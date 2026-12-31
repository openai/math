module

public import OAI.NumberTheory.Langlands.RankedBasic
import Mathlib.Tactic.Linarith

/-!
# Pressure and positive displacement rank

Paper 4, §39 (`force:length`). Length calculus in the following abstract form
also applies to windows and normalized limits. We give axioms for lowering the
scalar by a *nonnegative* amount; thus only pressures to the **left** of the
given height are considered here. The clip function gives the decrease in length,
to play the role of the length of the killed part. The rank bound `TailLE` is
given by secants so as not to require finiteness of a slope a priori.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

/-- A semigroup of scalar decreases on a ranked lattice (normalize the extension
to negative parameters by the identity). On a window, lower and then join with the
bottom of the window. -/
class Lowers (α : Type*) [Lattice α] [Ranked α] where
  lower : ℝ → α → α
  lower_le (s : ℝ) (x : α) : lower s x ≤ x
  lower_sup (s : ℝ) (x y : α) : lower s (x ⊔ y) = lower s x ⊔ lower s y
  lower_nonpos {s : ℝ} (hs : s ≤ 0) (x : α) : lower s x = x
  lower_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : α) :
    lower (s + t) x = lower s (lower t x)
  gap_lower_le (s : ℝ) (x y : α) : gap (lower s x) (lower s y) ≤ gap x y

export Lowers (lower lower_le lower_sup lower_nonpos lower_add gap_lower_le)

variable {α : Type*} [Lattice α] [Ranked α] [Lowers α]
variable {x x' y y' : α} {s t : ℝ}

@[simp]
lemma lower_zero (x : α) : lower 0 x = x := lower_nonpos le_rfl x

lemma lower_mono (s : ℝ) : Monotone (lower s : α → α) := fun x y h ↦ by
  rw [← sup_eq_right, ← lower_sup, sup_eq_right.mpr h]

lemma lower_anti (h : s ≤ t) (x : α) : lower t x ≤ lower s x := by
  rcases le_total s 0 with hs | hs
  · rw [lower_nonpos hs]
    exact lower_le ..
  · rw [← sub_add_cancel t s, lower_add (sub_nonneg.mpr h) hs]
    exact lower_le ..

@[simp]
lemma lower_bot [OrderBot α] (s : ℝ) : lower s (⊥ : α) = ⊥ := le_bot_iff.mp (lower_le ..)

/-- Length decrease upon lowering the offer. -/
def clip (x y : α) (s : ℝ) := gap x y - gap (lower s x) y

lemma clip_eq_gap (x y : α) (s : ℝ) : clip x y s = gap x (lower s x ⊔ y) := by
  rw [clip, gap_eq, gap_eq, gap_eq, ← sup_assoc,
    sup_eq_left.mpr (lower_le ..), sub_sub_sub_cancel_right]

lemma clip_nonneg (x y : α) (s : ℝ) : 0 ≤ clip x y s :=
  (clip_eq_gap x y s) ▸ gap_nonneg ..

lemma clip_le (x y : α) (s : ℝ) : clip x y s ≤ gap x y :=
  sub_le_self _ (gap_nonneg ..)

lemma clip_mono (x y : α) : Monotone (clip x y) := fun _ _ h ↦
  sub_le_sub_left (gap_mono_left (lower_anti h x) y) _

@[simp]
lemma clip_zero (x y : α) : clip x y 0 = 0 := by simp [clip]

@[simp]
lemma clip_of_le (h : x ≤ y) (s : ℝ) : clip x y s = 0 :=
  le_antisymm ((clip_le ..).trans (gap_nonpos.mpr h)) (clip_nonneg ..)

/-- Adding an offer in the denominator to the numerator is harmless. -/
lemma clip_sup_left_of_le (h : x' ≤ y) (x : α) (s : ℝ) :
    clip (x ⊔ x') y s = clip x y s := by
  rw [clip, clip, lower_sup, gap_eq, gap_eq, gap_eq, gap_eq,
    sup_assoc, sup_eq_right.mpr h, sup_assoc, sup_eq_right.mpr ((lower_le s _).trans h)]

@[simp]
lemma clip_sup_self (x y : α) (s : ℝ) : clip (x ⊔ y) y s = clip x y s :=
  clip_sup_left_of_le le_rfl ..

/-- The decrease increases under enlargement (one half of `force:clip`). -/
lemma clip_mono_left (h : x ≤ x') (y : α) (s : ℝ) : clip x y s ≤ clip x' y s := by
  have hr : gap (lower s x') (lower s x ⊔ y) ≤ gap x' (x ⊔ y) :=
    le_trans (gap_anti_right (by
      rw [lower_sup]
      exact sup_le_sup_left (lower_le s y) _) _) (gap_lower_le ..)
  rw [gap_eq, gap_eq, ← sup_assoc, ← sup_assoc x',
    sup_eq_left.mpr (lower_mono s h), sup_eq_left.mpr h] at hr
  unfold clip
  rw [gap_eq, gap_eq, gap_eq, gap_eq]
  linarith

lemma clip_anti_right (h : y ≤ y') (x : α) (s : ℝ) : clip x y' s ≤ clip x y s := by
  rw [clip_eq_gap, clip_eq_gap]
  exact gap_anti_right (sup_le_sup le_rfl h) _

lemma clip_triangle (x y z : α) (s : ℝ) : clip x z s ≤ clip x y s + clip y z s := by
  apply (clip_mono_left (le_sup_left (b := y)) z s).trans
  conv_rhs => lhs; rw [← clip_sup_self]
  rw [clip_eq_gap, clip_eq_gap, clip_eq_gap]
  let a := lower s (x ⊔ y)
  apply (gap_triangle _ (a ⊔ y) _).trans
  apply add_le_add le_rfl
  have : gap (a ⊔ y) (a ⊔ z) = gap y (a ⊔ z) := by
    rw [gap_eq, gap_eq, sup_comm a y, sup_assoc, sup_eq_right.mpr le_sup_left]
  rw [this]
  exact gap_anti_right (sup_le_sup (lower_mono s le_sup_right) le_rfl) _

lemma clip_sup (x x' y y' : α) (s : ℝ) :
    clip (x ⊔ x') (y ⊔ y') s ≤ clip x y s + clip x' y' s := by
  apply (clip_triangle _ (x' ⊔ y) _ _).trans
  rw [clip_sup_left_of_le le_sup_left, clip_sup_left_of_le le_sup_left]
  exact add_le_add (clip_anti_right le_sup_right ..) (clip_anti_right le_sup_right ..)

/-- Positive displacement rank ≤ bound. -/
def TailLE (x y : α) (b : ℝ) := ∀ t, 0 < t → clip x y t ≤ t * b

variable {a b : ℝ}

lemma TailLE.nonneg (h : TailLE x y a) : 0 ≤ a := by
  simpa using (clip_nonneg ..).trans (h 1 one_pos)

lemma TailLE.mono (h : TailLE x y a) (ha : a ≤ b) : TailLE x y b := fun t ht ↦
  (h t ht).trans (mul_le_mul_of_nonneg_left ha ht.le)

lemma TailLE.le (h : TailLE x y a) (hx : x' ≤ x) (hy : y ≤ y') :
    TailLE x' y' a := fun t ht ↦
  (clip_mono_left hx _ _).trans ((clip_anti_right hy ..).trans (h t ht))

@[simp]
lemma tailLE_sup_self : TailLE (x ⊔ y) y a ↔ TailLE x y a := by
  simp only [TailLE, clip_sup_self]

lemma tailLE_of_le (h : x ≤ y) : TailLE x y 0 := by simp [TailLE, clip_of_le h]

lemma TailLE.gap_le (h : TailLE x y a) (ht : 0 ≤ t) (hl : lower t x ≤ y) :
    gap x y ≤ t * a := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa using hl
  · simpa [clip, gap_eq_zero.mpr hl] using h t ht

lemma TailLE.trans (h : TailLE x y a) (h' : TailLE y y' b) : TailLE x y' (a + b) :=
  fun _ ht ↦ (clip_triangle ..).trans ((add_le_add (h _ ht) (h' _ ht)).trans_eq (mul_add ..).symm)

lemma TailLE.sup (h : TailLE x y a) (h' : TailLE x' y' b) : TailLE (x ⊔ x') (y ⊔ y') (a + b) :=
  fun _ ht ↦ (clip_sup ..).trans ((add_le_add (h _ ht) (h' _ ht)).trans_eq (mul_add ..).symm)

end OAI.NumberTheory.Langlands.LatticeModifications
