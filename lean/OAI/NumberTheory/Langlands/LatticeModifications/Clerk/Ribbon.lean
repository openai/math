module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Fence

/-!
# Clipped ribbons

Elementary criterion for squeezing remote price widths
between clipped pressure slopes at two apertures.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

variable {Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]

/-- Availability of a short pressure slope somewhere. -/
def Spark (top X : Λ) (c : ℝ) : Prop :=
  ∃ x : ℝ, 0 < x ∧ x * c ≤ clip top X x

/-- Price comparison paying a width by clipping. -/
structure Ribbon (top X Y : Λ) (w : ℝ) : Prop where
  width : 0 < w
  below : Y ≤ top
  chop : top ⊓ shift Y w = X

variable {O X X' Y Y' : Λ} {w v a b : ℝ}

lemma Spark.anti (h : Spark O X a) (h' : X' ≤ X) : Spark O X' a := by
  obtain ⟨x,hx,hc⟩ := h
  exact ⟨x,hx,hc.trans (clip_anti_right h' O x)⟩

lemma Spark.mono (h : Spark O X a) (h' : b ≤ a) : Spark O X b := by
  obtain ⟨x,hx,hc⟩ := h
  exact ⟨x,hx,le_trans (mul_le_mul_of_nonneg_left h' hx.le) hc⟩

namespace Ribbon

lemma paid (h : Ribbon O X Y w) :
    gap O Y - gap O X = clip O Y w := by
  rw [clip, lower_eq_shift _ h.width.le, ← gap_shift_right, ← h.chop]
  simp only [gap, ← inf_assoc, inf_idem]

lemma lower (h : Ribbon O X Y w) (s : Spark O X a) :
    w * a ≤ gap O Y - gap O X := by
  obtain ⟨x,hx,hc⟩ := s
  rw [← h.chop] at hc
  rw [h.paid]
  exact Pane.clip_slope Y h.width.le hx hc

lemma spark (h : Ribbon O X Y w) :
    Spark O Y ((gap O Y - gap O X)/w) :=
  ⟨w,h.width,by rw [h.paid, mul_div_cancel₀ _ h.width.ne']⟩

lemma upper (h : Ribbon O X Y w) (e : Ribbon O X' Y' v)
    (lt : X' ≤ Y) (cap : gap O Y' - gap O X' ≤ v * b) :
    gap O Y - gap O X ≤ w * b :=
  (div_le_iff₀' h.width).mp (le_of_mul_le_mul_left ((e.lower (h.spark.anti lt)).trans cap)
    e.width)

lemma corners (h : Ribbon O X Y w) :
    gap O Y - gap O X = gap X Y := by
  have hX : X ≤ O := h.chop ▸ inf_le_left
  have hY : Y ≤ X := by rw [← h.chop]; exact le_inf h.below (le_shift Y h.width.le)
  simp only [gap, inf_eq_right.mpr h.below, inf_eq_right.mpr hX, inf_eq_right.mpr hY]
  ring

end Ribbon
end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
