module

public import OAI.NumberTheory.Langlands.Prism.Prism
import OAI.NumberTheory.Langlands.BTBasic
import OAI.NumberTheory.Langlands.PrismStrip

/-!
# Coherent sheets on all windows define a prism

Shift equivariance follows automatically from clipping and ranks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Prism

variable {X : Type*} [Lattice X] [Ranked X] [BT X]
  {L : Type*} [CompleteLattice L] [Ranked L]

/-- A family of rectangles, coherent over all windows. -/
structure Sheet (o : X) (f : ℝ → ℝ → L → X) : Prop where
  lower {a b : ℝ} (h : a ≤ b) (u : L) : shift o a ≤ f a b u
  upper {a b : ℝ} (h : a ≤ b) (u : L) : f a b u ≤ shift o b
  mono {a b : ℝ} (h : a ≤ b) : Monotone (f a b)
  rank {a b : ℝ} (h : a ≤ b) (u : L) :
    rk (f a b u) = rk (shift o a) + (b - a) * rk u
  clip_sup {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (u : L) :
    f a c u ⊔ shift o b = f b c u
  clip_inf {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (u : L) :
    f a c u ⊓ shift o b = f a b u
  mass : BT.mass X = rk (⊤ : L)

namespace Sheet

variable {o : X} {f : ℝ → ℝ → L → X} (h : Sheet o f) {a b : ℝ}
include h

private lemma slide_nonneg (hab : a ≤ b) {c : ℝ} (hc : 0 ≤ c) (u : L) :
    shift (f a b u) c = f (a + c) (b + c) u := by
  have ha := le_add_of_nonneg_right (a := a) hc
  have hb := le_add_of_nonneg_right (a := b) hc
  have hi : a + c ≤ b + c := by linarith
  symm
  apply eq_of_le_of_rk_ge
  · rw [← h.clip_sup ha hi]
    apply sup_le
    · rw [← h.clip_inf hab hb, shift_inf, shift_shift]
      exact le_inf (le_shift _ hc) (h.upper (ha.trans hi) u)
    · rw [← shift_shift]
      exact shift_mono (h.lower hab u) le_rfl
  · rw [rk_shift, h.rank hab, h.rank hi, rk_shift, rk_shift]
    linarith

lemma slide (hab : a ≤ b) (c : ℝ) (u : L) :
    shift (f a b u) c = f (a + c) (b + c) u := by
  rcases le_total 0 c with hc|hc
  · exact h.slide_nonneg hab hc u
  have hi : a + c ≤ b + c := by linarith
  have k := h.slide_nonneg hi (neg_nonneg.mpr hc) u
  rw [add_neg_cancel_right, add_neg_cancel_right] at k
  rw [← k, shift_shift, neg_add_cancel, shift_zero]

lemma layer {w t v} (fit : Fits w t v) (u : L) :
    shift (f 0 w u) (-t) ⊓ shift o v ⊔ o = f 0 v u := by
  rw [h.slide w.property.le, zero_add]
  have ht := neg_nonpos.mpr fit.nonneg
  have hi : (v : ℝ) ≤ w.val + -t := by linarith [fit.end_le]
  rw [h.clip_inf (ht.trans v.property.le) hi]
  simpa only [shift_zero] using h.clip_sup ht v.property.le u

/-- The prism with the given rectangles. -/
def prism : Prism L o where
  rect w u :=
    ⟨⟨f 0 w u, (shift_zero o).ge.trans (h.lower w.property.le u),
      h.upper w.property.le u⟩⟩
  rect_mono w := fun _ _ le => BTWin.le_def.mpr (h.mono w.property.le le)
  rk_rect w u := by
    apply mul_left_cancel₀ w.property.ne'
    rw [BTWin.len_eq]
    change rk (f 0 w u) - _ = _
    rw [h.rank w.property.le, shift_zero, sub_zero, add_sub_cancel_left]
  layer_rect fit u := BTWin.ext (h.layer fit u)
  mass := h.mass

lemma strip_prism (hab : a ≤ b) (u : L) :
    h.prism.strip a b u = f a b u := by
  rcases hab.eq_or_lt with rfl|hab
  · rw [strip_self]
    exact le_antisymm (h.lower le_rfl _) (h.upper le_rfl _)
  rw [strip_of_pos _ hab]
  change shift (f 0 (b - a) u) a = _
  rw [h.slide (sub_nonneg.mpr hab.le), zero_add, sub_add_cancel]

end OAI.NumberTheory.Langlands.Prism.Sheet
