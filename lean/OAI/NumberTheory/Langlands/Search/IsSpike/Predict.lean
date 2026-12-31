module

import OAI.NumberTheory.Langlands.RankedMoments
public import OAI.NumberTheory.Langlands.Route

/-! Predictions through support. -/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Search
open MeasureTheory

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {g n : ℕ}
  {p : Cfg g n} {f y : Score L}

theorem IsSpike.predict_high (hy : IsSpike p y) (hc : 0 < p.c) (hd : 0 < den L)
    (hf : f.InRange 0 1) {t : ℝ} (h : y.gt 0 ≤ f.ge t) : t ≤ predict p f y := by
  have rf := f.realizes_fst y
  have ry := f.realizes_snd y
  have yf : f.Bounded := ⟨_,_,hf⟩
  have yy : y.Bounded := ⟨_,_,hy.range⟩
  rw [predict, le_div_iff₀ (p.m_pos hc), le_div_iff₀ hd, mul_assoc, mul_comm _ (den L),
    ← hy.mean, rf.pair ry, ry.mean, ← integral_const_mul]
  rw [← ry.cut_gt, ← rf.cut_ge, Grid.cut_le_cut_iff _ (ry.event_gt _) (rf.event_ge _)] at h
  apply integral_mono_ae ((ry.integrable yy.l2.l1).const_mul _) (rf.integrable_mul ry yf.l2 yy.l2)
  filter_upwards [h, (ry.inRange_iff ..).mp hy.range] with ω hlo hwn
  rcases hwn.1.eq_or_lt with h0 | hw
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_right (hlo hw) hw.le

theorem IsSpike.predict_zero (hy : IsSpike p y) (hf : f.InRange 0 1)
    (h : Disjoint (y.gt 0) (f.gt 0)) : predict p f y = 0 := by
  have rf := f.realizes_fst y
  have ry := f.realizes_snd y
  have hz := h.eq_bot.le
  rw [← ry.cut_gt, ← rf.cut_gt, ← Grid.cut_inter _ (ry.event_gt _) (rf.event_gt _),
    ← (f.pairGrid y).cut_empty,
    Grid.cut_le_cut_iff _ ((ry.event_gt _).inter (rf.event_gt _)) .empty] at hz
  rw [predict, rf.pair ry, integral_eq_zero_of_ae, zero_div, zero_div]
  filter_upwards [hz, (rf.inRange_iff ..).mp hf, (ry.inRange_iff ..).mp hy.range] with ω hx hx' hx''
  rcases hx'.1.eq_or_lt with e | ef
  · exact mul_eq_zero_of_left e.symm _
  rcases hx''.1.eq_or_lt with e | ey
  · exact mul_eq_zero_of_right _ e.symm
  exact (hx ⟨ey,ef⟩).elim
