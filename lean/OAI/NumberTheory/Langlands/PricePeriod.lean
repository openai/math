module

public import OAI.NumberTheory.Langlands.Medium
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DistantGap

import OAI.NumberTheory.Langlands.BTBasic
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationBasic
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# A period at first width

Before pricing, a period of bands along log-time already compares through
the width-index increments all the way up to capacity. Consequently,
spreading the ramp over that period gives, after specialization with
suitable duration, *the same point* as the index ramp.
-/

public section

namespace OAI.NumberTheory.Langlands.Prism

open _root_.MeasureTheory

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [RankCC X] {o : X}
  {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (R : Prism L o)
  {f g : Score L} {a : ℝ}

lemma rk_send_eq (hf : f.InRange 0 a) (hg : g.InRange 0 a)
    (hr : ∀ t, 0 < t → t ≤ a → rk (f.ge t) = rk (g.ge t)) :
    rk (R.send f) = rk (R.send g) := by
  have e : f.law = g.law := by
    apply Measure.ext_of_Ici
    intro t
    suffices h : rk (f.ge t) = rk (g.ge t) by
      rw [← ofReal_measureReal (μ := f.law), ← ofReal_measureReal (μ := g.law),
        Score.law_real_Ici, Score.law_real_Ici,h]
    rcases le_or_gt t 0 with ht|ht
    · rw [hf.ge_eq_top ht,hg.ge_eq_top ht]
    rcases le_or_gt t a with ha|ha
    · exact hr t ht ha
    rw [hf.ge_eq_bot ha,hg.ge_eq_bot ha]
  rw [← sub_left_inj (a := rk o), (R.sends_bounded hf.bounded).rk_sub,
    (R.sends_bounded hg.bounded).rk_sub, Score.mean,Score.mean,e]

lemma send_le_of_cross (hf : f.InRange 0 a) (hg : g.InRange 0 a)
    (hc : ∀ s t, 0 ≤ s → s < t → t ≤ a →
      R.strip s t (f.ge t) ≤ R.strip s t (g.gt s)) :
    R.send f ≤ R.send g := by
  refine (R.sends_bounded hf.bounded).le_of_cross (R.sends_bounded hg.bounded) ?_
  intro s t h
  rcases lt_or_ge s 0 with hs|hs
  · apply R.strip_mono
    exact le_trans (by rw [hg.ge_eq_top le_rfl]; exact le_top) (g.ge_le_gt hs)
  rcases le_or_gt t a with ht|ht
  · exact hc s t hs h ht
  rw [hf.ge_eq_bot ht]
  exact R.strip_mono _ _ bot_le

end OAI.NumberTheory.Langlands.Prism


namespace OAI.NumberTheory.Langlands

/-- A nonnegative smooth bar of cuts U on [0,b], run at speed k. -/
structure Score.Bar {L : Type*} [CompleteLattice L] (f : Score L)
    (b k : ℝ) (U : ℝ → L) : Prop where
  band : f.InRange 0 (b*k)
  ge : ∀ t, 0 < t → t ≤ b*k → f.ge t = U (b - t/k)
  gt : ∀ t, 0 ≤ t → t ≤ b*k → f.gt t = U (b - t/k)

namespace Prism

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [RankCC X] {o : X}
  {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (R : Prism L o)
  {f g : Score L} {b k : ℝ} {U V : ℝ → L}

lemma bar_rank_eq (hk : 0 < k) (hf : f.Bar b k U) (hg : g.Bar b k V)
    (hr : ∀ u, 0 ≤ u → u ≤ b → rk (U u) = rk (V u)) :
    rk (R.send f) = rk (R.send g) :=
  R.rk_send_eq hf.band hg.band <| by
    intro t ht hb
    rw [hf.ge t ht hb, hg.ge t ht hb]
    exact hr _ (sub_nonneg.mpr ((div_le_iff₀ hk).mpr hb))
      (sub_le_self _ (div_nonneg ht.le hk.le))

omit [RankCC X] [CutOK L] in
private lemma strip_le_iff_zero (s t : ℝ) (u v : L) :
    R.strip s t u ≤ R.strip s t v ↔ R.strip 0 (t-s) u ≤ R.strip 0 (t-s) v := by
  rw [← shift_le_shift_iff (t := -s), shift_strip, shift_strip, add_neg_cancel, sub_eq_add_neg]

lemma bar_eq_iff (hk : 0 < k) (hf : f.Bar b k U) (hg : g.Bar b k V)
    (hr : ∀ u, 0 ≤ u → u ≤ b → rk (U u) = rk (V u)) :
    R.send f = R.send g ↔
    ∀ u v, 0 ≤ u → u < v → v ≤ b →
      R.strip 0 ((v-u)*k) (U u) ≤ R.strip 0 ((v-u)*k) (V v) := by
  constructor
  · intro e u v hu hv hb
    let s := (b-v)*k
    let t := (b-u)*k
    have hs : 0 ≤ s := mul_nonneg (sub_nonneg.mpr hb) hk.le
    have hst : s < t := mul_lt_mul_of_pos_right (sub_lt_sub_left hv b) hk
    have ht : t ≤ b*k := mul_le_mul_of_nonneg_right (sub_le_self _ hu) hk.le
    have h := ((R.sends_bounded hf.band.bounded).le_iff_cross
      (R.sends_bounded hg.band.bounded)).mp e.le s t hst
    rw [hf.ge t (hs.trans_lt hst) ht, hg.gt s hs (hst.le.trans ht), strip_le_iff_zero,
      show b - t/k = u by rw [mul_div_cancel_right₀ _ hk.ne', sub_sub_cancel],
      show b - s/k = v by rw [mul_div_cancel_right₀ _ hk.ne', sub_sub_cancel],
      show t-s = (v-u)*k by unfold t s; ring] at h
    exact h

  · intro h
    refine eq_of_le_of_rk_ge (R.send_le_of_cross hf.band hg.band ?_) (R.bar_rank_eq hk hf hg hr).ge
    intro s t hs hst ht
    rw [hf.ge t (hs.trans_lt hst) ht, hg.gt s hs (hst.le.trans ht), strip_le_iff_zero]
    have h' := h (b-t/k) (b-s/k) (sub_nonneg.mpr ((div_le_iff₀ hk).mpr ht))
      (sub_lt_sub_left ((div_lt_div_iff_of_pos_right hk).mpr hst) _)
      (sub_le_self _ (div_nonneg hs hk.le))
    rwa [show ((b-s/k)-(b-t/k))*k = t-s by field_simp; ring] at h'

end Prism
end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace Reed.Valid

variable {K : GField} {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {D : Reed K L}
  {r w b k : ℝ} (h : D.Valid r w)
include h

/-- Ramp run on the age interval [0,b]. -/
lemma bar_ramp (hb : 0 < b) (hk : 0 < k) (A : ℝ → Profile K.G)
    (ha : (A b).Step) (he : ∀ c : NNReal, ↑c ≤ (1:ℝ) → c • A b = A (c*b)) :
    ((D.ramp (A b)).scale (b*k)).Bar b k (fun u => D.slot (A u)) := by
  have hp := mul_pos hb hk
  have hm (t) (ht : 0 ≤ t) (ht' : t ≤ b*k) :
      (1 - t/(b*k)).toNNReal • A b = A (b - t/k) := by
    have e : 0 ≤ 1 - t/(b*k) := sub_nonneg.mpr ((div_le_one hp).mpr ht')
    rw [he, Real.coe_toNNReal _ e, show (1-t/(b*k))*b = b-t/k by field_simp]
    rw [Real.coe_toNNReal _ e]
    exact sub_le_self _ (div_nonneg ht hp.le)
  constructor
  · simpa only [mul_zero,mul_one] using (h.ramp_range (f := A b)).scale hp.le
  · intro t ht ht'
    rw [Score.ge_scale _ hp, h.ge_ramp ha (div_pos ht hp), hm t ht.le ht']
  · intro t ht ht'
    rw [Score.gt_scale _ hp, h.gt_ramp ha (div_nonneg ht hp.le), hm t ht ht']

lemma bar_weight (hk : 0 < k) (p : Nat.Primes) :
    ((D.weight p w).scale k).Bar w k (fun u => D.index (Finsupp.single p u)) where
  band := by
    simpa only [mul_zero,max_eq_left h.w_pos.le,mul_comm k w] using (h.weight_range p w).scale hk.le
  ge t ht ht' := by
    rw [Score.ge_scale _ hk, h.ge_weight _ _ (div_pos ht hk),
      max_eq_left (sub_nonneg.mpr ((div_le_iff₀ hk).mpr ht'))]
  gt t ht ht' := by
    rw [Score.gt_scale _ hk, h.gt_weight _ _ (div_nonneg ht hk.le),
      max_eq_left (sub_nonneg.mpr ((div_le_iff₀ hk).mpr ht'))]

end Reed.Valid

open First

lemma period_smul (K : GField) {w : ℝ} (hw : 0 ≤ w) (p : Nat.Primes) (x : ℝ) (c : NNReal) :
    c • period K w p x = period K (c*w) p x := by
  have hp := (logPrime_pos p).le
  ext z
  simp only [period, Profile.smul_apply,Profile.slab,Profile.coe_bar,
    max_eq_left (div_nonneg hw hp),
    max_eq_left (div_nonneg (mul_nonneg c.coe_nonneg hw) hp),Set.indicator]
  split
  · ring
  · rw [mul_zero]

lemma Reed.Valid.period_iff {K : GField} {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {D : Reed K L} {r w k : ℝ} (h : D.Valid r w)
    {X : Type*} [Lattice X] [Ranked X] [BT X] [RankCC X] {o : X} (R : Prism L o)
    (hk : 0 < k) (p : Nat.Primes) (x : ℝ) :
    R.send ((D.ramp (period K w p x)).scale (w*k)) =
      R.send ((D.weight p w).scale k) ↔
    ∀ u v, 0 ≤ u → u < v → v ≤ w →
      R.strip 0 ((v-u)*k) (D.slot (period K u p x)) ≤
      R.strip 0 ((v-u)*k) (D.index (Finsupp.single p v)) := by
  refine R.bar_eq_iff hk
    (h.bar_ramp h.w_pos hk (fun u => period K u p x) (step_period ..)
      (fun _ _ => period_smul _ h.w_pos.le ..)) (h.bar_weight hk p) ?_
  intro u hu hw
  rw [h.slot_rank_step (step_period ..), mass_period _ hu,
    h.index_rank (Finsupp.single_nonneg.mpr hu), Finsupp.degree_single]

namespace First.Machine

theorem Medium.hasPeriod {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
    (hm : M.Medium) : M.Period := by
  intro n m W v Q x α hmρ hw ha hupper
  have hk := div_pos ha hw
  have e := (hm.toSlots.valid hmρ hw).period_iff Q.prism hk v.p x
  rw [mul_div_cancel₀ _ hw.ne'] at e
  apply e.mpr
  intro u t hu ht hw'
  have hL := logPrime_pos v.p
  let B : Cover v.p (period (T.K n) u v.p x) :=
    Cover.short x (x + logPrime v.p) (div_nonneg hu hL.le)
      (by rw [add_sub_cancel_left]; exact le_rfl) le_rfl
  have hc : B.charge = u := by
    change (↑(1:ℕ):ℝ) * (u/logPrime v.p*logPrime v.p) = u
    rw [Nat.cast_one,one_mul,div_mul_cancel₀ _ hL.ne']
  rw [AR.Room.prism_strip,AR.Room.prism_strip]
  refine Q.lift_mono (hm.increment le_rfl ⟨v,rfl⟩ B (step_period ..)
    (hc.le.trans ht.le) hw' (mul_nonneg (sub_nonneg.mpr ht.le) hk.le) ?_)
  rw [sub_zero,hc]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.le)
  exact (div_le_iff₀' hw).mpr hupper

end First.Machine
end OAI.NumberTheory.Langlands.ArithmeticIntersections
