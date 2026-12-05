module

public import OAI.Yamabe.Surgery.ToricCorner.PitchProperties
public import OAI.Yamabe.Surgery.ToricCorner.Rectangle
import OAI.Yamabe.Surgery.ToricCorner.PitchEstimates
import OAI.Yamabe.Surgery.ToricCorner.PitchParameters

namespace OAI

/-!
# Converting a speed alarm into a rectangle

The actual speed in a sheared pin uses shifted transverse momentum.
At a speed alarm the shift is negligible compared to transverse momentum:
on delayed pins it is zero, otherwise use narrowness. Thus the product-depth
margin survives with half the slack. The width of the rectangle is a fixed
multiple of pitch at the alarm.
-/

open Filter
namespace Yamabe.Surgery.ToricCorner

@[expose] public def RectConversion (K S R : ℝ) : Prop :=
  ∀ {r : Ray} {D x y}, r.Valid → 0 ≤ x →
    x ≤ K * seamPitch S R r D (y + r.seam.amt * x) →
    speed (seamPitch S R r D) (y + r.seam.amt * x) ≠ 0 →
    ∃ w, Rectangle S R D r.pace x y w ∧
      ∀ x' y', 0 ≤ x' → y / 3 ≤ y' →
        w ≤ (K * 262144) * max x' (seamPitch S R r D (y' + r.seam.amt * x'))

namespace TransitionBounds

structure Scale (K S R : ℝ) : Prop where
  one : 1 ≤ K
  large : 100 ≤ S
  pos : 0 < R
  small : (10 * K) * thin R 0.000005 < 1

variable {K S R : ℝ}

lemma Scale.kpos (h : Scale K S R) : 0 < K := zero_lt_one.trans_le h.one

lemma Scale.absorb (h : Scale K S R) {c a b} (hc : c ≤ 10 * K) (hab : b + 0.000005 ≤ a) :
    c * thin R a ≤ thin R b := by
  refine (mul_le_mul hc ((thin_strictAnti h.pos).antitone hab)
    (thin_pos _ _).le (mul_nonneg (by norm_num) h.kpos.le)).trans ?_
  rw [add_comm, thin_add, ← mul_assoc]
  exact mul_le_of_le_one_left (thin_pos _ _).le h.small.le

lemma amt_bound (s : Seam) {x} (hx : 0 ≤ x) : |s.amt * x| ≤ x := by
  have ha : |s.amt| ≤ 1 := by
    unfold Seam.amt
    split
    · cases s.bend <;> norm_num [Bend.d]
    · norm_num
  rw [abs_mul, abs_of_nonneg hx]
  exact mul_le_of_le_one_left hx ha

lemma strip (h : Scale K S R) {r : Ray} (hr : r.Valid) {w : ℝ → ℝ → ℝ}
    (hw : PitchConditions S R r.seam.bend r.pace w)
    (D : ℝ) {z x' y' z'} (hz : thin R (S - 0.01) ≤ z)
    (hx' : 0 ≤ x') (hy' : z ≤ 4 * y') (he : z' = y' + r.seam.amt * x') :
    w D z ≤ 262144 * max x' (w D z') := by
  have hp := (thin_pos _ _).trans_le hz
  rcases le_or_gt z (8 * z') with hl | hl
  · have hp' : 0 < z' := by linarith
    have hp2 : 0 < 2 * z' := by positivity
    have hp4 : 0 < 2 * (2 * z') := by positivity
    have h1 := (hw.good D).le_of_le_twice hp4 (by linarith) hp
    have h2 := (hw.good D).le_of_le_twice hp2 le_rfl hp4
    have h3 := (hw.good D).le_of_le_twice hp' le_rfl hp2
    linarith only [h1, h2, h3, le_max_right x' (w D z')]
  have hn : r.pace ≠ .special := by
    intro hs
    have ha : r.seam.amt = 0 := by simp [Seam.amt, hr hs, Bend.d]
    rw [ha, zero_mul] at he
    linarith
  have hwz := hw.narrow (D := D) (y := z) hn
  rw [max_eq_right hz] at hwz
  have ht : thin R 0.001 ≤ 1 :=
    ((thin_strictAnti h.pos).antitone (by norm_num : (0 : ℝ) ≤ 0.001)).trans (thin_zero R).le
  refine (hwz.trans (mul_le_of_le_one_left hp.le ht)).trans ?_
  linarith [abs_le.mp (amt_bound r.seam hx'), le_max_left x' (w D z')]

lemma close (h : Scale K S R) {r : Ray} (hr : r.Valid) {w : ℝ → ℝ → ℝ}
    (hw : PitchConditions S R r.seam.bend r.pace w)
    {D x y z} (hz : z = y + r.seam.amt * x)
    (hz' : thin R (S - 0.01) ≤ z) (hx : 0 ≤ x) (hxw : x ≤ K * w D z) :
    3 * z ≤ 4 * y ∧ y ≤ 2 * z := by
  have hp := (thin_pos _ _).trans_le hz'
  by_cases hs : r.pace = .special
  · have ha : r.seam.amt = 0 := by simp [Seam.amt, hr hs, Bend.d]
    rw [ha, zero_mul, add_zero] at hz
    constructor <;> linarith
  have hn := hw.narrow (D := D) (y := z) hs
  rw [max_eq_right hz'] at hn
  have hx' := hxw.trans (mul_le_mul_of_nonneg_left hn h.kpos.le)

  have hb : (4 * K) * thin R 0.001 ≤ 1 :=
    (h.absorb (by linarith [h.one]) (by norm_num : (0 : ℝ) + 0.000005 ≤ 0.001)).trans
      (thin_zero R).le
  have hx4 : 4 * x ≤ z := by
    calc
      _ ≤ 4 * (K * (thin R 0.001 * z)) := by gcongr
      _ = 4 * K * thin R 0.001 * z := by ring
      _ ≤ z := mul_le_of_le_one_left hp.le hb
  have he := amt_bound r.seam hx
  constructor <;> linarith [abs_le.mp he]

lemma dichotomy (h : Scale K S R) {b p w}
    (hw : PitchConditions S R b p w) {D y z}
    (hne : speed (w D) z ≠ 0)
    (hz : 0 < z) (hl : 3 * z ≤ 4 * y) (hu : y ≤ 2 * z) :
    (thin R (D - 0.000005) ≤ (K * w D z) * y ∧ 1.99 < D) ∨
    ((K * w D z) * y ≤ thin R (D + 0.000005) ∧ D < 2 * S) := by
  have hp := (hw.good D).pos z
  rcases hw.slack hne with hb | hd
  · have hD := (thin_strictAnti h.pos).le_iff_ge.mp (hb.trans (hw.min_depth hne))
    left
    refine ⟨?_, by linarith⟩
    have htwo : 2 * thin R (D - 0.000005) ≤ 2 * ((K * w D z) * y) := by
      calc
        _ ≤ thin R (D - 0.00001) := h.absorb (by linarith [h.one]) (by linarith)
        _ ≤ z * w D z := hb
        _ ≤ (2 * y) * (K * w D z) :=
          mul_le_mul (by linarith) (le_mul_of_one_le_left hp.le h.one) hp.le (by linarith)
        _ = _ := by ring
    exact le_of_mul_le_mul_left htwo (by norm_num)
  · have hD := (thin_strictAnti h.pos).le_iff_ge.mp ((hw.max_depth hne).trans hd)
    right
    refine ⟨?_, by linarith [h.large]⟩
    calc
      _ ≤ K * w D z * (2 * z) :=
        mul_le_mul_of_nonneg_left hu (mul_nonneg h.kpos.le hp.le)
      _ = (2 * K) * (z * w D z) := by ring
      _ ≤ (2 * K) * thin R (D + 0.00001) :=
        mul_le_mul_of_nonneg_left hd (by linarith [h.one])
      _ ≤ _ := h.absorb (by linarith [h.one]) (by linarith)

lemma convert_rect (h : Scale K S R) {r : Ray} (hr : r.Valid) {w : ℝ → ℝ → ℝ}
    (hw : PitchConditions S R r.seam.bend r.pace w)
    {D x y z} (hz : z = y + r.seam.amt * x)
    (hx : 0 ≤ x) (hxw : x ≤ K * w D z)
    (hne : speed (w D) z ≠ 0) :
    Rectangle S R D r.pace x y (K * w D z) ∧
      ∀ x' y', 0 ≤ x' → y / 3 ≤ y' →
        K * w D z ≤ (K * 262144) * max x' (w D (y' + r.seam.amt * x')) := by
  have hk := h.one
  have hs := h.large
  obtain ⟨hzlo, hzhi, hzsp⟩ := hw.active hne
  have hp := (thin_pos _ _).trans hzlo
  have hz' : thin R (S - 0.01) ≤ z :=
    le_trans ((thin_strictAnti h.pos).antitone (by linarith)) hzlo.le
  obtain ⟨hl, hu⟩ := close h hr hw hz hz' hx hxw
  constructor
  · refine
      { xpos := hx
        width_pos := mul_pos h.kpos ((hw.good D).pos z)
        xpos_le := hxw
        width_small := ?_
        trans_lower := ?_
        trans_upper := ?_
        bright_or_dark := dichotomy h hw hne hp hl hu
        deep := ?_
        special := ?_ }
    · exact (mul_le_mul_of_nonneg_left (hw.le D z) h.kpos.le).trans
        (h.absorb (by linarith) (by norm_num))
    · have : 2 * thin R S ≤ thin R (0.9 * S) := h.absorb (by linarith) (by linarith)
      linarith
    · exact (hu.trans (mul_le_mul_of_nonneg_left hzhi.le (by norm_num))).trans
        (h.absorb (by linarith) (by norm_num))
    · intro hd
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_left (hw.deep hd) (by linarith)).trans ?_
      rw [← mul_assoc]
      exact h.absorb (by linarith) (by linarith)
    · intro hsp
      have hy' : 2 * y ≤ 4 * thin R (0.6 * S) := by linarith [hzsp hsp]
      exact hy'.trans (h.absorb (by linarith) (by linarith))
  · intro x' y' hx' hy'
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (strip h hr hw D hz' hx' (by linarith) rfl) h.kpos.le

end TransitionBounds

public theorem rectConversion {K S : ℝ} (hK : 1 ≤ K) (hS : 100 ≤ S) :
    ∀ᶠ R in atTop, RectConversion K S R := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), rampSpec hS,
    eventually_mul_thin (by norm_num : (0 : ℝ) < 0.000005) (10 * K) zero_lt_one]
    with R hpos hw hsmall
  have h : TransitionBounds.Scale K S R := ⟨hK, hS, hpos, hsmall⟩
  intro r D x y hr hx hxw hne
  exact ⟨_, TransitionBounds.convert_rect h hr (hw r) rfl hx hxw hne⟩

end Yamabe.Surgery.ToricCorner

end OAI
