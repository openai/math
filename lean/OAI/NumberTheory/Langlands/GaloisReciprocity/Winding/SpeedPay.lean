module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Paying
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Payment

/-!
# Payment from pointwise charging at clip speed

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections _root_.MeasureTheory Real

/-- Charge on every symmetric strike interval. -/
structure Under (f : ℝ → ℝ) (b : ℝ) : Prop where
  interval (a b) : IntervalIntegrable f volume a b
  le (a) : 0 ≤ a → (∫ z in (-a)..a, f z) ≤ b

lemma Under.mono {f b b'} (h : Under f b) (hb : b ≤ b') :
    Under f b' :=
  ⟨h.interval, fun _ ha => (h.le _ ha).trans hb⟩

variable {K : GField} {b : ℝ} {I : FBand b} {a κ w : ℝ}

lemma sel_lip (hk : 0 ≤ κ) (z) {t u : ℝ} (htu : t ≤ u) :
    sel κ z u - sel κ z t ≤ (u - t) / κ := by
  have : 0 ≤ (u-t) / κ := div_nonneg (sub_nonneg.mpr htu) hk
  have e : (u-z)/κ - (t-z)/κ = (u-t)/κ := by ring
  unfold sel
  grind

lemma clip_eligible {c : K.G → ℝ} (hc : 0 ≤ c) (ha : ∀ i, c i ≤ a)
    (hk : 0 ≤ κ) (hw : (coat I c).mass ≤ w) (z) :
    Eligible I w (I.upper * a / κ) c (clip c κ z) where
  mass := by rwa [← Profile.mass_sum]
  nonneg _ _ := (clip_mem hc ..).1
  le _ _ := (clip_mem hc ..).2
  mono := monotone_clip hc hk z
  lip i t u htu := by
    rw [clip,clip,← mul_sub]
    have := mul_le_mul (ha i) (sel_lip hk z htu)
      (sub_nonneg.mpr (sel_monotone hk z htu)) ((hc i).trans (ha i))
    refine (mul_le_mul_of_nonneg_left this I.upper_pos.le).trans_eq ?_
    ring

variable {R : Arith} [R.Coherent] {v : R.Place} {s : Arith.Specialization v}
    {p : Nat.Primes} {X Y : R.Bundle} {P : (K : GField) → Profile K.G → X.Cut}

lemma Shelf.payment {M : K.G → Score2 Y.Cut} {c : K.G → ℝ}
    (h : Shelf p s X w P)
    (hc : 0 ≤ c) (ha : ∀ i, c i ≤ a) (hk : 0 ≤ κ)
    (hw : (coat I c).mass ≤ w) (hI : I.len ≤ logPrime p)
    {q : (X.tensor Y).Cut → ℝ}
    (hp : Paying X Y (P K) M s.loss q (logPrime p) w (I.upper * a / κ))
    {d} (hu : Under (fun z => q (⨆ i, strike X Y (P K) I M c κ z i)) d) :
    Payment s X Y (P K) I M c κ d := by
  obtain ⟨_,hl,hp'⟩ := h.loss K
  have hm := (StampLoss.total hl hp' hI).matrix hw
  refine ⟨_,hu.interval,hu.le,fun z => ?_⟩
  refine le_trans ?_ (hp I hI (clip_eligible hc ha hk hw z)).pays
  rw [← integral_const_mul]
  refine (integral_congr_ae (.of_forall fun t => ?_)).le
  rw [show (fun i => clip c κ z i t) = sel κ z t • c from funext fun i => mul_comm ..]
  exact (hm.eval_zero hc (sel_mem ..)).symm

lemma toll_bound {d e c l : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hc : 0 ≤ c) (hl : 0 ≤ l) (hI : I.len ≤ log 2)
    (ha : 0 ≤ a) (hk : 0 ≤ κ) (hw : w ≤ 2 * (I.len * a)) :
    w * (d * (c * (I.upper * a / κ) * l / √e) / √e) ≤
      fare (4 * c * l) I a κ (d/e) := by
  have hi : I.upper ≤ 2 * I.lower := by
    change exp I.hi ≤ 2 * exp I.lo
    rw [← exp_log (by norm_num : (0:ℝ) < 2), ← exp_add]
    exact exp_le_exp.mpr (sub_le_iff_le_add.mp hI)
  have := I.upper_pos
  have := I.len_pos
  calc
    _ ≤ 2 * (I.len * a) * (d * (c * (2 * I.lower * a / κ) * l / √e) / √e) := by
      gcongr
    _ = _ := by
      unfold fare
      rw [← mul_div_assoc d, div_div, mul_self_sqrt he]
      ring

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
