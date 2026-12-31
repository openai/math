module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Tree.Plan
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Peak
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Tree.Leaf
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Waterfall.Tactic

/-!
# Tight leaf tail

Extend precision all the way to width (up to slack), using high segments.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Tree

open NumberField MT Chain
open Real hiding Angle

public lemma V_Q (R : ℝ) : V Q R 1 = log R := by
  have : rootDiscr Q = 1 := by
    rw [rootDiscr_def, discr_eq_discr_of_ringEquiv Q LField.botEquiv]
    simp
  rw [V, this, log_one, add_zero, add_zero]

lemma half_two : (1:ℝ)/2 ≤ log 2 := by
  have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  linarith

namespace Node

variable {W : Web} {p : Plan W Q} (t : Node p)

structure TightLow : Prop where
  low : t.Low
  high : p.S.High
  v : p.v = r W
  extra : p.T = A*p.v
  surcharge : p.N = (r W)^7
  long : (r W)^3 ≤ p.D

def cuts (W : Web) := ⌈ (r W)^2 / W.L ⌉₊
def bits (W : Web) := ⌈2*W.L⌉₊
abbrev pad (W : Web) := A*r W
def periods (W : Web) := ⌈ pad W/8/W.L ⌉₊

abbrev wave := 10^6*(t.k:ℝ)
abbrev hi := t.s + log t.wave
abbrev lo := t.hi - periods W*W.L
abbrev light := 100 * (t.k:ℝ)^3 * t.H
abbrev quota := cuts W*W.L + 1 + t.farm.u

abbrev peak : Peak W where
  toFarm := t.farm
  t := cuts W
  bits := bits W
  b := periods W
  w := pad W
  r := exp (-t.s)
  I := .Ico t.lo t.hi
  f := toll W Q t.lo t.hi t.light t.quota

namespace TightLow

variable {t} (h : t.TightLow)
include h

lemma atlas :
    (t.Deck ∧ t.root ≤ W.R^128 ∧ log t.k ≤ 256 * r W) ∧
    p.v = r W ∧
    p.T = A*p.v ∧ p.N = (r W)^7 ∧ (r W)^3 ≤ p.D ∧
    Q.d = 1 ∧
    (cuts W : ℝ) ∈ Set.Icc ((r W)^2/W.L) ((r W)^2/W.L + 1) ∧
    (bits W : ℝ) ∈ Set.Icc (2*W.L) (2*W.L+1) ∧
    (periods W : ℝ) ∈ Set.Icc (pad W/8/W.L) (pad W/8/W.L + 1) := by
  have ceil (x : ℝ) (hx : 0 ≤ x) : (⌈x⌉₊:ℝ) ∈ Set.Icc x (x+1) :=
    ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one hx).le⟩
  exact ⟨h.low.data,h.v,h.extra,h.surcharge,h.long,d_Q,
    ceil _ (by waterfall [h.low.data]),
    ceil _ (by waterfall [h.low.data]),
    ceil _ (by waterfall [h.low.data])⟩

lemma wave_pos : 0 < t.wave := by waterfall [h.atlas]

lemma wave_log : log t.wave ≤ 300*r W := by
  rw [wave, Real.log_mul (by norm_num) (ne_of_gt (by waterfall [h.atlas]))]
  waterfall [h.atlas, log_le_self (show (0:ℝ) ≤ 10^6 by norm_num)]

lemma bits_cover : (W.p:ℕ) ≤ 2^bits W := by
  suffices ((W.p:ℕ):ℝ) ≤ 2^bits W by exact_mod_cast this
  rw [← log_le_log_iff, log_pow]
  · waterfall [h.atlas, half_two] unfold [Web.L]
  · exact_mod_cast W.p.2.pos
  · positivity

lemma small : t.J ≤ Slots.radial (exp (-t.s)) (2*exp (-t.s)) := by
  apply h.low.1.clip.sub.trans
  rw [Slots.radial, Real.log_mul (by norm_num) (exp_ne_zero _), log_exp]
  exact Band.Ico_mono (by waterfall [h.atlas, half_two]) (by waterfall [])

lemma wide :
    Slots.radial (exp (-t.s) / t.wave) (6*exp (-t.s)) ≤ t.peak.I := by
  rw [Slots.radial, Real.log_mul (by norm_num) (exp_ne_zero _),
    Real.log_div (exp_ne_zero _) h.wave_pos.ne', log_exp]
  apply Band.Ico_mono
  · waterfall [h.atlas, h.wave_log, log_le_self (show (0:ℝ) ≤ 6 by norm_num)]
  · waterfall []

lemma lt : t.lo < t.hi := by waterfall [h.atlas]

lemma kw : 4*(t.k:ℝ)+1 ≤ exp (pad W) :=
  le_trans (show _ ≤ t.wave by waterfall [h.atlas])
    ((log_le_iff_le_exp h.wave_pos).mp (by waterfall [h.atlas, h.wave_log]))

lemma valid : t.peak.Valid where
  toOpen := h.low.1.openFarm
  k_ge := by waterfall [h.atlas]
  high := h.high
  reps := h.low.1.digit.weaken (by waterfall [h.atlas])
  pad := (h.low.1.reps _).weaken (by waterfall [h.atlas])
  digits := by waterfall [h.atlas]
  bits := h.bits_cover
  r_pos := exp_pos _
  small := h.small
  wide := h.wide
  span := by
    change (Band.Ico t.lo t.hi : Band Q.G).span ≤ _
    rw [Band.span, Band.left_Ico h.lt, Band.right_Ico h.lt]
    waterfall []
  quote :=
    h.high.wide t.lo t.hi t.light t.quota h.lt ⟨_, sub_sub_cancel _ _⟩
      (by waterfall [h.atlas]) (by waterfall [h.atlas])
  w_ge := by waterfall [h.atlas]
  gate_w := by waterfall [h.atlas]
  k_w := h.kw
  bit_w := by waterfall [h.atlas]
  gap := by waterfall [h.atlas] unfold [Peak.q]
  cap := by waterfall [h.atlas] unfold [Peak.q]

lemma toll_le :
    t.peak.f ≤ (r W)^3/100*(t.k:ℝ)*t.u/W.c := by
  have height : exp t.hi = t.u * t.wave := by rw [hi, exp_add, exp_log h.wave_pos]
  change toll .. ≤ _
  rw [toll, min_eq_left (by waterfall [h.atlas]), div_one]
  waterfall [h.atlas, height, exp_pos t.lo, log_nonneg (show (1:ℝ) ≤ 4 by norm_num),
    log_le_self (show (0:ℝ) ≤ 4 by norm_num)]

lemma loss :
    t.peak.loss ≤ (r W)^4*(t.k:ℝ)*t.u/W.c := by
  waterfall [h.atlas, h.toll_le, h.low.1.layer]
    unfold [Peak.loss, Peak.bitFee, Peak.padFee, Peak.pieceFee, Peak.per,
      Peak.light, Peak.shield, Chain.gap, bill, chi]

lemma high_base : t.peak.base ≤ t.base := by
  waterfall [h.atlas, h.low.length] unfold [Peak.base]

lemma room : t.base ≤ t.prec := by
  waterfall [h.atlas, h.low.length, h.low.1.prec]

lemma length : ((t.prec-t.base:ℕ):ℝ) ≤ t.k*(r W)^2 := by
  rw [Nat.cast_sub h.room]
  waterfall [h.atlas, h.low.length, h.low.1.prec]

lemma tight [FineWeb W] (farm : Farm.API) (peakKit : Peak.API) : t.Served := by
  let w := t.width - 1 - t.farm.u
  have rows (j : ℕ) (hb : t.base ≤ j) (he : j ≤ t.prec) :
      t.farm.Plan j (j+1) w t.peak.loss := by
    have plan := peakKit _ h.valid j (h.high_base.trans hb)
    exact plan.weaken (by waterfall [h.atlas, h.low.1.prec, he]) le_rfl
  have count : ((t.prec-t.base:ℕ):ℝ) ≤ exp t.farm.u :=
    h.length.trans ((show _ ≤ t.X^5000 by waterfall [h.atlas]).trans h.low.1.openFarm.count)
  have tail := Segment.concat_range (pos := (t.base + ·))
    (fun i hi => rows (t.base+i) (by omega) (by omega)) count
  simp only [Nat.add_zero, Nat.add_sub_of_le h.room, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, w, sub_add_cancel] at tail
  have trunk := (h.low.trunk farm).relax (w' := t.width-1) (by waterfall [h.atlas]) le_rfl
  exact (trunk.concat tail).weaken (sub_add_cancel ..).le
    (by waterfall [h.atlas, h.loss, h.length])

end TightLow
end Node

public lemma tight (farm : Farm.API) (peak : Peak.API) : Tight := by
  intro W _ p high pieces extra surcharge long t h low
  refine Node.TightLow.tight ⟨⟨h, low⟩, high, ?_, extra, surcharge, long⟩ farm peak
  rw [Plan.v, pieces, V_Q]

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Tree
