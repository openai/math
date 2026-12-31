module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Deck
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Tilt
public import OAI.NumberTheory.Langlands.Bose.Energy
import OAI.NumberTheory.Langlands.Bose.HalfLiquid

/-!
# Detector exposure integrals
-/

@[expose] public section

noncomputable section

/-!
## Lens costs and kernels
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Bose _root_.MeasureTheory

structure Aim (b : Blade) where
  R : ℝ
  S : ℝ
  R_pos : 0 < R
  gap : R * 2 < S

namespace Aim

variable {b : Blade} (g : Aim b)

def m := g.R * b.θ

lemma m_pos : 0 < g.m := mul_pos g.R_pos b.θ_pos

lemma R2_pos : 0 < g.R * 2 := mul_pos g.R_pos (by norm_num)

lemma m_lt : g.m < g.S :=
  (mul_le_mul_of_nonneg_left (b.θ_le.trans (by norm_num)) g.R_pos.le).trans_lt g.gap

lemma S_pos : 0 < g.S := g.R2_pos.trans g.gap

lemma gap_pos : 0 < g.S - g.R * 2 := sub_pos.mpr g.gap

/-- Detector mask without terminal. -/
def shade (t : Tilt) (p : Glass) := b.field g.R t p.2 p.1

/-- Offering of detector with terminal. -/
def scan (t : Tilt) (p : Glass) := max (-(g.S * p.1)) (g.shade t p)

lemma scan_terminal (t) (p) : -(g.S * p.1) ≤ g.scan t p := le_max_left ..

/-- Subtract the integral of this kernel on both versions of the detector. -/
def baseline (p : Glass) :=
  max (g.scan 0 p) 0 - max (-(g.S * p.1)) 0

/-- Seam gain on testing against left blade of strength k, at sweep position u. -/
def gain (u k : ℝ) (p : Glass) :=
  max (g.scan 0 p + u * p.1) (k * b.pulse p.2) - max (-((g.S - u) * p.1)) 0

/-- Incremental cost of replacing tilted detector by usual blade. -/
def upgrade (t : Tilt) (p : Glass) :=
  max (g.S * (b.pulse p.2 - p.1) - g.scan t p) 0

lemma baseline_nonneg (p) : 0 ≤ g.baseline p :=
  sub_nonneg.mpr (max_le_max (g.scan_terminal ..) le_rfl)

lemma gain_nonneg (u) {k} (hk : 0 ≤ k) (p) : 0 ≤ g.gain u k p := by
  unfold gain
  rw [sub_mul, neg_sub, sub_eq_add_neg (u * _), add_comm (u * _)]
  exact sub_nonneg.mpr (max_le_max (add_le_add (g.scan_terminal ..) le_rfl)
    (mul_nonneg hk (b.pulse_nonneg _)))

lemma upgrade_nonneg (t) (p) : 0 ≤ g.upgrade t p := le_max_right ..

@[fun_prop] lemma continuous_shade (t) : Continuous (g.shade t) := by
  unfold shade Blade.field Tilt.cover Tilt.clause Tilt.head Tilt.tap Tilt.root Blade.wall
  unfold Blade.F Blade.G
  fun_prop

@[fun_prop] lemma continuous_scan (t) : Continuous (g.scan t) := by unfold scan; fun_prop
@[fun_prop] lemma continuous_baseline : Continuous g.baseline := by unfold baseline; fun_prop
@[fun_prop] lemma continuous_gain (u k) : Continuous (g.gain u k) := by unfold gain; fun_prop
@[fun_prop] lemma continuous_upgrade (t) : Continuous (g.upgrade t) := by unfold upgrade; fun_prop

lemma shutter (z : ℂ) :
    Shutter (fun x => g.shade 0 (x,z)) (b.pulse z) g.m (g.R * 2) g.S := by
  simp only [shade, b.field_zero g.R_pos.le]
  exact b.shutter g.R_pos g.gap z

end Aim

namespace Blade
variable (b : Blade)

/-- Bridge triangle. -/
def wedge (a m : ℝ) (p : Glass) := triangle (a * b.pulse p.2) m p.1

lemma wedge_nonneg (a m) (p) : 0 ≤ b.wedge a m p := triangle_nonneg ..

lemma mass_wedge {a m} (ha : 0 ≤ a) (hm : 0 < m) :
    Massing film (b.wedge a m) (a^2 / (2*m) * b.power) :=
  (Massing.of_integrable b.integrable_sq).triangleProd b.measurable_pulse b.pulse_nonneg ha hm

lemma mass_diagonal {m} (hm : 0 < m) :
    Massing film (b.wedge m m) (m/2 * b.power) :=
  (b.mass_wedge hm.le hm).eq (by field_simp)

def padLeft (p : Glass) := if p.1 < 0 then 0 else b.pulse p.2
def padRight (p : Glass) := if p.1 < 0 then b.pulse p.2 else 0

end Blade

namespace Aim
variable {b : Blade} (g : Aim b) (p : Glass)

lemma gain_le {u k} (hu : u ≤ g.m) (hk : k ≤ g.m) :
    g.gain u k p ≤ g.baseline p + k * b.padLeft p +
      (b.wedge (g.m-k) (g.m-u) p - b.wedge g.m g.m p) := by
  have h := (g.shutter p.2).calibration hu hk p.1
  change max (g.scan 0 p + _) _ - _ - max (g.scan 0 p) 0 ≤ _ at h
  have hp := sub_nonneg.mpr (hu.trans g.m_lt.le)
  simp only [gain, baseline, Blade.padLeft, Blade.wedge, triangle]
  by_cases hn : p.1 < 0
  · simp only [ite_eq_left hn] at h ⊢
    rw [max_eq_left (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hp hn.le)),
      max_eq_left (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos g.S_pos.le hn.le))]
    linear_combination h
  · simp only [ite_eq_right hn] at h ⊢
    rw [max_eq_right (neg_nonpos.mpr (mul_nonneg hp (not_lt.mp hn))),
      max_eq_right (neg_nonpos.mpr (mul_nonneg g.S_pos.le (not_lt.mp hn))),
      ← mul_sub]
    linear_combination h

lemma upgrade_zero :
    g.baseline p + g.upgrade 0 p = g.S * b.padRight p + b.wedge g.S g.S p := by
  have h : max (g.scan 0 p) 0 + g.upgrade 0 p = max (g.S * (b.pulse p.2 - p.1)) 0 :=
    (g.shutter p.2).refund p.1
  rw [baseline, sub_add_eq_add_sub, h, Blade.padRight, Blade.wedge, triangle]
  split
  · rename_i hn
    rw [max_eq_left (mul_nonneg g.S_pos.le (sub_nonneg.mpr (hn.le.trans (b.pulse_nonneg _)))),
      max_eq_left (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos g.S_pos.le hn.le))]
    ring
  · rename_i hn
    rw [mul_zero, zero_add, max_eq_right (neg_nonpos.mpr
      (mul_nonneg g.S_pos.le (not_lt.mp hn))), sub_zero, mul_sub]

lemma baseline_le : g.baseline p ≤ g.S * b.padRight p + b.wedge g.S g.S p := by
  rw [← g.upgrade_zero]
  exact le_add_of_nonneg_right (g.upgrade_nonneg ..)

end Aim
end OAI.NumberTheory.Langlands.WeightMonodromy.Solar

/-!
## Tilt surcharge in detector upgrade
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Aim

open _root_.MeasureTheory Bose

variable {b : Blade} (g : Aim b)

def left (z : ℂ) := (-(g.R * 2) / (g.S - g.R * 2)) * b.pulse z

def right (e : ℝ) (z : ℂ) := b.pulse z +
  ((e / (g.S - g.R * 2)) / b.a) * b.tight z

/-- Strip surcharge kernel. -/
def bandage (e : ℝ) (p : Glass) :=
  e * (if g.left p.2 ≤ p.1 ∧ p.1 ≤ g.right e p.2 then 1 else 0)

lemma bandage_nonneg {e} (he : 0 ≤ e) (p) : 0 ≤ g.bandage e p := by
  unfold bandage; split <;> positivity

/-- Upper bound in plate mass units, before dividing by measure weight.
In the S-limit this tends to e times the charge. -/
def repair (e : ℝ) :=
  e * (b.charge +
    (e / b.a * (∫ z, b.tight z ∂slice) + g.R * 2 * b.charge) / (g.S - g.R * 2))

lemma massing_bandage {e} (he : 0 ≤ e) : Massing film (g.bandage e) (g.repair e) := by
  have h : Massing slice b.pulse b.charge := .of_integrable b.integrable_pulse
  have hl : Massing slice g.left _ := h.scale _
  have hr : Massing slice (g.right e) _ := h.add ((Massing.of_integrable b.integrable_tight).scale _)
  refine ((hl.corridor hr ?_ ?_ ?_).scale e).eq ?_
  · unfold left; fun_prop
  · unfold right; fun_prop
  · intro z
    have hp := g.gap_pos
    have ha := b.a_pos
    exact (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr g.R2_pos.le) hp.le)
      (b.pulse_nonneg z)).trans (add_nonneg (b.pulse_nonneg z)
        (mul_nonneg (by positivity) (b.tight_nonneg z)))
  · unfold repair; ring

lemma upgrade_le {t e} (ht : Tilt.Safe t) (he : 0 ≤ e) (hfee : t.tax + t.drop ≤ e)
    (p) : g.upgrade t p ≤ g.upgrade 0 p + g.bandage e p := by
  have hy : g.scan 0 p ≤ g.scan t p + e := by
    unfold scan
    rw [← max_add_add_right]
    refine max_le_max (le_add_of_nonneg_right he) ?_
    rw [← sub_le_iff_le_add]
    refine (sub_le_sub_left hfee _).trans ?_
    rw [← sub_sub]
    exact ht.cover_lo ..
  refine ((g.shutter p.2).penalty he (g.scan_terminal ..) hy).trans ?_
  refine add_le_add le_rfl ?_
  split
  · rename_i h
    unfold bandage
    rw [ite_eq_left, mul_one]
    refine ⟨?_, h.2.2.trans ?_⟩
    · rw [left, div_mul_eq_mul_div]
      exact h.2.1
    · rw [right, div_mul_eq_mul_div _ b.a, mul_div_assoc]
      refine add_le_add le_rfl (le_mul_of_one_le_right (div_nonneg he g.gap_pos.le) ?_)
      rw [b.tight_pulse_pos h.1, b.radius h.1, one_le_div b.a_pos]
      exact (b.pulse_pos_iff.mp h.1).1.1.le
  · exact g.bandage_nonneg he _

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Aim

/-!
## Exposure comparison after phase-space integration
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Bose _root_.MeasureTheory Set Filter Topology

variable [BetaAPI]

lemma integrable_off_zero {f : Space → ℝ} (mf : Measurable f)
    (hf : f =ᶠ[𝓝 0] 0) (c : ℝ) (hc : ∀ p, |f p| ≤ c) :
    Integrable f liquid3 := by
  let s := {p | f p = 0}
  have ms : MeasurableSet s := measurableSet_eq_fun mf measurable_const
  have hi : Integrable (sᶜ.indicator (fun _ => c)) liquid3 :=
    (integrable_indicator_iff ms.compl).mpr (integrableOn_const (BetaAPI.finite hf))
  refine hi.mono' mf.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  by_cases h : f p = 0
  · simp [indicator, s, h]
  simpa [indicator, s, h] using hc p

variable {T d : ℝ}

namespace Blade

open Analysis.Langlands

variable (b : Blade)

def fund := amount b.pulse / 2

lemma integrable_liquid : Integrable (fun p : Space => b.pulse p.snd) liquid3 := by
  refine integrable_off_zero (by fun_prop) ?_ (2*b.a)
    (fun p => by rw [abs_of_nonneg (b.pulse_nonneg _)]; exact b.pulse_le_two _)
  have hc : Continuous (fun p : Space => Square.D p.snd) := by fun_prop
  filter_upwards [(hc.tendsto 0).eventually
    (gt_mem_nhds (show Square.D (0 : Space).snd < b.a by simpa using b.a_pos))]
    with p hp
  exact le_antisymm (not_lt.mp fun h => hp.not_ge
    ((b.pulse_pos_iff.mp h).1.1.le.trans (b.radius h).ge)) (b.pulse_nonneg _)

lemma pad_deck (ht : 0 < T) (hd : 0 < d) :
    Deck T d b.padLeft (T*b.fund) ∧ Deck T d b.padRight (T*b.fund) := by
  have hmem : Measurable (fun p : Space => p.fst) := by fun_prop
  have e (p : Space) : (lens T p).1 < 0 ↔ 0 < p.fst := by
    rw [lens_fst, neg_neg_iff_pos, mul_pos_iff_of_pos_left ht]
  have hl := half_liquid3 b.integrable_liquid
  have hr : (∫ p, if 0 < p.fst then b.pulse p.snd else 0 ∂liquid3) = b.fund := by
    simp_rw [← not_le, ite_not]
    simpa [fund, amount] using liquidDensity.step even_liquidDensity (f := fun _ => 0)
      (integrable_zero ..) b.integrable_liquid
  constructor
  · have el (p : Space) : b.padLeft (lens T p) =
        if p.fst ≤ 0 then b.pulse p.snd else 0 := by
      simp only [padLeft, (e p).trans (not_le.symm), ite_not, lens_snd]
    refine deck_of_liquid ht hd (fun p => ?_) ?_ ?_
    · unfold padLeft; split; exacts [le_rfl, b.pulse_nonneg _]
    · simp_rw [Function.comp_def, el]
      exact b.integrable_liquid.indicator (measurableSet_le hmem (measurable_const (a:=0)))
    · simp_rw [el, hl]; exact le_rfl
  · have er (p : Space) : b.padRight (lens T p) =
        if 0 < p.fst then b.pulse p.snd else 0 := by
      simp only [padRight, e, lens_snd]
    refine deck_of_liquid ht hd (fun p => ?_) ?_ ?_
    · unfold padRight; split; exacts [b.pulse_nonneg _, le_rfl]
    · simp_rw [Function.comp_def, er]
      exact b.integrable_liquid.indicator (measurableSet_lt (measurable_const (a:=0)) hmem)
    · simp_rw [er, hr]; exact le_rfl

end Blade

namespace Aim
variable {b : Blade} (g : Aim b)

/-- Detector baseline charge (unscaled). -/
def anchor (T d : ℝ) := ∫ p, g.baseline (lens T p) ∂beta d

private lemma deck_aux (ht : 0 < T) (hd : 0 < d) :
    Deck T d (fun p => g.S * b.padRight p + b.wedge g.S g.S p)
      (g.S * (T*b.fund) + g.S/2*b.power) :=
  ((b.pad_deck ht hd).2.scale g.S_pos.le).add <|
    (b.mass_diagonal g.S_pos).deck (b.wedge_nonneg _ _) ht hd

lemma baseline_deck (ht : 0 < T) (hd : 0 < d) :
    Deck T d g.baseline (T*g.anchor T d) :=
  ((g.deck_aux ht hd).mono g.continuous_baseline.measurable g.baseline_nonneg g.baseline_le).readout

lemma upgrade_deck {t e} (hs : Tilt.Safe t) (he : 0 ≤ e) (hfee : t.tax + t.drop ≤ e)
    (ht : 0 < T) (hd : 0 < d) :
    Deck T d (g.upgrade t) (T * (g.S * b.fund - g.anchor T d) +
      (g.S/2 * b.power + g.repair e)) := by
  have ha : Deck T d (fun p => -g.baseline p) (-(T*g.anchor T d)) :=
    (g.baseline_deck ht hd).neg
  have h := (ha.add (g.deck_aux ht hd)).add
    ((g.massing_bandage he).deck (g.bandage_nonneg he) ht hd)
  refine (h.mono (g.continuous_upgrade t).measurable (g.upgrade_nonneg _) ?_).trans
    (le_of_eq (by ring))
  intro p
  rw [← g.upgrade_zero, neg_add_cancel_left]
  exact g.upgrade_le hs he hfee p

end Aim

/-- Powered calibration target. -/
def bill (v u k m : ℝ) :=
  (m-k)^2 / (2*(m-u)) * v - m/2 * v

namespace Aim
variable {b : Blade} (g : Aim b)

/-- Active-detector upper. Depth first, then overall connector scale. -/
lemma calibration {u k c} (hu : u < g.m) (hk : 0 ≤ k) (hk' : k ≤ g.m)
    (hc : bill b.power u k g.m < c) :
    ∀ᶠ T in atTop, ∀ᶠ d in atTop,
      Deck T d (g.gain u k) (T * (g.anchor T d + k*b.fund) + c) := by
  have h := ((b.mass_wedge (sub_nonneg.mpr hk') (sub_pos.mpr hu)).sub
    (b.mass_diagonal g.m_pos)).eventually_deck hc
  filter_upwards [h, eventually_gt_atTop 0] with T h ht
  filter_upwards [h, eventually_gt_atTop 0] with d h hd
  have ha := ((g.baseline_deck ht hd).add ((b.pad_deck ht hd).1.scale hk)).add h
  exact (ha.mono (g.continuous_gain u k).measurable (g.gain_nonneg u hk)
    (fun p => g.gain_le p hu.le hk')).trans (le_of_eq (by ring))

end Aim

omit [BetaAPI] in
lemma tendsto_bill (v u k : ℝ) :
    Tendsto (bill v u k) atTop (𝓝 ((u/2-k)*v)) := by
  have h : Tendsto (fun m => (u/2-k)*v + ((u-k)^2*v/2)/(m-u))
      atTop (𝓝 ((u/2-k)*v + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right
      atTop (-u) tendsto_id))
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop u] with m hm
  have hp := sub_pos.mpr hm
  unfold bill
  field_simp
  ring

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
