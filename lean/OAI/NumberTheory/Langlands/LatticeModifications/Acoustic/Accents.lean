module

public import OAI.NumberTheory.Langlands.LatticeModifications.Frac
public import OAI.NumberTheory.Langlands.LatticeModifications.Rows
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Palette
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Polarization length accounting

Support for semantic interpretation of chip widths: the length paid,
using **actual rates** of every worker row (not scanner), summed against
recut and variant-resolved clocks. In particular exact proportions even
with rational rates, and explicit bounds vs target width.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Acoustic

open Real Filter Topology

variable {Leg : Type} [Fintype Leg] (c : ClockData Leg) (x : Chip) (m : Micro)
  (u : WorkerSet)

/-- Actual (displayed rate) × amplitude × exponential recut factor,
for any worker row with recut j indexed by w (independent of variant and summand). -/
def paid (w : m.Worker) (j : m.Recut) : ℝ :=
  m.wt (c.workerW x m w j) * m.workerAmp * exp (-j)

lemma paid_range (w : m.Worker) (j : m.Recut) :
    let z := c.variantWidth x m w * m.prob j
    z ≤ paid c x m w j ∧ paid c x m w j ≤ z * (1 + exp (-m.M)) := by
  dsimp [paid]
  rw [← c.workerW_width]
  have hw := c.workerW_pos x m w j
  constructor
  · gcongr
    exact m.le_wt hw
  · calc
      _ ≤ (c.workerW x m w j * (1 + exp (-m.M))) * m.workerAmp * exp (-j) := by
        gcongr
        exact m.wt_le hw
      _ = _ := by ring

/-- Actual worker width per summand for worker set u. -/
def width : ℝ :=
  (∑ w : m.Worker with u w.1, ∑ j, paid c x m w j) * Fintype.card c.Variant

theorem width_range :
    x.width * u.widthAt m ≤ width c x m u ∧
    width c x m u ≤ x.width * u.widthAt m * (1 + exp (-m.M)) := by
  have hf : ∑ w : m.Worker with u w.1, m.frac w = u.widthAt m := Finset.sum_filter ..
  have zn : (∑ w : m.Worker with u w.1, ∑ j : m.Recut, c.variantWidth x m w * m.prob j) *
      Fintype.card c.Variant = x.width * u.widthAt m := by
    have zp : ∑ j : m.Recut, m.prob j = 1 := by
      rw [← m.sum_prob]
      exact Finset.sum_attach ..
    simp only [← Finset.mul_sum, zp, mul_one, ClockData.variantWidth,
      div_eq_mul_inv, ← Finset.sum_mul, hf]
    have : 0 < Fintype.card c.Variant := Fintype.card_pos
    rw [← div_eq_mul_inv, div_mul_cancel₀ _ (by positivity)]
  rw [← zn]
  constructor
  · unfold width
    gcongr
    exact (paid_range ..).1
  · rw [mul_right_comm _ _ (1 + exp (-m.M))]
    unfold width
    gcongr
    simp_rw [Finset.sum_mul]
    gcongr
    exact (paid_range ..).2

private lemma mean (t : c.Color) (i : c.Jump) :
    ∑ v, c.len (c.variantColor t v) i = Fintype.card c.Variant * c.len t i := by
  rw [show (Fintype.card c.Variant : ℝ) * c.len t i = ∑ _v : c.Variant, c.len t i by simp]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type,
    ClockData.variantColor]
  rw [add_right_inj, add_left_inj]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [Fintype.sum_bool]
  rw [add_comm, c.len_wiggle_sum, two_mul]

variable {c} (h : Chassis c)

/-- Total folded length contribution of the worker rows, in one summand,
at any jump (possibly dummy). -/
def paidLength (s : c.Summand) (t : c.Color) (i : c.Jump) : ℝ :=
  ∑ w : m.Worker with u w.1, ∑ j : m.Recut, ∑ v : c.Variant,
    let row : h.Row m (some w) := (v,s,j)
    m.M ^ 2 * (h.rate x m _ row).val * x.leafAmp m (some w) *
      exp ((c.variantColor t (h.variant m _ row)) i - h.shift m _ row)

/-- Width interpretation. `paidLength` thus
yields precisely `width` times the clock length per jump, before
applying the linear rule forming polarization. -/
theorem paidLength_eq (s : c.Summand) (t : c.Color) (i : c.Jump) :
    paidLength x m u h s t i = width c x m u * c.len t i := by
  rw [width, mul_assoc, ← mean]
  unfold paidLength
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  change m.wt (c.workerW x m w j) * m.workerAmp *
    exp ((c.variantColor t v) i - j) = _
  rw [paid, ClockData.len, sub_eq_add_neg, exp_add]
  ring

variable {I : Type*} {U : UFrame I} {ms : I → Micro}

private theorem err (hm : BigMicro U ms) :
    Tendsto (fun i => 1 + exp (-(ms i).M)) U.f (𝓝 1) := by
  simpa [Function.comp_def] using (tendsto_exp_neg_atTop_nhds_zero.comp hm).const_add (1:ℝ)

theorem length_tends (hm : BigMicro U ms) (s : c.Summand)
    {t : I → c.Color} {t₀ : c.Color} (ht : Tendsto t U.f (𝓝 t₀)) (j : c.Jump) :
    Tendsto (fun i => paidLength x (ms i) u h s (t i) j) U.f
      (𝓝 (x.width * u.width * c.len t₀ j)) := by
  simp only [paidLength_eq, ClockData.len]
  refine Tendsto.mul ?_ (((continuous_apply _).tendsto t₀).comp ht).rexp
  have l := (u.tendsto_widthAt hm).const_mul x.width
  have r := l.mul (err hm)
  rw [mul_one] at r
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le l r
    (fun _ => (width_range ..).1) (fun _ => (width_range ..).2)

/-- Scanner rows give vanishing width (per row; there are fixed finitely many). -/
theorem scanner (hm : BigMicro U ms) (r : h.ScannerRow) :
    Tendsto (fun i => (ms i).M ^ 2 * (h.rate x (ms i) none r).val * x.leafAmp (ms i) none)
      U.f (𝓝 0) := by
  change Tendsto (fun i => (ms i).wt _ * x.amp (ms i)) _ _
  have z : Tendsto (fun i => h.target x (ms i) none r * x.amp (ms i)) U.f (𝓝 0) := by
    rcases r with a|(_|b) <;>
      simp only [Chassis.target, Chip.smoothW, Chip.oscW, Chip.detW,
        div_mul_cancel₀ _ (x.amp_pos _).ne']
    · exact (tendsto_rpow_neg_atTop (by norm_num)).comp hm.lg
    · exact (tendsto_rpow_neg_atTop (by norm_num)).comp hm
    · exact (tendsto_rpow_neg_atTop (by norm_num)).comp hm.lg
  have zz := z.mul (err hm)
  rw [zero_mul] at zz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le z zz ?_ ?_
  · intro i
    exact mul_le_mul_of_nonneg_right ((ms i).le_wt (by positivity)) (by positivity)
  · intro i
    dsimp only
    rw [mul_right_comm _ _ (1 + _)]
    exact mul_le_mul_of_nonneg_right ((ms i).wt_le (by positivity)) (by positivity)

end Acoustic

end OAI.NumberTheory.Langlands.LatticeModifications
