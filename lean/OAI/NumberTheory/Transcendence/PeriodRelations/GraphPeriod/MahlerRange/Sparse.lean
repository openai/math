module

public import OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.MahlerRange.Ordinary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Small values for sparse polynomials

An elementary power-law bound on the measure of the set where a trigonometric
polynomial has norm < ε. Crucially, the bound only depends on the number of
terms and one nonzero coefficient (not on the frequencies).

Induct by differencing against translates:

* The squared measure is an average over shifts h of measures of double
  small-value sets.
* On these sets the difference (lower complexity) is small too.
* Away from a small set of shifts we control the new distinguished coefficient.

No attempt to optimize the exponent.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.MahlerRange
open MeasureTheory LPoly

attribute [local instance] torusProb
local notation "𝕋" => UnitAddCircle

def ch (k : ℤ) (t : 𝕋) : ℂ := toUnit (k • t)

lemma norm_ch (k : ℤ) (t : 𝕋) : ‖ch k t‖ = 1 := norm_toUnit _

lemma ch_add (k : ℤ) (t u : 𝕋) : ch k (t+u) = ch k t * ch k u := by
  rw [ch, smul_add, toUnit_add]; rfl

lemma continuous_ch (k : ℤ) : Continuous (ch k) :=
  Units.continuous_val.comp (continuous_toUnit.comp (by fun_prop))

open Real in
lemma chord (t : 𝕋) : 4 * ‖t‖ ≤ ‖(toUnit t : ℂ) - 1‖ := by
  obtain ⟨x,hx,rfl⟩ : ∃ x : ℝ, x ∈ Set.Ico (-(1/2)) (-(1/2) + 1) ∧ ↑x = t :=
    ⟨(AddCircle.equivIco (1 : ℝ) (-(1/2)) t).val, (AddCircle.equivIco (1 : ℝ) (-(1/2)) t).property, AddCircle.coe_equivIco⟩
  have hx' : |x| ≤ 1/2 := abs_le.mpr ⟨hx.1, by linarith [hx.2]⟩
  have h : |π*x| ≤ π/2 := by
    rw [abs_mul, abs_of_pos pi_pos]; nlinarith [pi_pos]
  have hh := mul_abs_le_abs_sin h
  rw [abs_mul, abs_of_pos pi_pos, ← mul_assoc, div_mul_cancel₀ _ pi_ne_zero] at hh
  rw [coe_toUnit_mk,
    show 2*(π : ℂ)*Complex.I*x = Complex.I*(↑(2*(π*x)) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ (by norm_num),
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have : ‖(x : 𝕋)‖ ≤ |x| := QuotientAddGroup.norm_mk_le_norm
  linarith

lemma shifts {i j : ℤ} (hij : i ≠ j) (u : ℝ) (hu : 0 ≤ u) :
    ∃ B : Set 𝕋, MeasurableSet B ∧ volume.real B ≤ u ∧
      ∀ h ∉ B, u ≤ ‖ch i h - ch j h‖ := by
  have mp : MeasurePreserving (fun h : 𝕋 => (i-j) • h) :=
    mp_surj (by fun_prop) (smul_add _) (fun t => ⟨_, DivisibleBy.div_cancel t (sub_ne_zero.mpr hij)⟩)
  refine ⟨_ ⁻¹' Metric.closedBall 0 (u/4), measurableSet_closedBall.preimage mp.measurable,
    ?_, ?_⟩
  · rw [mp.measureReal_preimage measurableSet_closedBall.nullMeasurableSet, Measure.real,
      AddCircle.volume_closedBall, ENNReal.toReal_ofReal (by positivity)]
    exact (min_le_right _ _).trans (by linarith)
  · intro h hh
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, not_le] at hh
    have he : ch i h = ch (i-j) h * ch j h := by
      rw [ch, ch, ch, ← Units.val_mul, ← toUnit_add, ← add_smul, sub_add_cancel]
    rw [he, ← sub_one_mul, norm_mul, norm_ch, mul_one]
    exact le_trans (by linarith) (chord ((i-j) • h))

lemma shift_bound {S B : Set 𝕋} (hS : MeasurableSet S) (hB : MeasurableSet B)
    {r : ℝ} (hr : 0 ≤ r) (hh : ∀ h ∉ B, volume.real {x | x ∈ S ∧ x+h ∈ S} ≤ r) :
    (volume.real S)^2 ≤ r + volume.real B := by
  have mp := measurePreserving_prod_add (volume : Measure 𝕋) volume
  let T := (fun z : 𝕋 × 𝕋 => (z.1,z.1+z.2)) ⁻¹' (S ×ˢ S)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [sq, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]
  calc
    _ = (volume.prod volume) T :=
      ((mp.measure_preimage (hS.prod hS).nullMeasurableSet).trans (Measure.prod_prod ..)).symm
    _ ≤ ∫⁻ h, ENNReal.ofReal r + B.indicator (fun _ => 1) h := by
      rw [Measure.prod_apply_symm ((hS.prod hS).preimage mp.measurable)]
      refine lintegral_mono fun h => ?_
      by_cases hb : h ∈ B
      · rw [Set.indicator_of_mem hb]
        exact le_trans prob_le_one le_add_self
      · rw [Set.indicator_of_notMem hb, add_zero, ← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal (hh h hb)
    _ = _ := by
      rw [lintegral_add_left measurable_const, lintegral_indicator hB,
        ENNReal.ofReal_add hr measureReal_nonneg, ofReal_measureReal]
      simp

/-- Scale exponent for the sparse-polynomial estimate (with n other terms). -/
def power : ℕ → ℕ
  | 0 => 1
  | n+1 => 2 * power n + 3

lemma power_pos (n : ℕ) : 0 < power n := by
  cases n <;> rw [power] <;> omega

variable {ι : Type*}

/-- Small values estimate, relative to the distinguished coefficient. -/
lemma sparse_aux (k : ℤ) (e : ι → ℤ) (s : Finset ι) (he : ∀ i ∈ s, k ≠ e i)
    (a : ℂ) (c : ι → ℂ) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1/2) :
    volume.real {x | ‖a * ch k x + ∑ i ∈ s, c i * ch (e i) x‖ < ‖a‖ * t^(power s.card)} ≤
      2*t := by
  classical
  induction s using Finset.induction_on generalizing a c t with
  | empty =>
    have hf : ¬ ‖a‖ < ‖a‖ * t :=
      not_lt.mpr (mul_le_of_le_one_right (by positivity) (by linarith))
    simp [power, norm_ch, hf, ht.le]
  | @insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj]
    let f (x) := a * ch k x + ∑ i ∈ insert j s, c i * ch (e i) x
    let D := power s.card
    let S := {x | ‖f x‖ < ‖a‖ * t ^ (2*D+3)}
    have hf : Continuous f := (continuous_const.mul (continuous_ch _)).add
      (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_ch _))
    have hS : MeasurableSet S := (isOpen_lt hf.norm continuous_const).measurableSet
    rw [power]
    change volume.real S ≤ 2*t
    obtain ⟨B,hB,hBm,hgood⟩ := shifts (he j (Finset.mem_insert_self ..)) (t^2) (by positivity)
    apply le_of_sq_le_sq _ (by positivity)
    refine le_trans (shift_bound hS hB (r := 2*t^2) (by positivity) ?_) (by nlinarith)
    intro h hb
    let b (l) := ch l h - ch (e j) h
    specialize ih (fun i hi => he i (Finset.mem_insert_of_mem hi))
      (a*b k) (fun i => c i * b (e i)) (t^2) (by positivity) (by nlinarith)
    refine le_trans (measureReal_mono ?_) ih
    intro x hx
    have heq :
        a * b k * ch k x + ∑ i ∈ s, (c i * b (e i)) * ch (e i) x =
        f (x+h) - f x * ch (e j) h := by
      rw [show (∑ i ∈ s, c i * b (e i) * ch (e i) x) =
          ∑ i ∈ insert j s, c i * b (e i) * ch (e i) x by rw [Finset.sum_insert hj]; simp [b]]
      unfold f
      rw [add_mul, Finset.sum_mul, add_sub_add_comm, ← Finset.sum_sub_distrib]
      congr 1
      · rw [ch_add]; unfold b; ring
      · exact Finset.sum_congr rfl fun i _ => by rw [ch_add]; unfold b; ring
    rw [Set.mem_ofPred, heq]
    calc
      _ ≤ ‖f (x+h)‖ + ‖f x‖ := by
        simpa [norm_ch] using norm_sub_le (f (x+h)) (f x * ch (e j) h)
      _ < 2 * (‖a‖ * t^(2*D+3)) := by rw [two_mul]; exact add_lt_add hx.2 hx.1
      _ = (‖a‖ * (2*t * t^2)) * (t^2)^D := by rw [pow_add, pow_mul]; ring
      _ ≤ _ := by
        rw [norm_mul]
        have hub : 2*t * t^2 ≤ ‖b k‖ :=
          le_trans (mul_le_of_le_one_left (by positivity) (by linarith)) (hgood h hb)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hub (by positivity)) (by positivity)

lemma sparse (s : Finset ι) (e : ι → ℤ) (he : Set.InjOn e ↑s)
    (c : ι → ℂ) {i : ι} (hi : i ∈ s) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1/2) :
    volume.real {x | ‖∑ j ∈ s, c j * ch (e j) x‖ <
      ‖c i‖ * t ^ power (s.card-1)} ≤ 2*t := by
  classical
  have h := sparse_aux (e i) e (s.erase i) (fun j hj hij => by
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    exact hne (he hj hi hij.symm)) (c i) c t ht ht'
  simpa only [Finset.card_erase_of_mem hi, ← Finset.add_sum_erase _ _ hi] using h

end OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.MahlerRange
