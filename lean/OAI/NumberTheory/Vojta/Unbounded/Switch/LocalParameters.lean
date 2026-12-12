module

public import OAI.NumberTheory.Vojta.Unbounded.Switch.ProjectiveLineSpecialization
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NF
import OAI.NumberTheory.Vojta.Unbounded.Switch.PlaceSums
import OAI.NumberTheory.Transcendence.Arith.Gauge.Minkowski
import OAI.NumberTheory.Transcendence.Arith.Place.Approx

/-!
# Switch parameter with prescribed local values

Variant of Main `lem:simultaneous-parameter`. We need a parameter in a
number field very close to one or the other switch state, with the state
prescribed independently at each place in a finite set. At one distinguished
infinite place we want it close to infinity instead. We control its height
and the *signed* sum of log distances to the states (including at the
distinguished place).

Here
* there is only one distinguished place (even if there are other infinite
  places requesting the same state);
* we use a second place (say one over 2) in place of the (2)-pulse;
* we allow real log precisions, adding analytic cost of one step per place
  in the set for rounding;
* we include the full `Gauge.fieldLoss`, sufficient for the costs in the
  degree-unbounded theorem. We can then apply the adelic covering estimate
  `Gauge.cover_many` from the dependency library.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Real Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height

variable {K : Type} [Field K] [NumberField K]

/-- Local constraints and signed-distance cost. -/
public structure Parameter (S : Finset (Place K)) (w : Place K) (τ : Place K → Bool)
    (q : Place K → ℝ) (loss : ℝ) (t : K) : Prop where
  integral (v : Place K) (hv : ¬ v.IsInf) : v.abv t ≤ 1
  avoids (a : Bool) : t - state a ≠ 0
  close (v : Place K) (hv : v ∈ S) (hne : v ≠ w) :
    v.abv (t - state (τ v)) ≤ exp (-q v)
  closeInfinity : w.abv t⁻¹ ≤ exp (-q w)
  cost : ∑ v ∈ S, v.weight * log (v.abv (t - state (τ v))) ≤ loss

variable {S : Finset (Place K)} {w : Place K} {q : Place K → ℝ}

private structure Radii (S : Finset (Place K)) (w : Place K)
    (q : Place K → ℝ) (A : ℝ) (R : Place K → ℝ) : Prop where
  support : ∀ v ∉ S, R v = 0
  small : ∀ v ∈ S, v ≠ w → R v ≤ -q v
  large : q w ≤ R w
  cost : ∑ v ∈ S, v.weight * R v = A
  costPos : w.weight * R w ≤
    A + (∑ v ∈ S, v.weight * q v) + ∑ v ∈ S, v.weight * ArithmeticJacobian.step v
  attained : ∀ v : Place K, ¬ v.IsInf → ∃ a, v.abv a = exp (R v)

/-- Round a precision up, so the resulting radius (exp of minus the new
precision) is attained if the place is finite. -/
private lemma round_precision (v : Place K) (r : ℝ) :
    ∃ p, r ≤ p ∧ p ≤ r + ArithmeticJacobian.step v ∧ (¬ v.IsInf → ∃ a, v.abv a = exp (-p)) := by
  cases v with
  | inf => exact ⟨r, le_rfl, (add_zero _).ge, fun h => (h rfl).elim⟩
  | fin v =>
    let j := v.floorLog (-r)
    have hpos := zpow_pos v.step_pos j
    refine ⟨-log (v.step ^ j), ?_, ?_, fun _ => ?_⟩
    · linear_combination ((log_le_iff_le_exp hpos).mpr (v.step_floorLog_le (-r)))
    · have h : -r < log (v.step ^ j * v.step) :=
        (lt_log_iff_exp_lt (mul_pos hpos v.step_pos)).mpr (v.exp_lt_step_floorLog_mul (-r))
      rw [log_mul hpos.ne' v.step_pos.ne'] at h
      linear_combination h.le - ArithmeticJacobian.step_eq_log v
    · rw [neg_neg, exp_log hpos]
      exact v.exists_abv_eq_step_zpow j

private lemma exists_radii (hws : w ∈ S) (hw : w.IsInf) (hS : ∃ v ∈ S, v ≠ w)
    (hq : ∀ v, 0 ≤ q v) {A : ℝ} (hA : 0 ≤ A) :
    ∃ R, Radii S w q A R := by
  classical
  obtain ⟨u, hu, huw⟩ := hS
  -- Reassign w's precision weight to the auxiliary place u.
  let q' (v : Place K) := q v + if v = u then w.weight * q w / u.weight else 0
  have hq' (v) : q v ≤ q' v :=
    le_add_of_nonneg_right <| ite_nonneg
      (div_nonneg (mul_nonneg w.weight_pos.le (hq w)) u.weight_pos.le) le_rfl
  have heq : (∑ v ∈ S.erase w, v.weight * q' v) = ∑ v ∈ S, v.weight * q v := by
    simp only [q', mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_erase.mpr ⟨huw, hu⟩),
      mul_div_cancel₀ _ u.weight_pos.ne']
    exact S.sum_erase_add (fun v => v.weight * q v) hws
  choose p hpl hpu hp using fun v => round_precision v (q' v)
  let P := ∑ v ∈ S.erase w, v.weight * p v
  let R (v) := if v = w then (A + P) / w.weight else if v ∈ S then -p v else 0
  have hwR : w.weight * R w = A + P := by
    rw [show R w = _ from ite_eq_left rfl, mul_div_cancel₀ _ w.weight_pos.ne']
  have hR v (hv : v ∈ S) (hne : v ≠ w) : R v = -p v := by simp [R, hv, hne]
  have supp : ∀ v ∉ S, R v = 0 := fun v hv => by
    simp [R, hv, show v ≠ w by rintro rfl; contradiction]
  refine ⟨R, supp, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv hne
    rw [hR v hv hne]
    exact neg_le_neg ((hq' v).trans (hpl v))
  · rw [← mul_le_mul_iff_right₀ w.weight_pos, hwR]
    refine le_add_of_nonneg_of_le hA ((Finset.single_le_sum
      (f := fun v => v.weight * q v) (fun v _ => mul_nonneg v.weight_pos.le (hq v)) hws).trans ?_)
    rw [← heq]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hpl v) v.weight_pos.le
  · rw [← Finset.add_sum_erase _ _ hws, hwR, add_assoc]
    have : (∑ v ∈ S.erase w, v.weight * R v) = -P := by
      rw [show -P = _ from (Finset.sum_neg_distrib _).symm]
      refine Finset.sum_congr rfl fun v hv => ?_
      obtain ⟨hne, hv⟩ := Finset.mem_erase.mp hv
      rw [hR v hv hne, mul_neg]
    rw [this, add_neg_cancel, add_zero]
  · rw [hwR, ← heq, add_assoc, add_le_add_iff_left]
    have hP : P ≤ ∑ v ∈ S.erase w, v.weight * (q' v + ArithmeticJacobian.step v) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hpu v) v.weight_pos.le
    apply hP.trans
    simp only [mul_add, Finset.sum_add_distrib, add_le_add_iff_left]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun v _ _ => mul_nonneg v.weight_pos.le (ArithmeticJacobian.step_nonneg v))
  · intro v hv
    by_cases hv' : v ∈ S
    · rw [hR v hv' (by rintro rfl; contradiction)]
      exact hp v hv
    · exact ⟨1, by rw [map_one, supp v hv', exp_zero]⟩

private lemma state_le (v : Place K) (a : Bool) : v.abv (state a) ≤ 1 := by cases a <;> simp

private lemma exists_far_disk (hw : w.IsInf) {r : ℝ} (hr : 1 ≤ r) :
    ∃ c : K, ∀ t : K, w.abv (t - c) ≤ r → 2 * r ≤ w.abv t ∧ w.abv t ≤ 5 * r := by
  let n := ⌈3 * r⌉₊
  have h : w.abv n = n := by
    cases w with
    | fin => simp at hw
    | inf w => exact w.map_natCast n
  have hl : 3 * r ≤ w.abv n := (Nat.le_ceil _).trans h.ge
  have hu : w.abv n < 3 * r + 1 := h.trans_lt (Nat.ceil_lt_add_one (by linarith))
  refine ⟨n, fun t ht => ?_⟩
  have h₁ := w.abv.sub_le 0 t n
  rw [zero_sub, zero_sub, AbsoluteValue.map_neg, AbsoluteValue.map_neg] at h₁
  have h₂ := w.abv.add_le (t - n) n
  rw [sub_add_cancel] at h₂
  constructor <;> linarith

private lemma finish_parameter {A : ℝ} {R : Place K → ℝ} {τ : Place K → Bool}
    (hw : w.IsInf) (hq : ∀ v, 0 ≤ q v)
    (hR : Radii S w q A R)
    (t : K) (hnear : ∀ v : Place K, v ≠ w → v.abv (t - state (τ v)) ≤ exp (R v))
    (hfar : 2 * exp (R w) ≤ w.abv t ∧ w.abv t ≤ 5 * exp (R w)) :
    Parameter S w τ q (A + 8) t ∧
      height t ≤ A + 8 + (∑ v ∈ S, v.weight * q v) + ∑ v ∈ S, v.weight * ArithmeticJacobian.step v := by
  have hRw := one_le_exp ((hq w).trans hR.large)
  have avoids (a : Bool) : t - state a ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    rw [he] at hfar
    linarith [state_le w a]
  have hsmall (v : Place K) (hv : v ≠ w) : v.abv (t - state (τ v)) ≤ 1 := by
    refine (hnear v hv).trans (exp_le_one_iff.mpr ?_)
    by_cases h : v ∈ S
    · exact (hR.small v h hv).trans (neg_nonpos.mpr (hq v))
    · exact (hR.support v h).le
  have hint (v : Place K) (hv : ¬ v.IsInf) : v.abv t ≤ 1 := by
    rw [← sub_add_cancel t (state (τ v))]
    exact (v.isNonarchimedean hv ..).trans <| max_le
      (hsmall v (by rintro rfl; contradiction)) (state_le v _)
  have h8 := add_one_le_exp 8
  have h8w : 6 * exp (R w) ≤ exp (R w + 8) := by
    rw [exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  refine ⟨⟨hint, avoids, ?_, ?_, ?_⟩, ?_⟩
  · intro v hv hne
    exact (hnear v hne).trans (exp_le_exp.mpr (hR.small v hv hne))
  · rw [map_inv₀, exp_neg, ← one_div, ← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) ((exp_le_exp.mpr hR.large).trans (by linarith))
  · refine le_trans (b := ∑ v ∈ S, v.weight * (R v + arch v 8)) ?_ ?_
    · refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
        ((log_le_iff_le_exp (v.abv.pos (avoids _))).mpr ?_) v.weight_pos.le
      rcases eq_or_ne v w with rfl | hne
      · have h := v.abv.sub_le t 0 (state (τ v))
        rw [sub_zero, zero_sub, AbsoluteValue.map_neg] at h
        rw [arch_eq hw]
        linarith [state_le v (τ v)]
      · exact (hnear v hne).trans (exp_le_exp.mpr (le_add_of_nonneg_right
          (arch_nonneg _ (by norm_num))))
    simp only [mul_add, Finset.sum_add_distrib, hR.cost, add_le_add_iff_left]
    exact sum_le_hasMean (hasMean_arch _) (fun v => arch_nonneg v (by norm_num)) S
  · classical
    refine le_trans (b := w.weight * R w + 8) ?_ (by linear_combination hR.costPos)
    have h : HasMean (fun v => if v = w then R w else 0) (w.weight * R w) := by
      simpa using hasMean_of_support (S := {w}) (f := fun v => if v = w then R w else 0)
        (fun _ hv => ite_eq_right (mt Finset.mem_singleton.mpr hv))
    refine (hasMean_log_one t).le (h.add (hasMean_arch _)) fun v =>
      (log_le_iff_le_exp (lt_max_of_lt_right zero_lt_one)).mpr ?_
    rcases eq_or_ne v w with rfl | hne
    · rw [ite_eq_left rfl, arch_eq hw]
      exact max_le (by linarith) (by linarith)
    rw [ite_eq_right hne, zero_add]
    by_cases hv : v.IsInf
    · have hv' := v.abv.add_le (t - state (τ v)) (state (τ v))
      rw [sub_add_cancel] at hv'
      rw [arch_eq hv]
      exact max_le (by linarith [hsmall v hne, state_le v (τ v)]) (by linarith)
    · rw [arch_eq_zero hv, exp_zero]
      exact max_le (hint v hv) le_rfl

/-- Simultaneous parameter, with a budget `B` to allow avoiding exceptions. -/
public theorem exists_parameters
    (hws : w ∈ S) (hw : w.IsInf) (hS : ∃ v ∈ S, v ≠ w)
    (τ : Place K → Bool) (hq : ∀ v, 0 ≤ q v)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ T : Finset K, exp B < T.card ∧ ∀ t ∈ T,
      Parameter S w τ q (B + fieldLoss K) t ∧
      height t ≤ B + fieldLoss K + (∑ v ∈ S, v.weight * q v) +
        ∑ v ∈ S, v.weight * ArithmeticJacobian.step v := by
  classical
  -- Log-radii with total cost A.
  let A := B + fieldLoss K - 8
  obtain ⟨R, hR⟩ := exists_radii hws hw hS hq (A := A)
    (by unfold A; linarith [fieldLoss_ge K])
  have h := hasMean_of_support hR.support
  rw [hR.cost] at h
  -- Centers.
  obtain ⟨far, hfar⟩ := exists_far_disk hw (one_le_exp ((hq w).trans hR.large))
  let c := fun v => if v = w then far else state (τ v)
  have hc : ∀ᶠ v : Place K in cofinite, v.abv (c v) ≤ 1 := by
    have hne : ∀ᶠ v in cofinite, v ≠ w := (Set.finite_singleton w).compl_mem_cofinite
    filter_upwards [hne] with v hv
    simpa only [c, ite_eq_right hv] using state_le v (τ v)
  -- Adelic cover.
  obtain ⟨T, hcard, hT⟩ := cover_many h.light hR.attained c hc hB
    (by rw [h.eq]; unfold A; linarith)
  refine ⟨T, ?_, fun t ht => ?_⟩
  · exact lt_of_le_of_lt (exp_le_exp.mpr (le_mul_of_one_le_left hB
      (by exact_mod_cast Module.finrank_pos))) hcard
  rw [show B + fieldLoss K = A + 8 from (sub_add_cancel _ _).symm]
  exact finish_parameter hw hq hR t
    (fun v hv => by simpa only [c, ite_eq_right hv] using hT t ht v)
    (hfar t (by simpa [c] using hT t ht w))

end OAI.NumberTheory.Vojta.Unbounded.Switch
