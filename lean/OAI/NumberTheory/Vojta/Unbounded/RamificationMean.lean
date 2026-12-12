module

public import OAI.NumberTheory.Vojta.Unbounded.FieldTerms
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
public import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas
public import OAI.NumberTheory.ABC.PlaceExtension

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Arith NumberField OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

namespace OAI.NumberTheory.Vojta.Unbounded

section
variable (F : Type) [Field F] [NumberField F]

-- compare Vojta.logDiscr_nonneg
lemma logRD_nonneg : 0 ≤ normalizedLogDiscriminant F :=
  div_nonneg (Real.log_nonneg
    (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))) (by positivity)

lemma one_le_cost {u : ℝ} (hu : 0 ≤ u) : 1 ≤ cost u F :=
  one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).succ_le) hu)
    (le_add_of_nonneg_right (logRD_nonneg F))

lemma cost_pos (u : ℝ) : 0 < cost u F := by
  have h : 0 < Module.finrank ℚ F := Module.finrank_pos
  have := logRD_nonneg F
  unfold cost
  positivity

variable {E : Type} [Field E] [NumberField E]

lemma step_comap_fin (i : F →+* E) (w : FinPlace E) :
    step (w.place.comap i) = (w.relE i : ℝ) * step w.place := by
  rw [Place.comap_fin, step_eq_log, step_eq_log, ← Real.log_pow, FinPlace.step_pow_relE rfl]

lemma step_comap_ge (i : F →+* E) (w : Place E) : step w ≤ step (w.comap i) := by
  cases w with
  | inf _ => exact le_rfl
  | fin w =>
    rw [Place.comap_fin, step_eq_log, step_eq_log]
    exact Real.log_le_log w.step_pos (OAI.NumberTheory.ABC.step_le_step_comap i w)

variable [Algebra F E]

omit [NumberField F] [NumberField E] in
lemma relE_eq_ramificationIdx (w : FinPlace E) :
    w.relE (algebraMap F E) = w.asIdeal.ramificationIdx (𝓞 F) := rfl

/-- Local relative ramification charge at the normalization for Gauge.mean. -/
def localCharge (w : Place E) : ℝ := step (w.comap (algebraMap F E)) - step w

lemma localCharge_fin (w : FinPlace E) :
    localCharge F w.place = ((w.relE (algebraMap F E) : ℝ) - 1) * step w.place := by
  rw [localCharge, step_comap_fin, sub_mul, one_mul]

lemma localCharge_nonneg (w : Place E) : 0 ≤ localCharge F w :=
  sub_nonneg.mpr (step_comap_ge F _ w)

lemma localCharge_inf (v : InfinitePlace E) :
    localCharge F (Place.inf v) = 0 := sub_self 0

variable (E)

lemma finiteSupport_localCharge : Function.HasFiniteSupport (localCharge F (E := E)) := by
  apply Filter.eventually_cofinite.mp
  rw [Place.eventually_iff_fin]
  filter_upwards [FinPlace.eventually_relE (algebraMap F E)] with w hw
  rw [localCharge_fin, hw, Nat.cast_one, sub_self, zero_mul]

lemma finiteSupport_charge :
    Function.HasFiniteSupport fun w : FinPlace E =>
      ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm := by
  apply Filter.eventually_cofinite.mp
  filter_upwards [FinPlace.eventually_relE (algebraMap F E)] with w hw
  rw [← relE_eq_ramificationIdx, hw, Nat.cast_one, sub_self, zero_mul]

lemma charge_eq_mean : charge F E = Gauge.mean (localCharge F (E := E)) := by
  have h : Function.HasFiniteSupport fun v : Place E => v.weight * localCharge F v :=
    (finiteSupport_localCharge F E).mul_right _
  rw [Gauge.mean_place, Place.finsum_split h, Finset.sum_eq_zero (by simp [localCharge_inf]),
    zero_add, charge, div_eq_mul_inv, finsum_mul]
  refine finsum_congr fun w => ?_
  rw [localCharge_fin, mul_left_comm (Place.weight _), weight_mul_step,
    relE_eq_ramificationIdx, div_eq_mul_inv, ← mul_assoc]

lemma hasMean_localCharge : Gauge.HasMean (localCharge F (E := E)) (charge F E) :=
  ⟨finiteSupport_localCharge F E, (charge_eq_mean F E).symm⟩

lemma charge_nonneg : 0 ≤ charge F E := by
  rw [charge_eq_mean]
  exact Gauge.mean_nonneg (finiteSupport_localCharge F E) (localCharge_nonneg F)

lemma charge_self : charge F F = 0 := by
  have h : localCharge F = fun _ : Place F => 0 := by
    funext v
    rw [localCharge, Algebra.algebraMap_self, Place.comap_id, sub_self]
  rw [charge_eq_mean, h, Gauge.mean_zero]

end

section

variable (F : Type) [Field F] [NumberField F]
variable (M : Type) [Field M] [NumberField M]
variable (E : Type) [Field E] [NumberField E]
variable [Algebra F M] [Algebra F E] [Algebra M E]
variable [IsScalarTower F M E]

lemma localCharge_tower (w : Place E) :
    localCharge F w = localCharge F (w.comap (algebraMap M E)) + localCharge M w := by
  rw [localCharge, localCharge, localCharge, IsScalarTower.algebraMap_eq F M E,
    Place.comap_comp, sub_add_sub_cancel]

lemma charge_tower :
    charge F E = charge F M + charge M E := by
  rw [charge_eq_mean,
    ← ((OAI.NumberTheory.ABC.hasMean_comap (algebraMap M E) (hasMean_localCharge F M)).add
      (hasMean_localCharge M E)).eq]
  exact congrArg Gauge.mean (funext (localCharge_tower F M E))

/-- Base extension E/M: if reduced local counts upstairs lose at most
the drop in log-step, then count plus relative charge cannot decrease. -/
lemma add_charge_le {f : Place M → ℝ} {g : Place E → ℝ} {x y : ℝ}
    (hf : Gauge.HasMean f x) (hg : Gauge.HasMean g y)
    (h : ∀ w, f (w.comap (algebraMap M E)) ≤ g w + localCharge M w) :
    x + charge F M ≤ y + charge F E := by
  rw [charge_tower F M E, add_comm (charge F M), ← add_assoc]
  exact add_le_add_left
    ((OAI.NumberTheory.ABC.hasMean_comap (algebraMap M E) hf).le (hg.add (hasMean_localCharge M E)) h) _

end

end OAI.NumberTheory.Vojta.Unbounded
