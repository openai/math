module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.PlaneRates
import OAI.NumberTheory.Langlands.FundamentalCurve.Gram.Calibrated
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Vertex payouts and middle weight by calibration
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull

open Reactor Entangle ED.Code MeasureTheory

/-- Weights testing a triple. -/
def taps (z : Reactor.Plane) : Mat3 :=
  ![z 0 * z 0, z 1 * z 1, 2 * (z 0 * z 1)]

def tollAt (T : Mat3) (p : Dir) : ℝ :=
  T ⬝ᵥ taps (fun i ↦ p i)

def allocation (z : Reactor.Plane) : Test₂ :=
  (2 : ℝ)⁻¹ • (probe 0 z + dummy)

lemma tollAt_entries {M : Mat} (sy : M.IsSymm) (p : Dir) :
    tollAt (entries M) p = deg M p := by
  simp [tollAt, entries, taps, deg, dotProduct, Fin.sum_univ_three,
    Matrix.mulVec, Fin.sum_univ_two, sy.apply 0 1]
  ring

lemma read3_allocation (g : Mat3) (z : Reactor.Plane) :
    read3 g (allocation z) = (g ⬝ᵥ taps z) / 2 := by
  simp [allocation, dummy, probe, Matrix.vecMulVec, read3_apply,
    taps, dotProduct, Fin.sum_univ_three]
  ring

def Transverse (p : Dir) (z : Reactor.Plane) : Prop :=
  (p 0 : ℝ) * z 0 + p 1 * z 1 = 0

lemma Transverse.zero {p z} (h : Transverse p z) : square p ⬝ᵥ taps z = 0 := by
  calc
    _ = ((p 0 : ℝ) * z 0 + p 1 * z 1)^2 := by
      simp [dotProduct, square, taps, Fin.sum_univ_three]
      ring
    _ = 0 := by unfold Transverse at h; rw [h]; norm_num

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {a : ℝ} {g T : Ω → Mat3}

private lemma vertex_coord (cal : Gram.Calibrated a μ g T) (d : ℝ) (p : Dir) (i : Fin 3) :
    Integrable (fun w ↦ (d + tollAt (T w) p) * g w i) μ ∧
    ∫ w, (d + tollAt (T w) p) * g w i ∂μ = a * square p i := by
  let b := taps (fun j ↦ p j)
  have eq (w) :
      (d + tollAt (T w) p) * g w i =
        d * g w i + ∑ j, g w i * T w j * b j := by
    rw [tollAt, dotProduct, add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [b]; ring
  simp only [eq]
  have ht (j) : Integrable (fun w ↦ g w i * T w j * b j) μ :=
    ((cal.second_g i).integrable_mul (cal.memLp_T 2 j)).mul_const _
  have hs : Integrable (fun w ↦ ∑ j, g w i * T w j * b j) μ :=
    integrable_finsetSum _ fun j _ ↦ ht j
  have hc := ((cal.second_g i).integrable (by norm_num)).const_mul d
  refine ⟨hc.add hs, ?_⟩
  rw [integral_add hc hs, integral_const_mul, cal.mean_g, mul_zero, zero_add,
    integral_finsetSum _ (fun j _ ↦ ht j)]
  simp only [integral_mul_const, cal.covar]
  fin_cases i <;> simp [square, b, taps]
  ring

lemma payout_vertex (cal : Gram.Calibrated a μ g T) {v : Ω → ℝ}
    {r : Ω → Prices} {t : Stamp} {p : Dir} {z : Reactor.Plane}
    (hz : Transverse p z) (u d : ℝ)
    (h : ∀ w, Vertex (r w) t p u (d + tollAt (T w) p)) :
    payout μ g v r t (allocation z) = 0 := by
  have eq (w) :
      (r w).count t * cash g v r t w (allocation z) =
        (u / 2) * ∑ i, ((d + tollAt (T w) p) * g w i) * taps z i := by
    rw [(h w).1, cash, dividend, read3_allocation, (h w).2, add_dotProduct,
      smul_dotProduct, smul_dotProduct, hz.zero, smul_zero, smul_zero, add_zero]
    have f : ∑ i, ((d + tollAt (T w) p) * g w i) * taps z i =
        (d + tollAt (T w) p) * (g w ⬝ᵥ taps z) := by
      simp only [dotProduct, Finset.mul_sum, mul_assoc]
    rw [f]
    ring
  simp only [payout, eq]
  have c := vertex_coord cal d p
  rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ (c i).1.mul_const _)]
  simp only [integral_mul_const, fun i ↦ (c i).2]
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [← dotProduct, hz.zero, mul_zero, mul_zero]

lemma integral_weight (cal : Gram.Calibrated a μ g T) (σ : Bool) (n : ℕ) :
    ∫ w, weight (signed σ n) (T w) ∂μ = (n:ℝ)^2 := by
  have eq (w) : weight (signed σ n) (T w) =
      ((n:ℝ)^2 - Gram.form 1 (T w)) + signed σ n * (T w 0 - T w 1) := by
    cases σ <;> simp [weight, shift3, det3, signed, sgn, Gram.form] <;> ring
  have h := cal.memLp_T 2
  have f : Integrable (fun w ↦ Gram.form 1 (T w)) μ := by
    simp only [Gram.form, one_mul, pow_two]
    exact ((h 0).integrable_mul (h 1)).sub ((h 2).integrable_mul (h 2))
  have i j := (h j).integrable (by norm_num)
  simp only [eq]
  rw [integral_add ((integrable_const _).sub' f) (((i 0).sub' (i 1)).const_mul _),
      integral_sub (integrable_const _) f, cal.det,
      integral_const_mul, integral_sub (i 0) (i 1), cal.mean_T, cal.mean_T]
  simp

omit [IsProbabilityMeasure μ] in
lemma integral_salaryMeasure (hT : Measurable T) (N : ℤ)
    (nonneg : ∀ w, 0 ≤ weight N (T w)) (f : Ω → ℝ) :
    ∫ w, f w ∂salaryMeasure μ N T = ∫ w, weight N (T w) * f w ∂μ := by
  have m : Measurable (fun w ↦ ENNReal.ofReal (weight N (T w))) := by
    simp [weight, det3, shift3]
    fun_prop
  rw [salaryMeasure, integral_withDensity_eq_integral_toReal_smul m
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (nonneg _), smul_eq_mul]

open ED

variable [Division] [TorsionData] [Phases]
variable {Λ I J : Type} [Fintype I] [Fintype J]

lemma payroll_of_config (cal : Gram.Calibrated a μ g T)
    {M : Λ → Mat} (sy : ∀ l, (M l).IsSymm)
    {label : Ω → Λ} (charge : ∀ w, T w = entries (M (label w)))
    (v : Ω → ℝ) (n : ℕ) (σ : Bool)
    {c : Config I J}
    (plus : ∀ j, (c.pos j).dir = plusDir σ j)
    (minus : ∀ k, (c.neg k).dir = minusDir σ k)
    (ok : c.OK (frame (signed σ n)))
    (tilt : ∀ l, c.OK (frame (signed σ n) + M l)) :
    Payroll M μ label g T v n σ c (frame (signed σ n)) := by
  let B := frame (signed σ n)
  let p w := rates c (B + M (label w))
  have shift w : entries (B + M (label w)) = shift3 (signed σ n) (T w) := by
    rw [charge]; exact entries_shift ..
  have count w : ((p w).count .middle : ℝ) = weight (signed σ n) (T w) := by
    rw [weight, ← shift]
    exact (middle_offer (tilt (label w))).1
  have sm := integral_salaryMeasure (μ := μ) cal.meas_T (signed σ n)
    (fun w ↦ by rw [← count]; positivity)
  refine ⟨frame_size .., ok, tilt, fun l ↦ real_rates _ _ (tilt l).ample.symm, ?_, ?_⟩
  · simpa [integral_const, integral_weight cal] using sm (fun _ ↦ 1)
  change Settlement _ _ _ _ p _ _
  constructor
  · intro j
    have hz : Transverse (c.pos j).dir (plusVec σ j) := by rw [plus]; exact plus_perp ..
    apply payout_vertex cal hz (Fintype.card I) (deg B (c.pos j).dir)
    intro w
    rw [charge, tollAt_entries (sy _), ← Int.cast_add, ← deg_add]
    exact plus_offer (tilt (label w)) j
  · intro k
    have hz : Transverse (c.neg k).dir (minusVec σ k) := by rw [minus]; exact minus_perp ..
    apply payout_vertex cal hz (Fintype.card I)
      (Fintype.card J + (deg B (c.neg k).dir : ℝ))
    intro w
    rw [charge, tollAt_entries (sy _), add_assoc, ← Int.cast_add, ← deg_add]
    exact minus_offer (tilt (label w)) k
  · intro f
    simp only [count]
    exact (sm f).symm
  · funext w
    have e : numbers ((p w).width .middle) = -inv3 (entries (B + M (label w))) :=
      (middle_offer (tilt (label w))).2
    rw [cash, dividend, salary, e, shift, smul_neg, sub_eq_add_neg]

open Filter in
lemma payrollAPI [ConfigLaw] : PayrollAPI := by
  constructor
  intro Λ _ M sy Ω _ μ _ label a g T v cal charge
  apply eventually_all.mpr
  intro σ
  filter_upwards [eventuallyConfig σ M sy] with n h
  obtain ⟨I, J, _, _, c, plus, minus, ok, tilt⟩ := h
  exact ⟨_, _, _, _, c, _, payroll_of_config cal sy charge v n σ plus minus ok tilt⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull
