module

public import OAI.NumberTheory.Langlands.Separation.Cloud
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Batch sizes for Gaussian marginal and pair convergence, uniform over clouds
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.Separation.Cloud

private theorem rem_bound (x : ℝ) :
    ‖Complex.exp (x * Complex.I) - (1 + x * Complex.I - (x:ℂ)^2/2)‖
      ≤ 4 * |x|^(9/4:ℝ) := by
  by_cases hx : x = 0
  · subst x; norm_num
  rcases le_total |x| 1 with h | h
  · have he := Complex.exp_bound (x:=x*Complex.I) (by simpa using h) (by norm_num : 0 < 3)
    norm_num [Finset.sum_range_succ, Nat.factorial, mul_pow, Complex.I_sq] at he
    have hp := Real.rpow_le_rpow_of_exponent_ge (by positivity) h
      (show (9/4:ℝ) ≤ 3 by norm_num)
    norm_num at hp
    convert! he.trans (show _ ≤ 4 * |x|^(9/4:ℝ) by linarith [pow_nonneg (abs_nonneg x) 3]) using 1
    ring_nf
  · have hp := Real.rpow_le_rpow_of_exponent_le h (show 2 ≤ (9/4:ℝ) by norm_num)
    calc
      _ ≤ ‖Complex.exp (x*Complex.I)‖ + ((‖(1:ℂ)‖ + ‖x*Complex.I‖) + ‖(x:ℂ)^2/2‖) :=
        (norm_sub_le ..).trans (add_le_add le_rfl ((norm_sub_le ..).trans
          (add_le_add (norm_add_le ..) le_rfl)))
      _ ≤ _ := by
        norm_num [Complex.norm_exp] at hp ⊢
        nlinarith [sq_abs x]

variable {C : ℝ}

theorem taylor (P : Cloud) (hC : 0 ≤ C) (hw : P.Width C) (t : ℝ) :
    ‖charFun (P.μ 1) t - (1 - (t:ℂ)^2/2)‖ ≤
      4 * |t|^(9/4:ℝ) * momentBound C := by
  obtain ⟨hi,hb⟩ := P.moment hC hw
  let z := (t:ℂ)*Complex.I
  let w := (t:ℂ)^2/2
  have i := ((P.int 1).ofReal.const_mul z)
  have j := ((P.lp 1).integrable_sq.ofReal.const_mul w)
  let f (x : ℝ) := 1 + z*x - w*(↑(x^2):ℂ)
  have hf : Integrable f (P.μ 1) := ((integrable_const _).add i).sub j
  have hf' : ∫ x, f x ∂P.μ 1 = 1 - (t:ℂ)^2/2 := by
    unfold f
    erw [integral_sub _ j, integral_add (integrable_const _) i, integral_const_mul,
      integral_const_mul, integral_complex_ofReal, integral_complex_ofReal, integral_complex_ofReal, P.mean, P.var]
    · simp [w]
    · exact (integrable_const _).add i
  rw [charFun_apply_real, ← hf', ← integral_sub _ hf]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall fun x => ?_)
    have h := rem_bound (t*x)
    rw [Complex.ofReal_mul, abs_mul, Real.mul_rpow (by positivity) (by positivity),
      ← mul_assoc 4] at h
    convert! h using 1
    dsimp [f, z, w]
    push_cast
    ring_nf
  · refine (integrable_const (1:ℝ)).mono' (by fun_prop) (.of_forall fun x => ?_)
    simp [Complex.norm_exp]


theorem cf_pow (P : Cloud) (t : ℝ) (k : ℕ) :
    charFun (P.μ k) t = charFun (P.μ 1) t ^ k := by
  induction k with
  | zero =>
    have hv := P.var 0
    rw [Nat.cast_zero, integral_eq_zero_iff_of_nonneg_ae
      (.of_forall fun x => sq_nonneg x) (P.lp 0).integrable_sq] at hv
    rw [charFun_apply_real]
    trans ∫ _x, (1:ℂ) ∂P.μ 0
    · refine integral_congr_ae ?_
      filter_upwards [hv] with x hx
      have : x = 0 := sq_eq_zero_iff.mp hx
      simp [this]
    simp
  | succ k ih =>
    rw [← P.add, pow_succ, ← ih]
    exact charFun_conv t

def batch (P : Cloud) (k n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(P.μ (n*k)).map (fun x => (√k)⁻¹ * x),
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩

private theorem cf_limit (P : ℕ → Cloud) (hC : 0 ≤ C) (hw : ∀ k, (P k).Width C) (t : ℝ) :
    Tendsto (fun k => charFun ((P k).μ 1) ((√k)⁻¹*t) ^ k)
      atTop (𝓝 (Complex.exp (-(t:ℂ)^2/2))) := by
  let s (k : ℕ) := (√k)⁻¹*t
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa using ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop.mul_const t)
  let g (k : ℕ) := charFun ((P k).μ 1) (s k) - 1
  suffices Tendsto (fun k => k * g k) atTop (𝓝 (-(t:ℂ)^2/2)) by
    simpa [s,g] using Complex.tendsto_one_add_pow_exp_of_tendsto this
  have h : Tendsto (fun k => 4 * t^2 * |s k|^(1/4:ℝ) * momentBound C) atTop (𝓝 0) := by
    have h' := ((hs.abs.rpow_const (p:=1/4) (Or.inr (by norm_num))).const_mul (4*t^2)).mul_const
      (momentBound C)
    simpa using h'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun k => norm_nonneg _) ?_ h
  filter_upwards [eventually_gt_atTop 0] with k hk
  have he : k * s k ^ 2 = t^2 := by
    unfold s
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have he' : k * (s k : ℂ)^2 = (t:ℂ)^2 := by exact_mod_cast he
  rw [← he, ← he']
  calc
    _ = k * ‖charFun ((P k).μ 1) (s k) - (1 - (s k:ℂ)^2/2)‖ := by
      rw [← Complex.norm_natCast, ← norm_mul]
      congr 1
      unfold g
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((P k).taylor hC (hw k) (s k)) (by positivity)
    _ = _ := by
      rw [show (9/4:ℝ) = 2 + 1/4 by norm_num, Real.rpow_add' (by positivity) (by norm_num)]
      norm_num [sq_abs]
      ring

private def normal (n : ℕ) : ProbabilityMeasure ℝ := ⟨gaussianReal 0 n, inferInstance⟩

private theorem limit (P : ℕ → Cloud) (hC : 0 ≤ C) (hw : ∀ k, (P k).Width C) (n : ℕ) :
    Tendsto (fun k => (P k).batch k n) atTop (𝓝 (normal n)) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => ?_
  dsimp [batch, normal]
  simp_rw [charFun_map_mul, cf_pow _ _ (n * _), mul_comm n, pow_mul, charFun_gaussianReal]
  convert! (cf_limit P hC hw t).pow n using 2
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

private theorem levy_ev {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {f : ℕ → ProbabilityMeasure X} {m : ProbabilityMeasure X}
    (h : Tendsto f atTop (𝓝 m)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, levyProkhorovDist (f k : Measure X) m < ε := by
  have ht := (LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto m).comp h
  exact Metric.tendsto_nhds.mp ht ε he

/-- Candidate Gaussian laws for a given batch. -/
def Fine (N : ℕ) (ε : ℝ) (k : ℕ) (P : Cloud) : Prop :=
  ∀ n ≤ N, levyProkhorovDist (P.batch k n) (gaussianReal 0 n) < ε ∧
    ∀ m ≤ N, levyProkhorovDist ((P.batch k n : Measure ℝ).prod (P.batch k m))
      ((gaussianReal 0 n).prod (gaussianReal 0 m)) < ε

theorem eventually_fine (hC : 0 ≤ C) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ P : Cloud, P.Width C → Fine N ε k P := by
  classical
  by_cases hex : ∃ P : Cloud, P.Width C
  swap
  · exact .of_forall fun k P hw => (hex ⟨P,hw⟩).elim
  have h (k : ℕ) : ∃ P : Cloud, P.Width C ∧
      (Fine N ε k P → ∀ Q : Cloud, Q.Width C → Fine N ε k Q) := by
    by_cases hh : ∀ Q : Cloud, Q.Width C → Fine N ε k Q
    · exact ⟨_,hex.choose_spec,fun _ => hh⟩
    push Not at hh
    obtain ⟨P,w,b⟩ := hh
    exact ⟨P,w,fun h => (b h).elim⟩
  choose P w good using h
  suffices ∀ᶠ k in atTop, Fine N ε k (P k) from this.mono good
  unfold Fine
  refine (eventually_all_finite (Set.finite_Iic N)).mpr fun n _ => ?_
  have hn := limit P hC w n
  refine (levy_ev hn he).and ?_
  refine (eventually_all_finite (Set.finite_Iic N)).mpr fun m _ => ?_
  exact levy_ev ((ProbabilityMeasure.continuous_prod.tendsto _).comp
    (hn.prodMk_nhds (limit P hC w m))) he

end OAI.NumberTheory.Langlands.Separation.Cloud
