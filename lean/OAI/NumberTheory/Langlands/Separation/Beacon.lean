module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# A bounded, strictly convex term for selecting pair independence

Sum squared centered characteristic function tests at rational points,
with geometric weights; subtract value at dirac **inside** the square.
Thus for the full P1 objective we can set λ = 1 and by rescaling κ = 1.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.Separation.Beacon

def ix : ℕ ≃ ℕ × ℚ := (@Denumerable.eqv _ (Denumerable.ofEncodableOfInfinite _)).symm

variable (μ : ℕ → Measure ℝ)

def test (n : ℕ) : ℂ := charFun (μ (ix n).1) (ix n).2 - 1

def part (n : ℕ) : ℝ := (1/2:ℝ)^n * ‖test μ n‖^2

def value : ℝ := ∑' n, part μ n

theorem part_nonneg (n : ℕ) : 0 ≤ part μ n := by unfold part; positivity

theorem nonneg : 0 ≤ value μ := tsum_nonneg (part_nonneg μ)

theorem at_zero : value (fun _ => Measure.dirac 0) = 0 := by
  simp [value, part, test]

section

variable [∀ n, IsProbabilityMeasure (μ n)]

theorem bound (n : ℕ) : part μ n ≤ (1/2:ℝ)^n * 4 := by
  have h : ‖test μ n‖ ≤ 2 := by
    refine (norm_sub_le ..).trans ((add_le_add (norm_charFun_le _) le_rfl).trans ?_)
    norm_num
  unfold part
  gcongr
  nlinarith [norm_nonneg (test μ n)]

private theorem has : HasSum (fun n : ℕ => (1/2:ℝ)^n * 4) 8 := by
  convert! (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1:ℝ)/2 < 1)).mul_right 4
  norm_num

theorem summable : Summable (part μ) :=
  .of_nonneg_of_le (part_nonneg μ) (bound μ) has.summable

theorem bounded : value μ ≤ 8 := hasSum_le (bound μ) (summable μ).hasSum has

end

theorem tends {I : Type*} {f : Filter I} {ν : I → ℕ → Measure ℝ}
    (hp : ∀ᶠ i in f, ∀ n, IsProbabilityMeasure (ν i n))
    (ht : ∀ n t, Tendsto (fun i => charFun (ν i n) t) f (𝓝 (charFun (μ n) t))) :
    Tendsto (fun i => value (ν i)) f (𝓝 (value μ)) := by
  refine tendsto_tsum_of_dominated_convergence has.summable (fun n =>
    tendsto_const_nhds.mul (((ht _ _).sub_const _).norm.pow _)) ?_
  filter_upwards [hp] with i h n
  rw [Real.norm_of_nonneg (part_nonneg ..)]
  exact bound ..

variable (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
  [∀ n, IsProbabilityMeasure (ν n)]

theorem ext (h : ∀ n, test μ n = test ν n) : μ = ν := by
  funext k
  apply Measure.ext_of_charFun
  refine Rat.denseRange_cast.equalizer continuous_charFun continuous_charFun ?_
  funext q
  simpa [test] using h (ix.symm (k,q))

private theorem sq (z w : ℂ) {p q : ℝ} (h : p+q=1) :
    ‖p • z + q • w‖^2 = p * ‖z‖^2 + q * ‖w‖^2 - p*q*‖z-w‖^2 := by
  rw [show q = 1-p by linarith]
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem strict {p q : NNReal} (hp : 0 < (p:ℝ)) (hq : 0 < (q:ℝ))
    (hs : (p:ℝ)+q = 1) (ρ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ρ n)]
    (h : ∀ n, ρ n = p • μ n + q • ν n) (hne : μ ≠ ν) :
    value ρ < p * value μ + q * value ν := by
  have mix (n : ℕ) : test ρ n = (p:ℝ) • test μ n + (q:ℝ) • test ν n := by
    unfold test
    simp only [charFun_apply_real]
    rw [h, integral_add_measure, integral_smul_nnreal_measure, integral_smul_nnreal_measure]
    · rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hs, one_smul]
      rfl
    all_goals
      refine (integrable_const (1:ℝ)).mono' (by fun_prop) (.of_forall fun x => ?_)
      simp [Complex.norm_exp]
  have gap (n : ℕ) :
      part ρ n = p * part μ n + q * part ν n -
        (1/2:ℝ)^n * p * q * ‖test μ n - test ν n‖^2 := by
    rw [part, mix, sq _ _ hs, part, part]
    ring
  have : ∃ n, test μ n ≠ test ν n := not_forall.mp (hne ∘ ext μ ν)
  obtain ⟨n,hn⟩ := this
  unfold value
  have a := (summable μ).mul_left (p:ℝ)
  have b := (summable ν).mul_left (q:ℝ)
  rw [← tsum_mul_left, ← tsum_mul_left, ← a.tsum_add b]
  refine (summable ρ).tsum_lt_tsum (i:=n) ?_ ?_ (a.add b)
  · intro i
    rw [gap]
    exact sub_le_self _ (by positivity)
  rw [gap]
  have : 0 < ‖test μ n - test ν n‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  exact sub_lt_self _ (by positivity)

end OAI.NumberTheory.Langlands.Separation.Beacon

namespace OAI.NumberTheory.Langlands.Separation.Beacon

variable (μ ν ρ : ℕ → Measure ℝ)

def objective : ℝ :=
  (∫ x, |x| ∂μ 1) - (∫ x, x^2 ∂μ 1) + value μ

variable [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)]
  [∀ n, IsProbabilityMeasure (ρ n)]

/-- If conditioning cannot increase objective, then conditioning
did not change the laws. -/
theorem rigid {p q : NNReal} (hp : 0 < (p:ℝ)) (hq : 0 < (q:ℝ))
    (hs : (p:ℝ)+q = 1) (h : ∀ n, ρ n = p • μ n + q • ν n)
    (i : MemLp (fun x => x) 2 (μ 1)) (j : MemLp (fun x => x) 2 (ν 1))
    (a : objective μ ≤ objective ρ) (b : objective ν ≤ objective ρ) :
    ρ = μ := by
  by_cases e : μ = ν
  · subst ν
    have : p+q=1 := by exact_mod_cast hs
    funext n
    rw [h, ← add_smul, this, one_smul]
  have lin {f : ℝ → ℝ} (ii : Integrable f (μ 1)) (jj : Integrable f (ν 1)) :
      ∫ x, f x ∂ρ 1 = p * (∫ x, f x ∂μ 1) + q * (∫ x, f x ∂ν 1) := by
    rw [h, integral_add_measure (ii.smul_measure_nnreal) (jj.smul_measure_nnreal),
      integral_smul_nnreal_measure, integral_smul_nnreal_measure]
    rfl
  have hc : p * objective μ + q * objective ν ≤ objective ρ := by
    calc
      _ ≤ p * objective ρ + q * objective ρ := by gcongr
      _ = _ := by rw [← add_mul, hs, one_mul]
  unfold objective at hc
  rw [lin i.integrable_sq j.integrable_sq,
    lin (i.integrable (by norm_num)).abs (j.integrable (by norm_num)).abs] at hc
  linarith [strict μ ν hp hq hs ρ h e]

end OAI.NumberTheory.Langlands.Separation.Beacon
