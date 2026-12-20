module

public import OAI.NumberTheory.ShaAV.Analytic.At

/-!
# Comparison with complex analyticity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.World

open Filter Topology MvPowerSeries
open scoped NNReal ENNReal

local notation "w∞" => World.inf (RingEquiv.refl ℂ)
variable {ι : Type*} [Fintype ι] {f : (ι → ℂ) → ℂ} {x : ι → ℂ}
  {F : MvPowerSeries ι ℂ}

variable {n : ℕ}

private def indices (d : ι →₀ ℕ) (h : d.degree = n) :
    Fin n ≃ (i : ι) × Fin (d i) :=
  Fintype.equivOfCardEq (by simp [← Finsupp.degree_eq_sum, h])

private def multi (d : ι →₀ ℕ) (h : d.degree = n) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => ι → ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
    fun j => ContinuousLinearMap.proj (indices d h j).1

private lemma multi_apply (d : ι →₀ ℕ) (h : d.degree = n) (m : Fin n → ι → ℂ) :
    multi d h m = ∏ j, m j (indices d h j).1 := rfl

private lemma multi_diag (d : ι →₀ ℕ) (h : d.degree = n) (y : ι → ℂ) :
    multi d h (fun _ => y) = monomialValue d y := by
  rw [multi_apply, (indices d h).prod_comp (fun j => y j.1), Fintype.prod_sigma]
  simp [monomialValue, Finsupp.prod_pow]

private lemma norm_multi (d : ι →₀ ℕ) (h : d.degree = n) :
    ‖multi d h‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m => ?_
  rw [multi_apply, norm_prod, one_mul]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_le_pi_norm _ _

private local instance degreeFintype :
    Fintype {d : ι →₀ ℕ // d.degree = n} :=
  (Finsupp.finite_of_degree_eq n).fintype

private def multiSeries (F : MvPowerSeries ι ℂ) :
    FormalMultilinearSeries ℂ (ι → ℂ) ℂ :=
  fun n => ∑ d : {d : ι →₀ ℕ // d.degree = n}, coeff d.val F • multi d.val d.property

private lemma multiSeries_diag (F : MvPowerSeries ι ℂ) (n : ℕ) (y : ι → ℂ) :
    multiSeries F n (fun _ => y) =
      ∑ d : {d : ι →₀ ℕ // d.degree = n}, coeff d.val F * monomialValue d.val y := by
  simp [multiSeries, multi_diag]

private lemma multiSeries_sum {a : ℂ} (h : w∞.Sums F x a) :
    _root_.HasSum (fun n => multiSeries F n (fun _ => x)) a := by
  have hs : _root_.HasSum (fun d => coeff d F * monomialValue d x) a :=
    hasSum_iff_loc.mp (sums_iff.mp h)
  refine ((Equiv.sigmaFiberEquiv (fun d : ι →₀ ℕ => d.degree)).hasSum_iff.mpr hs).sigma
    fun n => ?_
  rw [multiSeries_diag]
  exact hasSum_fintype _

private lemma multiSeries_radius {a : ℂ} (r : ℝ≥0)
    (h : w∞.Sums F (fun _ => (r : ℂ)) a) : (r : ℝ≥0∞) ≤ (multiSeries F).radius := by
  let M d := ‖coeff d F‖ * (r : ℝ) ^ d.degree
  have hs : Summable M := by
    have : _root_.HasSum (fun d => coeff d F * monomialValue d (fun _ => (r : ℂ))) a :=
      hasSum_iff_loc.mp (sums_iff.mp h)
    simpa [M, monomialValue_const] using this.summable.norm
  refine (multiSeries F).le_radius_of_bound (∑' d, M d) fun n => ?_
  dsimp only [multiSeries]
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ d : {d : ι →₀ ℕ // d.degree = n}, M d.val := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [norm_smul]
      unfold M
      rw [d.property]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg _) (norm_multi _ _)) (by positivity)
    _ ≤ _ := by
      rw [← tsum_fintype (L := SummationFilter.unconditional _)]
      exact hs.tsum_subtype_le M {d | d.degree = n} fun _ =>
        mul_nonneg (norm_nonneg _) (by positivity)

private lemma multiSeries_hasF (h : w∞.HasSeriesAt f x F) :
    HasFPowerSeriesAt f (multiSeries F) x := by
  obtain ⟨s, hs, h⟩ := h
  let r : ℝ≥0 := ⟨s / 2, (half_pos hs).le⟩
  have hr : 0 < r := half_pos hs
  have hrs : (r : ℝ) < s := half_lt_self hs
  refine ⟨r, multiSeries_radius r (h _ (fun _ => ?_)), by simpa, ?_⟩
  · change ‖(r : ℂ)‖ < s
    simpa
  · intro y hy
    have hnorm : ‖y‖ < (r : ℝ) := by
      rw [Metric.mem_eball, edist_nndist, ENNReal.coe_lt_coe, nndist_zero_right] at hy
      exact hy
    exact multiSeries_sum (h y fun i => (norm_le_pi_norm y i).trans_lt (hnorm.trans hrs))

/-- In the usual complex absolute value, analytic functions are
complex-analytic in the sense of Mathlib's multilinear series. -/
lemma AnalyticAt.analyticAt_complex (h : w∞.AnalyticAt f x) :
    _root_.AnalyticAt ℂ f x :=
  ⟨_, multiSeries_hasF h.hasSeriesAt⟩

lemma AnalyticAt.differentiableAt (h : w∞.AnalyticAt f x) :
    DifferentiableAt ℂ f x :=
  h.analyticAt_complex.differentiableAt

end OAI.NumberTheory.RankCircuits.EC.World
