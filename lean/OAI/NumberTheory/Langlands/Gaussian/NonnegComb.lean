module

public import OAI.NumberTheory.Langlands.GaussianBasic
import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Nonnegative combinations determine Gaussianity

For a finite-dimensional random vector, it suffices to know all nonnegative
linear combinations of coordinates are Gaussian. For any two such `X, Y`,
`X + rY` is Gaussian for `r ≥ 0`. Analytic continuation in `r` shows the same
for `r = -1`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace OAI.NumberTheory.Langlands


namespace Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}

lemma memLp_two_exp_of_map (h : HasGaussianLaw X μ) (t : ℝ) :
    MemLp (fun ω ↦ Real.exp (t * X ω)) 2 μ := by
  rw [memLp_two_iff_integrable_sq (integrable_exp_of_map h t).1]
  simpa [two_mul, add_mul, Real.exp_add, sq] using integrable_exp_of_map h (2 * t)

/-- Analyticity in `r` of the MGF of `X + rY`, at any fixed argument `t`.
Use the MGF of `Y` after an exponential tilt by `tX`. -/
lemma analytic_mgf_linear (hx : HasGaussianLaw X μ) (hy : HasGaussianLaw Y μ)
    (t r : ℝ) : AnalyticAt ℝ (fun s ↦ mgf (fun ω ↦ X ω + s * Y ω) μ t) r := by
  let ν := μ.tilted (fun ω ↦ t * X ω)
  have := prob_of_map hx
  have hint := integrable_exp_of_map hx t
  have hd : integrableExpSet Y ν = Set.univ := by
    refine Set.eq_univ_of_forall fun a ↦ (integrable_tilted_iff hint _).mpr ?_
    exact (memLp_two_exp_of_map hx t).integrable_mul (memLp_two_exp_of_map hy a)
  have he : (fun s ↦ mgf (fun ω ↦ X ω + s * Y ω) μ t) =
      fun s ↦ mgf Y ν (t * s) * mgf X μ t := by
    ext s
    have h0 := (mgf_pos hint).ne'
    unfold ν
    unfold mgf at *
    rw [integral_exp_tilted _ (fun ω ↦ t * s * Y ω)]
    rw [div_mul_cancel₀ _ h0]
    simp only [mul_add, mul_assoc, Pi.add_apply]
  rw [he]
  have h : AnalyticAt ℝ (mgf Y ν) (t * r) := analyticAt_mgf (by simp [hd])
  exact (h.comp (analyticAt_const.mul analyticAt_id)).mul analyticAt_const


lemma map_add_of_nonneg (hy : HasGaussianLaw Y μ)
    (h : ∀ s : ℝ, 0 ≤ s → HasGaussianLaw (fun ω ↦ X ω + s * Y ω) μ) (r : ℝ) :
    HasGaussianLaw (fun ω ↦ X ω + r * Y ω) μ := by
  let Z (s : ℝ) := fun ω ↦ X ω + s * Y ω
  have hx : HasGaussianLaw X μ := by simpa using h 0 le_rfl
  have := prob_of_map hx
  have ix := memLp_of_map hx 2 (by simp)
  have iy := memLp_of_map hy 2 (by simp)
  have hm : AEMeasurable (Z r) μ := ix.aemeasurable.add (iy.aemeasurable.const_mul _)
  refine ⟨hm, ?_⟩
  suffices μ.map (Z r) = gaussianReal (∫ ω, Z r ω ∂μ) (variance (Z r) μ).toNNReal by
    change IsGaussian (μ.map (Z r))
    rw [this]
    infer_instance
  refine map_eq_of_mgf hm (fun t ↦ ?_)
  rw [Real.coe_toNNReal _ (variance_nonneg _ _)]
  have h1 : AnalyticOnNhd ℝ (fun s ↦ mgf (Z s) μ t) Set.univ :=
    fun s _ ↦ analytic_mgf_linear hx hy t s
  have h2 : AnalyticOnNhd ℝ
      (fun s ↦ Real.exp ((∫ ω, Z s ω ∂μ) * t + variance (Z s) μ * t ^ 2 / 2)) Set.univ := by
    have eq1 (s : ℝ) : (∫ ω, Z s ω ∂μ) = (∫ ω, X ω ∂μ) + s * ∫ ω, Y ω ∂μ := by
      unfold Z
      rw [integral_add (ix.integrable (by norm_num)) ((iy.integrable (by norm_num)).const_mul _),
        integral_const_mul]
    have eq2 (s : ℝ) : variance (Z s) μ =
        variance X μ + s ^ 2 * variance Y μ + 2 * s * covariance X Y μ := by
      simpa using variance_linear ix iy 1 s
    simp_rw [eq1, eq2]
    intro s _
    fun_prop
  refine h1.eqOn_of_preconnected_of_eventuallyEq h2 isPreconnected_univ
    (Set.mem_univ (1 : ℝ)) ?_ (Set.mem_univ r)
  filter_upwards [le_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with s hs
  exact mgf_eq (h s hs) t

/-- A pair is Gaussian as soon as all strictly positive linear combinations are Gaussian. -/
lemma of_pos_pair {ρ : Measure (ℝ × ℝ)}
    (h : ∀ a b : ℝ, 0 < a → 0 < b → IsGaussian (ρ.map (fun x ↦ a * x.1 + b * x.2))) :
    IsGaussian ρ := by
  refine of_pair fun a b ↦ ?_
  let c := |a| + 1
  let d := |b| + 1
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := by unfold d; positivity
  let Y (x : ℝ × ℝ) := c * x.1 + d * x.2
  let X (x : ℝ × ℝ) := (a + c) * x.1 + (b + d) * x.2
  have he (s : ℝ) : (fun x ↦ X x + s * Y x) =
      fun x ↦ (a + c + s * c) * x.1 + (b + d + s * d) * x.2 := by
    ext; unfold X Y; ring
  have eq : (fun x : ℝ × ℝ ↦ a * x.1 + b * x.2) = fun x ↦ X x + -1 * Y x := by
    rw [he]
    ext; ring
  rw [eq]
  refine (map_add_of_nonneg (μ := ρ) (X := X) (Y := Y)
    ⟨by unfold Y; fun_prop, h c d hc hd⟩ (fun s hs ↦ ?_) (-1)).isGaussian_map
  refine ⟨by unfold X Y; apply Measurable.aemeasurable; fun_prop, ?_⟩
  rw [he]
  refine h _ _ (add_pos_of_pos_of_nonneg ?_ (mul_nonneg hs hc.le))
    (add_pos_of_pos_of_nonneg ?_ (mul_nonneg hs hd.le))
  · unfold c; linarith [neg_le_abs a]
  · unfold d; linarith [neg_le_abs b]

lemma of_nonneg_pair {ρ : Measure (ℝ × ℝ)}
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IsGaussian (ρ.map (fun x ↦ a * x.1 + b * x.2))) :
    IsGaussian ρ :=
  of_pos_pair (fun a b ha hb ↦ h a b ha.le hb.le)

variable {ι : Type*} [Fintype ι] {ρ : Measure (ι → ℝ)}

lemma of_pi
    (h : ∀ a : ι → ℝ, IsGaussian (ρ.map (fun x ↦ ∑ i, a i * x i))) :
    IsGaussian ρ := by
  classical
  refine isGaussian_of_isGaussian_map (fun L ↦ ?_)
  have e : ⇑L = fun x ↦ ∑ i, L (Pi.single i 1) * x i := by
    ext x
    have : x = ∑ i, x i • Pi.single i (1 : ℝ) := by
      ext i
      simp [Pi.single_apply]
    conv_lhs => rw [this]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [e]
  exact h _

/-- Positive combinations criterion for a finite tuple. -/
lemma of_pos_pi
    (h : ∀ a : ι → ℝ, (∀ i, 0 < a i) → IsGaussian (ρ.map (fun x ↦ ∑ i, a i * x i))) :
    IsGaussian ρ := by
  refine of_pi fun a ↦ ?_
  let b (i : ι) := |a i| + 1
  have hb (i : ι) : 0 < b i := by unfold b; positivity
  let Y (x : ι → ℝ) := ∑ i, b i * x i
  let X (x : ι → ℝ) := ∑ i, (a i + b i) * x i
  have he (s : ℝ) : (fun x ↦ X x + s * Y x) =
      fun x ↦ ∑ i, (a i + b i + s * b i) * x i := by
    ext
    simp only [X, Y, Finset.mul_sum, add_mul, mul_assoc, Finset.sum_add_distrib]
  have eq : (fun x : ι → ℝ ↦ ∑ i, a i * x i) = fun x ↦ X x + -1 * Y x := by
    rw [he]
    simp
  rw [eq]
  refine (map_add_of_nonneg (μ := ρ) (X := X) (Y := Y)
    ⟨by unfold Y; apply Measurable.aemeasurable; fun_prop, h b hb⟩ (fun s hs ↦ ?_) (-1)).isGaussian_map
  refine ⟨by unfold X Y; apply Measurable.aemeasurable; fun_prop, ?_⟩
  rw [he]
  refine h _ (fun i ↦ add_pos_of_pos_of_nonneg ?_ (mul_nonneg hs (hb i).le))
  unfold b
  linarith [neg_le_abs (a i)]

lemma of_nonneg_pi
    (h : ∀ a : ι → ℝ, (∀ i, 0 ≤ a i) → IsGaussian (ρ.map (fun x ↦ ∑ i, a i * x i))) :
    IsGaussian ρ :=
  of_pos_pi (fun a ha ↦ h a (fun i ↦ (ha i).le))

end Gaussian

end OAI.NumberTheory.Langlands
