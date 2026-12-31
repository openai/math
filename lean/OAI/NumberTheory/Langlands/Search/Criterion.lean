module

public import OAI.NumberTheory.Langlands.Search.Cov
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Laplace transform criteria

The principal application is the Gaussian cone criterion below.
-/

/-! Finite-vector law uniqueness from exponential moments. -/

namespace OAI.NumberTheory.Langlands.Search
open MeasureTheory ProbabilityTheory

variable {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private lemma zero_iff_mgf (X : Ω → ℝ) : μ = 0 ↔ mgf X μ 0 = 0 := by
  simp [mgf, measureReal_eq_zero_iff]

public lemma map_eq_of_mgf {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hi : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) μ)
    (h : mgf X μ = mgf Y ν) :
    μ.map X = ν.map Y := by
  refine Measure.ext_of_complexMGF_eq hX.aemeasurable hY.aemeasurable ?_
  have e : integrableExpSet X μ = Set.univ := Set.eq_univ_of_forall hi
  funext z
  apply eqOn_complexMGF_of_mgf' h
  · rw [zero_iff_mgf X, zero_iff_mgf Y, h]
  · simp [e]

public lemma map_eq_of_laplace [Fintype ι]
    {X : ι → Ω → ℝ} {Y : ι → Ω' → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hi : ∀ c : ι → ℝ, Integrable (fun ω => Real.exp (∑ i, c i * X i ω)) μ)
    (h : ∀ c : ι → ℝ,
      (∫ ω, Real.exp (∑ i, c i * X i ω) ∂μ) =
        ∫ ω, Real.exp (∑ i, c i * Y i ω) ∂ν) :
    μ.map (fun ω i => X i ω) = ν.map (fun ω i => Y i ω) := by
  classical
  apply Measure.ext_of_charFunDual
  funext L
  have mX := measurable_pi_iff.mpr hX
  have mY := measurable_pi_iff.mpr hY
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable mX, Measure.map_map L.continuous.measurable mY]
  apply congrArg (fun m => charFun m 1)
  let c (t : ℝ) (i : ι) := t * L (Pi.single i 1)
  have e (t : ℝ) (x : ι → ℝ) : t * L x = ∑ i, c t i * x i := by
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ei : Pi.single i (x i) = x i • (Pi.single i 1 : ι → ℝ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [ei, map_smul, smul_eq_mul, mul_comm (x i), ← mul_assoc]
  refine map_eq_of_mgf (L.continuous.measurable.comp mX)
    (L.continuous.measurable.comp mY) (fun t => ?_) ?_
  · simp_rw [Function.comp_apply, e]
    exact hi _
  · funext t
    simp_rw [mgf, Function.comp_apply, e]
    exact h _

end OAI.NumberTheory.Langlands.Search

/-! Analytic continuation for a mixed Laplace transform along lines. -/

namespace OAI.NumberTheory.Langlands.Search
open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}

private lemma memLp_exp (h : Measurable X)
    (hi : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) μ) (t : ℝ) :
    MemLp (fun ω => Real.exp (t * X ω)) 2 μ := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  simpa only [sq, ← Real.exp_add, add_mul] using hi (t + t)

private lemma integrable_mixed (hX : Measurable X) (hY : Measurable Y)
    (iX : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) μ)
    (iY : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * Y ω)) μ)
    (s t : ℝ) :
    Integrable (fun ω => Real.exp (s * X ω + t * Y ω)) μ := by
  simp only [Real.exp_add]
  exact (memLp_exp hX iX s).integrable_mul (memLp_exp hY iY t)

private lemma analytic_mixed (hX : Measurable X) (hY : Measurable Y)
    (iX : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) μ)
    (iY : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * Y ω)) μ)
    (s : ℝ) :
    AnalyticOnNhd ℝ (fun t => ∫ ω, Real.exp (s * X ω + t * Y ω) ∂μ) Set.univ := by
  let f (ω : Ω) := ENNReal.ofReal (Real.exp (s * X ω))
  have hm : Measurable f := by unfold f; fun_prop
  have ht : ∀ᵐ ω ∂μ, f ω < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have e (ω) : (f ω).toReal = Real.exp (s * X ω) :=
    ENNReal.toReal_ofReal (Real.exp_pos _).le
  have I : integrableExpSet Y (μ.withDensity f) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    change Integrable _ _
    rw [integrable_withDensity_iff_integrable_smul' hm ht]
    simp only [e, smul_eq_mul, ← Real.exp_add]
    exact integrable_mixed hX hY iX iY s t
  have E : (fun t => ∫ ω, Real.exp (s * X ω + t * Y ω) ∂μ) =
      mgf Y (μ.withDensity f) := by
    funext t
    rw [mgf, integral_withDensity_eq_integral_toReal_smul hm ht]
    simp only [e, smul_eq_mul, Real.exp_add]
  rw [E]
  intro t _
  exact analyticOnNhd_mgf _ (by simp [I])

private lemma extend_positive {f g : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) (hg : AnalyticOnNhd ℝ g Set.univ)
    (h : ∀ t, 0 < t → f t = g t) (t) : f t = g t :=
  hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_univ (Set.mem_univ 1)
    ((eventually_gt_nhds zero_lt_one).mono h) (Set.mem_univ t)

end OAI.NumberTheory.Langlands.Search

/-!
## Gaussian cone criterion

A cone of measurable centered Gaussians generates a Gaussian space. Use analytic
continuation of the Laplace formula along lines to pass to differences.
-/

namespace OAI.NumberTheory.Langlands.Search
open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*}

public lemma map_gaussian_of_mgf [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : Measurable X) (v : NNReal)
    (h : ∀ t, mgf X μ t = Real.exp ((v : ℝ) * t ^ 2 / 2)) :
    μ.map X = gaussianReal 0 v := by
  calc
    _ = (gaussianReal 0 v).map id := by
      refine map_eq_of_mgf hX measurable_id (fun t => ?_) ?_
      · exact of_not_not fun hn => (Real.exp_pos _).ne' ((h t).symm.trans (integral_undef hn))
      · rw [mgf_id_gaussianReal]
        funext t
        rw [h, zero_mul, zero_add]
    _ = _ := Measure.map_id

private noncomputable def quad (μ : Measure Ω) (X : Ω → ℝ) : ℝ :=
  ∫ ω, X ω * X ω ∂μ

private lemma quad_smul (X : Ω → ℝ) (t : ℝ) :
    quad μ (t • X) = quad μ X * t ^ 2 := by
  unfold quad
  rw [← integral_mul_const]
  apply integral_congr_ae
  exact .of_forall fun ω => by simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma quad_expand {X Y : Ω → ℝ} (hX : Centered μ X) (hY : Centered μ Y) (t : ℝ) :
    quad μ (X + t • Y) =
    quad μ X + (2 * t) * (∫ ω, X ω * Y ω ∂μ) + t ^ 2 * quad μ Y := by
  have ix : Integrable (fun ω => X ω * X ω) μ := hX.memLp.integrable_mul hX.memLp
  have iy : Integrable (fun ω => Y ω * Y ω) μ := hY.memLp.integrable_mul hY.memLp
  have ixy : Integrable (fun ω => X ω * Y ω) μ := hX.memLp.integrable_mul hY.memLp
  have ixx : Integrable (fun ω => X ω * X ω + 2 * t * (X ω * Y ω)) μ :=
    ix.add (ixy.const_mul _)
  unfold quad
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ix (ixy.const_mul _),
    ← integral_add ixx (iy.const_mul _)]
  apply integral_congr_ae
  exact .of_forall fun ω => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma laplace_sub {X Y : Ω → ℝ} (hX : Centered μ X) (hY : Centered μ Y)
    (h : ∀ t : ℝ, 0 < t → Centered μ (X + t • Y)) :
    (∫ ω, Real.exp ((X - Y) ω) ∂μ) = Real.exp (quad μ (X - Y) / 2) := by
  have hf := analytic_mixed hX.meas hY.meas hX.integrable_exp_mul hY.integrable_exp_mul 1
  simp only [one_mul] at hf
  have hg : AnalyticOnNhd ℝ (fun t : ℝ => Real.exp (quad μ (X + t • Y) / 2)) Set.univ := by
    simp_rw [quad_expand hX hY]
    intro t _
    fun_prop
  have e := extend_positive hf hg (fun t ht => (h t ht).integral_exp) (-1)
  simpa only [sub_eq_add_neg, Pi.add_apply, Pi.neg_apply, neg_one_mul, neg_smul,
    one_smul] using e

/-- Any cone of centered Gaussians is contained in a Gaussian space. -/
public lemma gSpace_of_cone (P : (Ω → ℝ) → Prop)
    (hzero : P 0)
    (hadd : ∀ X Y, P X → P Y → P (X + Y))
    (hsmul : ∀ X, P X → ∀ t : ℝ, 0 ≤ t → P (t • X))
    (h : ∀ X, P X → Centered μ X) :
    ∃ G : GSpace μ, ∀ X, P X → X ∈ G.space := by
  let M : Submodule ℝ (Ω → ℝ) :=
    { carrier := {Z | ∃ X Y, P X ∧ P Y ∧ Z = X - Y}
      zero_mem' := ⟨0, 0, hzero, hzero, (sub_zero _).symm⟩
      add_mem' := by
        rintro _ _ ⟨X, Y, hx, hy, rfl⟩ ⟨U, V, hu, hv, rfl⟩
        exact ⟨_, _, hadd _ _ hx hu, hadd _ _ hy hv, sub_add_sub_comm ..⟩
      smul_mem' := by
        rintro t _ ⟨X, Y, hx, hy, rfl⟩
        rcases le_total 0 t with e | e
        · exact ⟨_, _, hsmul _ hx _ e, hsmul _ hy _ e, smul_sub ..⟩
        · have e' := neg_nonneg.mpr e
          exact ⟨_, _, hsmul _ hy _ e', hsmul _ hx _ e',
            by rw [smul_sub, neg_smul, neg_smul, neg_sub_neg]⟩ }
  have := (h _ hzero).prob
  have meas : ∀ Z ∈ M, Measurable Z := by
    rintro _ ⟨_, _, hx, hy, rfl⟩
    exact (h _ hx).meas.sub (h _ hy).meas
  have lap : ∀ Z ∈ M,
      (∫ ω, Real.exp (Z ω) ∂μ) = Real.exp (quad μ Z / 2) := by
    rintro _ ⟨_, _, hx, hy, rfl⟩
    exact laplace_sub (h _ hx) (h _ hy)
      fun t ht => h _ (hadd _ _ hx (hsmul _ hy t ht.le))
  have cent : ∀ Z ∈ M, Centered μ Z := by
    intro Z hz
    have q : 0 ≤ quad μ Z := integral_nonneg fun _ => mul_self_nonneg _
    refine ⟨meas Z hz, ⟨_, q⟩, map_gaussian_of_mgf (meas Z hz) _ (fun t => ?_)⟩
    have e := lap _ (M.smul_mem t hz)
    rw [quad_smul] at e
    exact e
  exact ⟨GSpace.ofCentered M cent, fun X hX => ⟨X, 0, hX, hzero, (sub_zero _).symm⟩⟩

public lemma Joint.of_sums [Fintype ι] (X : ι → Ω → ℝ)
    (h : ∀ c : ι → ℝ, Centered μ (fun ω => ∑ i, c i * X i ω)) :
    Joint μ X := by
  classical
  let L : (ι → ℝ) →ₗ[ℝ] (Ω → ℝ) :=
    { toFun := fun c ω => ∑ i, c i * X i ω
      map_add' := by intros; funext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; funext; simp [mul_assoc, Finset.mul_sum] }
  have hM : ∀ Y ∈ LinearMap.range L, Centered μ Y := by
    rintro _ ⟨c, rfl⟩
    exact h c
  refine ⟨GSpace.ofCentered _ hM, fun i => ⟨Pi.single i 1, ?_⟩⟩
  funext ω
  simp [L, Pi.single_apply]

end OAI.NumberTheory.Langlands.Search
