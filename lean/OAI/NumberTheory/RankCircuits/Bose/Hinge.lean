module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hinge uniqueness

A family of hinge integrals that are themselves integrable in the
offset determines a measure away from zero. Used for Bose web cells.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose.Hinge

open MeasureTheory Filter Complex
open scoped RealInnerProductSpace ComplexConjugate

private def φ (t : ℝ) := exp (t*I)
private def J (t : ℝ) := 1 + t*I - φ t

private theorem kernel (t : ℝ) :
    (∫ a in Set.Ioi (0:ℝ), (max 0 (t-a) : ℝ) * φ a) = J (max 0 t) := by
  rcases le_or_gt t 0 with h | h
  · rw [max_eq_left h, show J 0 = 0 by simp [J,φ]]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro a ha
    rw [max_eq_left (sub_nonpos.mpr (le_trans h (Set.mem_Ioi.mp ha).le))]
    simp

  let f (a : ℝ) := -(1 + ((t-a : ℝ):ℂ)*I) * φ a
  rw [max_eq_right h.le,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Set.Ioc 0 t ⊆ Set.Ioi 0 from Set.Ioc_subset_Ioi_self) ?_,
    ← intervalIntegral.integral_of_le h.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=f)]
  · simp [f,J,φ]
    ring
  · intro a ha
    rw [max_eq_right (sub_nonneg.mpr ((Set.uIcc_of_le h.le ▸ ha :
      a ∈ Set.Icc 0 t)).2)]
    have hl := ((((hasDerivAt_id' a).const_sub t).ofReal_comp.mul_const I).const_add 1).neg
    have he := ((hasDerivAt_id' a).ofReal_comp.mul_const I).cexp
    convert! hl.mul he using 1
    dsimp [φ]
    push_cast
    linear_combination (t-a) * exp (a*I) * I_sq
  · apply Continuous.intervalIntegrable
    unfold φ
    fun_prop
  · intro a ha
    have hl : t ≤ a := le_of_not_ge (fun h => ha.2 ⟨ha.1,h⟩)
    rw [max_eq_left (sub_nonpos.mpr hl)]; simp


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]

/-- Hinge transform with no mass at zero. -/
def Transform (μ : Measure E) (f : E → ℝ → ℝ) :=
  (∀ᵐ k ∂μ, k ≠ 0) ∧ ∀ x a, 0 < a →
    Integrable (fun k => max 0 (⟪x,k⟫ - a)) μ ∧
    (∫ k, max 0 (⟪x,k⟫ - a) ∂μ) = f x a

variable [BorelSpace E]
variable {μ : Measure E} [SFinite μ] {f : E → ℝ → ℝ}

private def A (f : E → ℝ → ℝ) (x : E) :=
  ∫ a in Set.Ioi 0, f x a * φ a

private def B (f : E → ℝ → ℝ) (x : E) := A f x + conj (A f (-x))

private theorem half (h : Transform μ f)
    (x : E) (hi : IntegrableOn (f x) (Set.Ioi 0)) :
    Integrable (fun k => J (max 0 ⟪x,k⟫)) μ ∧
    (∫ k, J (max 0 ⟪x,k⟫) ∂μ) = A f x := by
  have ha := ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))
  let g a k := (max 0 (⟪x,k⟫ - a) : ℝ) * φ a
  have hig : Integrable (Function.uncurry g) ((volume.restrict (Set.Ioi 0)).prod μ) := by

    rw [integrable_prod_iff (by unfold Function.uncurry g φ; fun_prop)]
    refine ⟨ha.mono fun a ha => (h.2 x a ha).1.ofReal.mul_const (φ a), hi.integrable.congr ?_⟩
    filter_upwards [ha] with a ha
    rw [← (h.2 x a ha).2]
    simp [Function.uncurry,g,φ,abs_of_nonneg]
  simp_rw [← kernel]
  refine ⟨hig.integral_prod_right, (integral_integral_swap hig).symm.trans ?_⟩
  apply integral_congr_ae
  filter_upwards [ha] with a ha
  simp only [g,integral_mul_const, integral_complex_ofReal, (h.2 x a ha).2]

private theorem transform_J (h : Transform μ f)
    (hi : ∀ x, IntegrableOn (f x) (Set.Ioi 0)) (x : E) :
    Integrable (fun k => J ⟪x,k⟫) μ ∧
    (∫ k, J ⟪x,k⟫ ∂μ) = B f x := by
  have e k : J ⟪x,k⟫ = J (max 0 ⟪x,k⟫) + conj (J (max 0 ⟪-x,k⟫)) := by
    rw [inner_neg_left]
    rcases le_total 0 ⟪x,k⟫ with h | h
    · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h)]
      simp [J,φ]
    · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h)]
      simp [J,φ, ← exp_conj]

  obtain ⟨hp,ep⟩ := half h x (hi _)
  obtain ⟨hn,en⟩ := half h (-x) (hi _)
  have hz : Integrable (fun k => conj (J (max 0 ⟪-x,k⟫))) μ := conjCLE.toContinuousLinearMap.integrable_comp hn
  simp_rw [e]
  exact ⟨hp.add hz, by rw [integral_add hp hz,integral_conj,ep,en]; rfl⟩

open scoped NNReal
private def weight (t : ℝ) : ℝ≥0 := ⟨2-2*Real.cos t,by linarith [Real.cos_le_one t]⟩

private theorem weight_φ (t s : ℝ) :
    (weight t) • (φ s) = J (s+t) + J (s-t) - 2 * J s := by
  have e : (weight t : ℂ) = 2 - φ t - φ (-t) := by
    change (↑(2 - 2 * Real.cos t):ℂ) = _
    unfold φ
    rw [exp_mul_I, exp_mul_I]
    push_cast
    rw [cos_neg,sin_neg]
    ring
  rw [NNReal.smul_def, real_smul,e]
  simp only [J,φ,sub_eq_add_neg,ofReal_add,ofReal_neg,add_mul,exp_add]
  ring


private def shade (μ : Measure E) (x : E) := μ.withDensity (fun k => weight ⟪x,k⟫)

private theorem continuous_weight : Continuous weight :=
  Continuous.subtype_mk (by fun_prop) _

private theorem Transform.shade_formula (h : Transform μ f)
    (hi : ∀ x, IntegrableOn (f x) (Set.Ioi 0)) (x : E) :
    IsFiniteMeasure (shade μ x) ∧
    ∀ y, charFun (shade μ x) y = B f (y+x) + B f (y-x) - 2 * B f y := by
  have hw : Measurable fun k => weight ⟪x,k⟫ :=
    continuous_weight.measurable.comp (by fun_prop)
  have both y : Integrable (fun k => φ ⟪k,y⟫) (shade μ x) ∧
      charFun (shade μ x) y = B f (y+x) + B f (y-x) - 2 * B f y := by
    unfold Hinge.shade
    rw [charFun_apply]
    change Integrable _ _ ∧ (∫ k, φ ⟪k,y⟫ ∂(μ.withDensity (fun k => weight ⟪x,k⟫))) = _
    rw [integrable_withDensity_iff_integrable_smul hw,
      integral_withDensity_eq_integral_smul hw]

    have e k : weight ⟪x,k⟫ • φ ⟪k,y⟫ =
        J ⟪y+x,k⟫ + J ⟪y-x,k⟫ - 2 * J ⟪y,k⟫ := by
      rw [show ⟪k,y⟫ = ⟪y,k⟫ by exact real_inner_comm .., weight_φ,inner_add_left,inner_sub_left]
    simp_rw [e]
    obtain ⟨hp,ep⟩ := transform_J h hi (y+x)
    obtain ⟨hn,en⟩ := transform_J h hi (y-x)
    obtain ⟨hy,ey⟩ := transform_J h hi y
    refine ⟨(hp.add hn).sub (hy.const_mul _), ?_⟩
    rw [integral_sub,integral_add hp hn,integral_const_mul,ep,en,ey]
    · exact hp.add hn
    · exact hy.const_mul _
  refine ⟨?_,fun y => (both y).2⟩
  simpa [φ,integrable_const_iff] using (both 0).1


private def lit (x : E) := {k | weight ⟪x,k⟫ ≠ 0}

omit [SFinite μ] in
private theorem restrict_lit (x : E) :
    μ.restrict (lit x) =
      (shade μ x).withDensity (fun k => (weight ⟪x,k⟫:ENNReal)⁻¹) := by
  classical
  have hm : Measurable (fun k => weight ⟪x,k⟫) :=
    continuous_weight.measurable.comp (by fun_prop)
  have hml : MeasurableSet (lit x) := (measurableSet_eq_fun hm measurable_const).compl
  have e := withDensity_indicator (μ:=μ) hml 1
  rw [withDensity_one] at e
  rw [← e, shade, ← withDensity_mul]
  · apply congrArg
    funext k
    by_cases h : weight ⟪x,k⟫ = 0
    · simp [lit,h]
    · simp [lit,h,ENNReal.mul_inv_cancel]
  · exact hm.coe_nnreal_ennreal
  · exact hm.coe_nnreal_ennreal.inv

open TopologicalSpace
variable [SecondCountableTopology E] [CompleteSpace E]


theorem Transform.unique {ν : Measure E} [SFinite ν] (h : Transform μ f)
    (hn : Transform ν f) (hi : ∀ x, IntegrableOn (f x) (Set.Ioi 0)) :
    μ = ν := by
  have eq (x : E) : shade μ x = shade ν x := by
    obtain ⟨_,e⟩ := h.shade_formula hi x
    obtain ⟨_,e'⟩ := hn.shade_formula hi x
    exact Measure.ext_of_charFun (funext fun y => by rw [e,e'])
  have cov k (hk : k ≠ (0:E)) : k ∈ ⋃ n, lit (denseSeq E n) := by
    rw [Set.mem_iUnion]
    by_contra! hc
    have hzero (x : E) : weight ⟪x,k⟫ = 0 :=
      (denseRange_denseSeq E).induction_on x
        (isClosed_eq (continuous_weight.comp (by fun_prop)) continuous_const)
        (fun n => not_not.mp (hc n))
    have hπ := hzero ((Real.pi / ‖k‖^2) • k)
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (by positivity)] at hπ
    have := congrArg NNReal.toReal hπ
    change 2 - 2 * Real.cos Real.pi = 0 at this
    norm_num at this
  rw [← Measure.restrict_eq_self_of_ae_mem (h.1.mono cov),
    ← Measure.restrict_eq_self_of_ae_mem (hn.1.mono cov),
    Measure.restrict_iUnion_congr]
  intro n
  rw [restrict_lit,restrict_lit,eq]
