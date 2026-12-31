module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave.WaveGauge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Spectrum
import OAI.NumberTheory.Langlands.LieAlg.LieExp
import OAI.NumberTheory.Langlands.Distribution
import Mathlib.MeasureTheory.Measure.Prokhorov

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave

open LieTheory.Langlands

/-! Representing a second moment by finitely many squares. -/

section

open scoped RealInnerProductSpace

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/- Take orthonormal eigenbasis of the second moment tensor T. Expand B in
its first argument; integrating its second argument against a coordinate yields
application to the corresponding column of T. -/
private lemma psd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : K → E} (h : Continuous X) (μ : Measure K) [IsFiniteMeasure μ] :
    ∃ (n : ℕ) (v : Fin n → E), ∀ B : E →L[ℝ] E →L[ℝ] ℂ,
      (∫ k, B (X k) (X k) ∂μ) = ∑ i, B (v i) (v i) := by
  have int (x : E) : Integrable (fun k => ⟪x, X k⟫ • X k) μ :=
    ((continuous_const.inner h).smul h).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let T : E →ₗ[ℝ] E :=
    { toFun := fun x => ∫ k, ⟪x, X k⟫ • X k ∂μ
      map_add' := by simp [inner_add_left, add_smul, integral_add (int _) (int _)]
      map_smul' := by simp [real_inner_smul_left, mul_smul, integral_smul] }
  have e (x y : E) : ⟪x, T y⟫ = ∫ k, ⟪y, X k⟫ * ⟪x, X k⟫ ∂μ := by
    simpa [T] using ((innerSL ℝ x).integral_comp_comm (int y)).symm
  have hs : T.IsSymmetric := by
    intro x y
    rw [real_inner_comm, e, e]
    simp [mul_comm]
  let b := hs.eigenvectorBasis rfl
  let d := hs.eigenvalues rfl
  have tb (i) : T (b i) = d i • b i := hs.apply_eigenvectorBasis rfl i
  have dpos (i) : 0 ≤ d i := by
    have p : 0 ≤ ⟪b i, T (b i)⟫ := by
      rw [e]
      exact integral_nonneg (fun _ => mul_self_nonneg _)
    simpa [tb, real_inner_smul_right, real_inner_self_eq_norm_sq] using p
  refine ⟨_, fun i => √(d i) • b i, ?_⟩
  intro B
  have exp (x : E) : B x x = ∑ i, B (b i) (⟪b i, x⟫ • x) := by
    conv => lhs; lhs; rw [← b.sum_repr' x]
    simp
  simp_rw [show ∀ k, B (X k) (X k) = _ from fun k => exp (X k)]
  rw [integral_finsetSum _ (fun i _ => (B (b i)).integrable_comp (int (b i)))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [(B (b i)).integral_comp_comm (int (b i))]
  change B (b i) (T (b i)) = _
  rw [tb, map_smul, map_smul, map_smul, smul_apply, smul_smul,
    Real.mul_self_sqrt (dpos i)]

lemma quad_reduce {G : Type*} [Group G] [TopologicalSpace G] {X : K → LieAlg G}
    (h : Continuous X) (μ : Measure K) [IsFiniteMeasure μ] :
    ∃ (n : ℕ) (v : Fin n → LieAlg G), ∀ f,
      (∫ k, quad f 1 (X k) ∂μ) = ∑ i, quad f 1 (v i) := by
  obtain ⟨n, v, p⟩ := psd h μ
  refine ⟨n, v, ?_⟩
  intro f
  let B := (continuousMultilinearCurryFin1 ℝ (LieAlg G) ℂ).toContinuousLinearEquiv
    |>.toContinuousLinearMap |>.comp (leftJet 2 f 1).curryLeft
  have e (x) : quad f 1 x = B x x := by
    change _ = leftJet 2 f 1 (Fin.cons x (fun _ => x))
    exact congrArg (leftJet 2 f 1) (Fin.cons_self_tail (fun _ : Fin 2 => x)).symm
  simpa only [e] using p B

end

/-! Compact blow-up: over a neighborhood of 1 keep a vector X such that
`g = exp(√(a g) X)`. At 1 allow any direction in the bounding ball. -/

section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {a : G → ℝ}

open LieAlg

/- Properties of the compact blow-up used here: directions, measurable lift,
continuous quotient q with fiber value. No direction normalization required;
simply allow all bounded X away from a neighborhood of 1. -/
set_option backward.isDefEq.respectTransparency.types false in
lemma Gauge.blow (ha : Gauge a) :
    ∃ K : Set (G × LieAlg G), IsCompact K ∧
      (∃ lift : G → K, Measurable lift ∧ ∀ g, (lift g).1.1 = g) ∧
      ∀ f, IsGroupTest f → ∃ q : K → ℂ, Continuous q ∧
        (∀ k, a k.val.1 • q k = second f k.val.1) ∧
        ∀ k, k.val.1 = 1 → q k = quad f 1 k.val.2 := by
  classical
  obtain ⟨C, hC, h⟩ := ha.log_le
  obtain ⟨U, hU, ho, hn⟩ := mem_nhds_iff.mp
    ((h.and eventually_exp_log).and eventually_continuousAt_log)
  let S := {p : G × LieAlg G | p.1 ∈ U → exp (√(a p.1) • p.2) = p.1}
  let K := (univ ×ˢ Metric.closedBall 0 (√C)) ∩ S
  refine ⟨K, (isCompact_univ.prod (isCompact_closedBall ..)).inter_right ?_, ?_, ?_⟩
  · simp_rw [S, imp_iff_not_or]
    exact (ho.preimage continuous_fst).isClosed_compl.union
      (isClosed_eq (continuous_exp.comp ((ha.continuous.comp continuous_fst).sqrt.smul
        continuous_snd)) continuous_fst)
  · let v := U.indicator log
    have mv : Measurable v :=
      (show ContinuousOn log U from fun _ hg =>
        (hU hg).2.continuousWithinAt).measurable_piecewise continuousOn_const ho.measurableSet
    let l (g : G) := (g, (√(a g))⁻¹ • v g)
    have mem (g) : l g ∈ K := by
      have b : ‖v g‖ ≤ √(a g) * √C := by
        by_cases hg : g ∈ U
        · rw [show v g = log g from indicator_of_mem hg _, mul_comm, ← Real.sqrt_mul hC.le]
          exact Real.le_sqrt_of_sq_le (hU hg).1.1
        · simp [v, hg]; positivity
      refine ⟨⟨trivial, ?_⟩, ?_⟩
      · simp only [l, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
        by_cases e : √(a g) = 0
        · rw [e]; simp
        · exact (inv_mul_le_iff₀ ((Real.sqrt_nonneg _).lt_of_ne (Ne.symm e))).mpr b
      · intro hg
        change exp (√(a g) • _) = g
        by_cases z : g = 1
        · simp [z, ha.zero]
        · rw [smul_inv_smul₀ (Real.sqrt_pos.2 (ha.pos z)).ne',
            show v g = log g from indicator_of_mem hg _, (hU hg).1.2]
    exact ⟨fun g => ⟨l g, mem g⟩, (measurable_id.prodMk
      (ha.continuous.measurable.sqrt.inv.smul mv)).subtype_mk, fun g => rfl⟩
  · intro f hf
    obtain ⟨w, cw, wz, we⟩ := continuous_second_div hf.smooth
    let ext (p : K) := w (√(a p.1.1), p.1.2)
    have ce : Continuous ext := cw.comp
      ((ha.continuous.comp continuous_subtype_val.fst).sqrt.prodMk continuous_subtype_val.snd)
    let val (p : K) := (a p.1.1)⁻¹ • second f p.1.1
    let q (p : K) := if p.1.1 = 1 then ext p else val p
    have near (p : K) (hp : p.1.1 ∈ U) : q p = ext p := by
      by_cases hz : p.1.1 = 1
      · exact ite_eq_left hz
      rw [show q p = val p from ite_eq_right hz]
      have e := we (√(a p.1.1)) p.1.2
      rw [p.2.2 hp, Real.sq_sqrt (ha.nonneg _)] at e
      simp only [val, ext, e, inv_smul_smul₀ (ha.pos hz).ne']
    refine ⟨q, ?_, ?_, ?_⟩
    · rw [continuous_iff_continuousAt]
      intro p
      have c := (continuous_subtype_val (p := K)).fst.continuousAt (x := p)
      by_cases hz : p.1.1 = 1
      · exact ce.continuousAt.congr
          ((c.eventually (ho.mem_nhds (by simpa only [hz]))).mono fun p hp => (near p hp).symm)
      · have cs : Continuous (second f) :=
          (hf.continuous.add (hf.continuous.comp continuous_inv)).sub continuous_const
        have cv : ContinuousAt val p :=
          ((ha.continuous.continuousAt.comp c).inv₀ (ha.pos hz).ne').smul (cs.continuousAt.comp c)
        exact cv.congr ((c.eventually_ne hz).mono fun p hp => (ite_eq_right hp).symm)
    · intro p
      by_cases hz : p.1.1 = 1
      · rw [hz, ha.zero, zero_smul]
        simp only [second, inv_one]; ring
      · simp only [q, ite_eq_right hz, val, smul_inv_smul₀ (ha.pos hz).ne']
    · intro p hp
      simp [q, hp, ext, ha.zero, wz]

end

/-! Slice limit using bounded gauge moments. -/

@[expose] public section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {a : G → ℝ}

open scoped ENNReal

private def tilt (a : G → ℝ) (σ : Measure G) : Measure G :=
  σ.withDensity (fun g => ENNReal.ofReal (a g))

omit [CompactSpace G] [Group G] [TopologicalSpace G] [IsMatrixLie G] [BorelSpace G] in
private lemma tilt_integral (σ : Measure G) (ha : Measurable a) (hn : ∀ g, 0 ≤ a g)
    (f : G → ℂ) :
    (∫ g, f g ∂tilt a σ) = ∫ g, a g • f g ∂σ := by
  simp only [tilt, integral_withDensity_eq_integral_toReal_smul ha.ennreal_ofReal
    (.of_forall (fun _ => ENNReal.ofReal_lt_top)), ENNReal.toReal_ofReal (hn _)]

omit [CompactSpace G] in
private lemma untilt (ha : Gauge a) {η : Measure G} [IsFiniteMeasure η]
    (hc : IsCentralMeasure η) :
    let τ := tilt (fun g => (a g)⁻¹) η
    IsCentralMeasure τ ∧ τ {1} = 0 ∧ Integrable a τ := by
  have m : Measurable (fun g => ENNReal.ofReal (a g)⁻¹) :=
    ha.continuous.measurable.inv.ennreal_ofReal
  refine ⟨?_, ?_, ?_⟩
  · rw [isCentralMeasure_iff] at hc ⊢
    intro k
    have mk : Measurable (fun g => k * g * k⁻¹) := by fun_prop
    ext s hs
    rw [Measure.map_apply mk hs, tilt, withDensity_apply _ (mk hs), withDensity_apply _ hs]
    nth_rw 2 [← hc k]
    rw [setLIntegral_map hs m mk]
    simp_rw [ha.central]
  · simp [tilt, withDensity_apply, ha.zero]
  · rw [tilt, integrable_withDensity_iff_integrable_smul' m
        (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    refine (integrable_const (1 : ℝ)).mono'
      (m.ennreal_toReal.mul ha.continuous.measurable).aestronglyMeasurable
      (.of_forall fun g => ?_)
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (ha.nonneg g)), smul_eq_mul]
    by_cases z : a g = 0 <;> simp [z]

variable {σ : ℕ → Measure G}

omit [IsMatrixLie G] [CompactSpace G] in
/- Take weak limit on the compactum of the tilted and lifted measures.
By continuity of q this computes slice limit on tests. Fiber restriction gives
PSD part; off fiber we can push to G and untilt to get jumps. -/
private lemma lift_limit (ha : Gauge a) (hi : ∀ n, Integrable a (σ n)) (C : ℝ)
    (hb : ∀ n, (∫ g, a g ∂σ n) ≤ C)
    (U : Ultrafilter ℕ)
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K]
    {lift : G → K} (m : Measurable lift) :
    ∃ Λ : Measure K, IsFiniteMeasure Λ ∧ ∀ q : K → ℂ, Continuous q →
      Tendsto (fun n => ∫ g, a g • q (lift g) ∂σ n) (U : Filter ℕ)
        (𝓝 (∫ p, q p ∂Λ)) := by
  let ν (n : ℕ) := Measure.map lift (tilt a (σ n))
  have b (n) : ν n univ ≤ ENNReal.ofReal C := by
    unfold ν
    rw [Measure.map_apply m MeasurableSet.univ, preimage_univ, tilt,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall ha.nonneg)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  let F (n) : FiniteMeasure K := ⟨ν n, ⟨(b n).trans_lt ENNReal.ofReal_lt_top⟩⟩
  obtain ⟨L, _, hl⟩ := (isCompact_setOfPred_finiteMeasure_le_of_compactSpace
    K C.toNNReal).ultrafilter_le_nhds (U.map F) (by
      rw [le_principal_iff, Ultrafilter.coe_map, mem_map]
      apply mem_of_superset univ_mem
      intro n _
      simpa [FiniteMeasure.mass, F, ENNReal.ofReal] using!
        ENNReal.toNNReal_mono ENNReal.ofReal_ne_top (b n))
  refine ⟨L, inferInstance, ?_⟩
  intro q cq
  have t := (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (show Tendsto F (U : Filter ℕ) (𝓝 L) from hl)
    (.mkOfCompact ⟨q, cq⟩)
  refine t.congr (fun n => ?_)
  change (∫ p, q p ∂(tilt a (σ n)).map lift) = _
  rw [integral_map m.aemeasurable cq.aestronglyMeasurable,
    tilt_integral _ ha.continuous.measurable ha.nonneg]

omit [CompactSpace G] in
private lemma central_limit (ha : Gauge a) (hc : ∀ n, IsCentralMeasure (σ n))
    {η : Measure G} [IsFiniteMeasure η] (l : Filter ℕ) [l.NeBot]
    (t : ∀ q : G → ℂ, Continuous q →
      Tendsto (fun n => ∫ g, a g • q g ∂σ n) l (𝓝 (∫ g, q g ∂η))) :
    IsCentralMeasure η := by
  rw [isCentralMeasure_iff]
  intro k
  have c : Continuous (fun g => k * g * k⁻¹) := by fun_prop
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro p
  rw [integral_map c.measurable.aemeasurable p.continuous.aestronglyMeasurable]
  apply Complex.ofReal_injective
  simp only [← integral_complex_ofReal]
  have cp := Complex.continuous_ofReal.comp' p.continuous
  apply tendsto_nhds_unique (t _ (cp.comp' c))
  refine (t _ cp).congr (fun n => ?_)
  conv => lhs; rw [← (hc n).map_eq k]
  rw [integral_map c.measurable.aemeasurable (show Continuous (fun g => a g • (p g : ℂ))
    from ha.continuous.smul cp).aestronglyMeasurable]
  simp_rw [ha.central]

/-- Limit of the second difference slice. -/
lemma Gauge.slice (ha : Gauge a) (hi : ∀ n, Integrable a (σ n))
    (hc : ∀ n, IsCentralMeasure (σ n)) (C : ℝ)
    (hb : ∀ n, (∫ g, a g ∂σ n) ≤ C) (U : Ultrafilter ℕ) :
    ∃ (τ : Measure G) (m : ℕ) (X : Fin m → LieAlg G), IsCentralMeasure τ ∧
      τ {1} = 0 ∧ Integrable a τ ∧ ∀ f, IsGroupTest f →
        Tendsto (fun n => ∫ g, second f g ∂σ n) (U : Filter ℕ)
          (𝓝 ((∫ g, second f g ∂τ) + ∑ i, quad f 1 (X i))) := by
  obtain ⟨K, hK, ⟨lift, ml, pl⟩, blow⟩ := ha.blow
  have := isCompact_iff_compactSpace.mp hK
  obtain ⟨Λ, hΛ, t⟩ := lift_limit ha hi C hb U ml
  have cp : Continuous (fun p : K => p.1.1) := continuous_subtype_val.fst
  have cv : Continuous (fun p : K => p.1.2) := continuous_subtype_val.snd
  obtain ⟨cu, z, iu⟩ := untilt ha (η := Λ.map (fun p => p.1.1)) (central_limit ha hc
      (U : Filter ℕ) <| by
        intro q cq
        rw [integral_map cp.measurable.aemeasurable cq.aestronglyMeasurable]
        simpa only [pl] using t _ (cq.comp' cp))
  let S := {p : K | p.1.1 = 1}
  have mS : MeasurableSet S := (measurableSet_eq_fun cp.measurable measurable_const)
  obtain ⟨m, X, qX⟩ := quad_reduce cv (Λ.restrict S)
  refine ⟨_, m, X, cu, z, iu, ?_⟩
  intro f hf
  obtain ⟨q, cq, eq, one⟩ := blow f hf
  have mq : Measurable (fun g => (a g)⁻¹ • second f g) :=
    ha.continuous.measurable.inv.smul ((hf.continuous.add
      (hf.continuous.comp continuous_inv)).sub continuous_const).measurable
  rw [tilt_integral _ (show Measurable (fun g => (a g)⁻¹) from ha.continuous.measurable.inv)
      (fun g => inv_nonneg.mpr (ha.nonneg g)),
    integral_map cp.measurable.aemeasurable mq.aestronglyMeasurable, ← qX]
  have off (p : K) : (a p.1.1)⁻¹ • second f p.1.1 = Sᶜ.indicator q p := by
    by_cases hp : p.1.1 = 1
    · rw [indicator_of_notMem (not_not.mpr (show p ∈ S from hp)), hp, ha.zero, inv_zero,
        zero_smul]
    · rw [indicator_of_mem (show p ∈ Sᶜ from hp), ← eq, inv_smul_smul₀ (ha.pos hp).ne']
  simp_rw [off]
  rw [integral_indicator mS.compl,
    ← setIntegral_congr_fun mS (show EqOn q _ S from one), add_comm,
    integral_add_compl mS (cq.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  exact (t q cq).congr (fun n => integral_congr_ae (.of_forall fun g => by
    simpa only [pl] using eq (lift g)))

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave
