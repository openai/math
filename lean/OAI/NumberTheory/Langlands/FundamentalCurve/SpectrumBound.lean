module

public import OAI.NumberTheory.Langlands.HilbRep.OrbitTests
public import OAI.NumberTheory.Langlands.WaveSpectrum
public import OAI.NumberTheory.Langlands.HilbRep.TimeDecomp.Decomp
import OAI.NumberTheory.Langlands.FundamentalCurve.ExactWavesProof
import OAI.NumberTheory.Langlands.HilbRep.Precompact
import OAI.NumberTheory.Langlands.HilbRep.Unitary.DenseModes
import OAI.NumberTheory.Langlands.HilbRep.ModeDecomp
import OAI.NumberTheory.Langlands.HilbRep.Unitary.AverageMode
import OAI.NumberTheory.Langlands.Profile.MeanOps

/-!
# Spectrum bounds

Assembly independent of arithmetic and attainment. From Bessel and the
formula for its cost we get density of modes and upper bounds. Hence
attainment implies saturation (`DenseWaves`). If moreover dual
multiplicities agree, get precise multiplicities.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open _root_.MeasureTheory TimeGroup Filter Topology ArithmeticIntersections
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Inputs for the spectral upper bound. -/
structure SpectrumBound (M : UDual G → Measure ℝ)
    (Reg : Profile G → Prop) (cost : Profile G → ℝ)
    (H : HilbRep (TimeGroup G)) : Prop where
  wave : WaveSpectrum M
  admits (P : Profile G) :
    LowerSemicontinuous P → spectralEnergy M (fun z => P.signal z) < ∞ →
    Reg P ∧ cost P = (spectralEnergy M (fun z => P.signal z)).toReal
  small (U) : U ∈ 𝓝 1 → ∃ P, Reg P ∧ 0 < P.mass ∧ Function.support P ⊆ U
  unitary : H.Unitary
  bessel (P) : Reg P → H.Bessel P (cost P)

namespace SpectrumBound

variable {M : UDual G → Measure ℝ} {Reg : Profile G → Prop}
  {cost : Profile G → ℝ} {H : HilbRep (TimeGroup G)}

private lemma mean_trunc (hu : H.Unitary) (P : LProfile G) (x : H) :
    Tendsto (fun T => (P.trunc T).mean H x) atTop (𝓝 (H.timeAverage P.csig x)) := by
  simp_rw [Profile.mean_apply, hu.timeAverage_apply P.integrable_csig]
  apply tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun T => ((P.trunc T).mean_integrable H x).aestronglyMeasurable) _
    (hu.integrable_timeAverage P.integrable_csig x).norm
  · refine .of_forall fun z => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop |z.1.toAdd|] with T h
    rw [P.signal_trunc, Set.indicator_of_mem, LProfile.csig, Complex.coe_smul]
    exact h
  · refine .of_forall fun T => .of_forall fun z => ?_
    rw [P.signal_trunc, LProfile.csig, Complex.coe_smul, Set.indicator_apply]
    split
    · exact le_rfl
    · simp

variable (b : SpectrumBound M Reg cost H)

include b

open scoped Analysis.Langlands.Frobenius in
theorem orbitTests : H.OrbitTests Reg cost TimeMode.dual (fun p => p.cost M) := by
  intro p z
  obtain ⟨P, hP, hp⟩ := b.wave.group_selector p z
  have hE := hP.hasEnergy b.wave
  rw [← norm_star (P.coord p), ← atMode_csig, hp, p.norm_ρ, Real.sq_sqrt (by positivity),
    div_self p.dim_pos_real.ne', mul_one] at hE
  have ha T := b.admits _ (P.trunc_lower T) (hE.lt_top T)
  refine ⟨P.csig, P.integrable_csig, fun _ => Complex.ofReal_im _, hp, ?_,
    hP.csig.vanishes, fun n => P.trunc n, fun n => (ha n).1, ?_,
    fun x => (mean_trunc b.unitary P x).comp tendsto_natCast_atTop_atTop⟩
  · have hc := conjPair_atMode p p.dual P.integrable_csig
    rw [hp, P.csig_conj] at hc
    exact hc.right_unique (X := p.urep) (Y := p.dual.urep) p.conj_char (.ρ z)
  · have h := ((ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hE.tendsto)
    rw [ENNReal.toReal_ofReal (p.cost_nonneg M)] at h
    exact (h.comp tendsto_natCast_atTop_atTop).congr (fun _ => (ha _).2.symm)

theorem denseModes : H.DenseModes := by
  let I := { U : Set (TimeGroup G) // U ∈ 𝓝 1 }
  choose P hP hpos hs using (fun i : I => b.small i i.prop)
  have : Nonempty I := ⟨Set.univ, Filter.univ_mem⟩
  have : IsCodirectedOrder I :=
    ⟨fun i j => ⟨⟨i.1 ∩ j.1, inter_mem i.2 j.2⟩, Set.inter_subset_left, Set.inter_subset_right⟩⟩
  refine b.unitary.denseModes_of_precompact
    (b.unitary.precompact_of_compact_means (l := atBot) P (.of_forall hpos)
      (fun U hU => ?_) (.of_forall fun i => (b.bessel _ (hP i)).isCompactOperator))
  exact (eventually_le_atBot (⟨U, hU⟩ : I)).mono fun i hi => (hs i).trans hi

open Module

theorem upper (p : TimeMode G) :
    FiniteDimensional ℂ (H.pairSpace p p.dual) ∧
    finrank ℝ (H.pairSpace p p.dual) ≤ 4 * p.cost M :=
  b.orbitTests.upper b.unitary b.bessel _

theorem timeDecomp : Nonempty H.TimeDecomp := by
  refine b.unitary.timeDecomp b.denseModes fun p => ?_
  have := (b.upper p).1
  exact Submodule.finiteDimensional_of_le (le_sup_left : H.mode p ≤ H.pairSpace p p.dual)

variable (ha : ∀ p : TimeMode G, 0 < p.cost M → H.Attains p (4 * p.cost M))

include ha

theorem pair_finrank (p : TimeMode G) :
    (finrank ℝ (H.pairSpace p p.dual) : ℝ) = 4 * p.cost M :=
  b.orbitTests.exact_size b.unitary b.bessel b.denseModes _ (ha _)

theorem denseWaves : H.DenseWaves Reg cost :=
  b.orbitTests.denseWaves b.unitary b.bessel b.denseModes ha

theorem hasWaves (p : TimeMode G) {ι : Type} [Fintype ι]
    (hc : Fintype.card ι = finrank ℝ (H.pairSpace p p.dual))
    {e : ι → H} (he : ∀ i, e i ∈ H.pairSpace p p.dual) :
    H.HasWaves Reg cost e := by
  intro z
  obtain ⟨f, hf, _, hp, hq, _, P, hP, hl, hav⟩ := b.orbitTests p z
  rw [hc, b.pair_finrank ha, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
  refine ⟨P, hP, hl, fun i => ?_⟩
  rw [← b.unitary.timeAverage_pair_eq hf hp hq (he i)]
  exact hav _

omit b ha [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma pair_finrank_formula (hu : H.Unitary) (d : H.TimeDecomp) (p : TimeMode G)
    (h : d.mult p.dual = d.mult p) :
    finrank ℝ (H.pairSpace p p.dual) = 2 * (p.orbitCard * (d.mult p * p.dim)) := by
  classical
  rw [← finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
  unfold HilbRep.pairSpace TimeMode.orbitCard
  split
  · rename_i hp
    rw [p.selfDual_iff.mp hp, sup_idem, d.finrank_mode hu, one_mul]
  rename_i hp
  have := d.finiteDimensional_mode hu p
  have := d.finiteDimensional_mode hu p.dual
  have e := Submodule.finrank_sup_add_finrank_inf_eq (H.mode p) (H.mode p.dual)
  rw [(hu.orthogonal_mode (Ne.symm (mt p.selfDual_iff.mpr hp))).disjoint.eq_bot,
    finrank_bot, add_zero, d.finrank_mode hu, d.finrank_mode hu, p.dim_dual, h] at e
  rw [e, ← two_mul]

theorem predicted_eq (d : H.TimeDecomp) (p : TimeMode G) (h : d.mult p.dual = d.mult p) :
    p.predicted M = d.mult p := by
  have e := b.pair_finrank ha p
  rw [pair_finrank_formula b.unitary d p h, TimeMode.cost] at e
  push_cast at e
  apply mul_left_cancel₀ p.weight_pos.ne'
  linarith

omit ha in
/-- Such a space cannot properly contain a subrepresentation satisfying
the exact dimension formula. -/
theorem surjective {V : HilbRep (TimeGroup G)}
    (hV : ∀ p : TimeMode G, (finrank ℝ (V.pairSpace p p.dual) : ℝ) = 4 * p.cost M)
    (f : V →ₗᵢ[ℂ] H) (hf : ∀ z x, f (V.ρ z x) = H.ρ z (f x)) :
    Function.Surjective f := by
  have hall : (⨆ p, H.mode p) ≤ f.toLinearMap.range := by
    refine iSup_le fun p => ?_
    obtain ⟨fd, hd⟩ := b.upper p
    have eq : (V.pairSpace p p.dual).map f.toLinearMap = H.pairSpace p p.dual := by
      apply Submodule.eq_of_le_of_finrank_le
      · rw [HilbRep.pairSpace, Submodule.map_sup]
        exact sup_le_sup (HilbRep.map_isotypic _ hf) (HilbRep.map_isotypic _ hf)
      rw [← ((V.pairSpace p p.dual).equivMapOfInjective _ f.injective).finrank_eq]
      rw [← hV, ← finrank_mul_finrank ℝ ℂ, ← finrank_mul_finrank ℝ ℂ (V.pairSpace _ _)] at hd
      apply Nat.le_of_mul_le_mul_left _ (show 0 < finrank ℝ ℂ from finrank_pos)
      exact_mod_cast hd
    exact (le_sup_left.trans_eq eq.symm).trans LinearMap.map_le_range
  exact fun x => closure_minimal hall f.isometry.isClosedEmbedding.isClosed_range (b.denseModes x)

end SpectrumBound
end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.FundamentalCurve

lemma attains_transfer {G : Type*} [Group G] [TopologicalSpace G]
    {H V : HilbRep (TimeGroup G)} {p : TimeMode G} {d : ℝ}
    (h : V.Attains p d)
    (f : V →ₗᵢ[ℂ] H) (hf : ∀ z x, f (V.ρ z x) = H.ρ z (f x)) :
    H.Attains p d := by
  obtain ⟨ι, _, e, hc, hi, he⟩ := h
  refine ⟨ι, inferInstance, fun i => f (e i), hc,
    hi.map' (f.toLinearMap.restrictScalars ℝ) (LinearMap.ker_eq_bot.mpr f.injective),
    fun i => ?_⟩
  obtain ⟨l, hl⟩ := he i
  exact ⟨l, fun z => by rw [← hf, f.inner_map_map, hl]⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
