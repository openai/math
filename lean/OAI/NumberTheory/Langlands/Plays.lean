module

public import OAI.NumberTheory.Langlands.ReelLive
public import OAI.NumberTheory.Langlands.Roll.Play
public import OAI.NumberTheory.Langlands.EulerData.AtomSpectrum
public import OAI.NumberTheory.Langlands.UnitaryDefs
public import OAI.NumberTheory.Langlands.UOpsDual
public import OAI.Analysis.Langlands.Age.Atoms

import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Pulse
import OAI.Analysis.Langlands.Age.Product
import OAI.NumberTheory.Langlands.FourierCorrelation
import OAI.Analysis.Langlands.Age.Tuned.TunedTrig
import OAI.NumberTheory.Langlands.StepOn.Calculus

/-!
# Realizing pulse costs
-/

public section

open MeasureTheory
open scoped OAI.Analysis.Langlands.Frobenius

namespace OAI.NumberTheory.Langlands

open GroupTheory.Langlands MeasureTheory.Langlands
open GaloisReciprocity.Probe Analysis.Langlands.Age


open _root_.Filter
open scoped Topology

lemma StepOn.ae_continuousAt {Y : Type*} [TopologicalSpace Y] {f : ℝ → Y} (h : Step f) :
    ∀ᵐ x, ContinuousAt f x := by
  obtain ⟨s,hs,h⟩ := h
  have : ∀ᵐ x, x ∉ s := by simpa [ae_iff] using hs.measure_zero (volume : Measure ℝ)
  filter_upwards [this] with x hx
  have e : ∀ᶠ y in 𝓝 x, ∀ t ∈ s, y ≤ t ↔ x ≤ t := by
    refine hs.eventually_all.mpr (fun t ht => ?_)
    rcases lt_trichotomy x t with l|rfl|l
    · exact (gt_mem_nhds l).mono fun _ hy => iff_of_true (le_of_lt hy) l.le
    · contradiction
    · exact (lt_mem_nhds l).mono fun _ hy => iff_of_false (not_le.mpr hy) (not_le.mpr l)
  exact continuousAt_const.congr (e.mono fun y h' =>
    (h (Set.mem_univ y) (Set.mem_univ x) h').symm)

namespace GaloisReciprocity.Probe.Pulse

open Analysis.Langlands

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G] {p : Pulse}

open TimeGroup

lemma Basic.age (hp : p.Basic) {l : G → ℝ} (hl : Tuned l)
    (hz : ∫ x, l x ∂haarProb G = 0) :
    ∃ f : Age G, (∀ z, f z = p.a z.1.toAdd * l z.2) ∧ H f = 0 ∧ V f = 0 := by

  let g := fun x : Multiplicative ℝ => p.a x.toAdd
  let f := fun z : TimeGroup G => g z.1 * l z.2
  have fm : Measurable p.f := Measurable.mul (by fun_prop) hp.step.measurable
  have fc : ∀ᵐ x, ContinuousAt p.f x :=
    hp.step.ae_continuousAt.mono fun x h => ContinuousAt.mul (by fun_prop) h
  have hf : Regular (Age.signal f) := by
    have := (regular_pitch_corr (G := G) hp.input_f fm fc).mul_tuned hl
    simp_rw [Pulse.f, mul_assoc] at this
    exact this
  refine ⟨Age.mk f hf, fun _ => rfl, ?_, ?_⟩
  · change ∫ z, g z.1 * l z.2 ∂volume.prod (haarProb G) = _
    rw [integral_prod_mul, hz, mul_zero]
  · change ∫ z, Real.exp z.1.toAdd * (g z.1 * l z.2) ∂volume.prod (haarProb G) = _
    simp_rw [← mul_assoc]
    rw [integral_prod_mul (fun x => Real.exp x.toAdd * g x) l, hz, mul_zero]


lemma Basic.age_Q [WeilFormula] (hp : p.Basic)
    {M : Score G} {Z : UDual G → Measure ℝ} (hm : M.Atoms Z)
    {l : G → ℝ} (hl : Continuous l)
    {f : Age G} (hf : ∀ z, f z = p.a z.1.toAdd * l z.2)
    {s : Finset (UDual G)} (hs : ∀ X : UDual G, X ∉ s → X.fourier (fun x => l x) = 0)
    {D : UDual G → EulerData ℚ}
    (hD : ∀ X ∈ s, (D X).AtomSpectrum (Z X) 0) :
    M.Q f = ∑ X ∈ s, ‖X.fourier (fun x => l x)‖ ^ 2 * (-(D X).half p.corr).re := by
  have hsample (X : UDual G) (t : ℝ) :
      f.sample X t = angFT (fun x => (p.f x : ℂ)) t • X.fourier (fun x => l x) := by
    have e : (fun z => (f.sig z : ℂ)) = fun z => (p.f z.1.toAdd : ℂ) * l z.2 := by
      ext z
      change ((rt z * f z : ℝ) : ℂ) = _
      simp [hf, rt, Pulse.f, mul_assoc]
    rw [Age.sample, e]
    exact _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.sample_sep hp.input.integrable (integrable_haarProb_continuous (Complex.continuous_ofReal.comp hl)) X t
  have hs' (X : UDual G) (hX : X ∉ s) : ∑' t, atom Z f X t = 0 := by
    simp [atom, hsample, hs X hX]

  rw [Score.Q, ← (hm f).tsum_eq, (hm f).summable.tsum_prod]
  simp only [Function.uncurry_apply_pair]
  rw [tsum_eq_sum hs', Finset.sum_div]
  refine Finset.sum_congr rfl fun X hX => ?_
  simp only [atom, hsample, norm_smul, mul_pow, ← mul_assoc, tsum_mul_right]
  rw [((hD X hX).half hp.input).tsum_eq]
  rw [Complex.neg_re, corr]
  ring

end GaloisReciprocity.Probe.Pulse


private noncomputable def corr {G : Type} [Group G] [TopologicalSpace G]
    [IsCompactLie G] [MeasurableSpace G] [BorelSpace G]
    (l : G → ℝ) (k : G) : ℝ :=
  ∫ x, l x * l (x * k⁻¹) ∂haarProb G

section
variable {G : Type} [Group G] [TopologicalSpace G]
  [IsCompactLie G] [MeasurableSpace G] [BorelSpace G]
  {l : G → ℝ}

omit [MeasurableSpace G] [BorelSpace G] in
private lemma continuous_conj (k : G) : Continuous (fun u => u*k*u⁻¹) := by fun_prop

private lemma continuous_corr (hl : Continuous l) : Continuous (corr l) := by
  unfold corr
  conv => arg 1; ext k; rw [← setIntegral_univ]
  exact continuous_parametric_integral_of_continuous (by unfold Function.uncurry; fun_prop)
    isCompact_univ

private lemma integral_corr (hl : Continuous l) :
    ∫ k, corr l k ∂haarProb G = (∫ x, l x ∂haarProb G) ^ 2 := by
  unfold corr
  rw [integral_integral_swap]
  · simp_rw [integral_const_mul]
    have h x :
        ∫ k, l (x * k⁻¹) ∂haarProb G = ∫ k, l k ∂haarProb G :=
      (integral_inv_eq_self (fun k => l (x*k)) _).trans (integral_mul_left_eq_self l x)
    simp_rw [h, integral_mul_const, sq]
  · exact Continuous.integrable_of_hasCompactSupport (by unfold Function.uncurry; fun_prop)
      (HasCompactSupport.of_compactSpace _)


private lemma supports (hl : Tuned l) (hz : ∫ k, l k ∂haarProb G = 0) :
    ∃ s : Finset (UDual G), 1 ∉ s ∧ ∀ X : UDual G, X ∉ s → X.fourier (fun x => l x) = 0 := by
  let f : C(G,ℂ) := ⟨_,hl.ofReal.continuous⟩
  have hm := finite_fourier_support (hl.ofReal.mem_trig f)
  refine ⟨hm.toFinset, ?_, fun X hx => not_ne_iff.mp (mt hm.mem_toFinset.mpr hx)⟩
  rw [hm.mem_toFinset, Set.mem_ofPred_eq, not_not]
  change (∫ k, (l k : ℂ) • (1 : UDual G).ρ k⁻¹ ∂haarProb G) = 0
  simp_rw [UDual.ρ_one, integral_smul_const, integral_complex_ofReal, hz]
  simp

private lemma center_corr (hl : Continuous l)
    {s : Finset (UDual G)} (hs : ∀ X : UDual G, X ∉ s → X.fourier (fun x => l x) = 0)
    (k : G) :
    ((∫ u, corr l (u * k * u⁻¹) ∂haarProb G : ℝ) : ℂ) =
      ∑ X ∈ s, ((‖X.fourier (fun x => l x)‖ ^ 2 : ℝ) : ℂ) * X.char k⁻¹ := by
  let f : C(G,ℂ) := ⟨_,Complex.continuous_ofReal.comp hl⟩
  have h := autocorrelation_right (f := f) hs k⁻¹
  simpa [corr, ← integral_complex_ofReal, mul_assoc, f, Function.comp_def] using h

end


/-- Pulse play from atomic data and the analytic law on each nontrivial mode.
The inverse in the autocorrelation means we match character costs with **dual**
coefficients. -/
theorem Roll.play_of_atoms [WeilFormula]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    (S : Roll K) (D : Param K → EulerData ℚ)
    (h : ∀ q : LieQuotient K, ∃ Z, (S.score q).Atoms Z ∧
      ∀ X : UDual q.G, X ≠ 1 → (D (X.dual.toParam.comp q.proj)).AtomSpectrum (Z X) 0) :
    S.Play D := by
  intro q p hp ι _ l hl H hH hm
  obtain ⟨Z, hZ, hD⟩ := h q
  have cl i := (hl i).continuous
  have cc i := continuous_corr (cl i)
  have projInt (g : q.G → ℝ) (cg : Continuous g) :
      ∫ x, g (q.proj x) ∂haarProb K = ∫ y, g y ∂haarProb q.G :=
    int_mp (haarProb_preserving _ q.proj_surjective) cg.aestronglyMeasurable
  have hh k : H k = ∑ i, corr (l i) (q.proj k) := by
    rw [hH k, integral_finsetSum]
    · rfl
    · exact fun _ _ => integrable_haarProb_continuous (by fun_prop)
  have hm0 : ∑ i : ι, (∫ x, l i x ∂haarProb q.G) ^ 2 = 0 := by
    rw [← hm]
    simp_rw [hh]
    rw [integral_finsetSum]

    · exact Finset.sum_congr rfl fun i _ =>
        ((projInt _ (cc i)).trans (integral_corr (cl i))).symm
    · exact fun i _ => integrable_haarProb_continuous ((cc i).comp q.proj.continuous)
  have hz i : ∫ x, l i x ∂haarProb q.G = 0 :=
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hm0 i
      (Finset.mem_univ _))
  choose f hf hfh hfv using fun i => hp.age (hl i) (hz i)
  refine ⟨f,hf,hfh,hfv,?_⟩
  choose s hs hsum using fun i => supports (hl i) (hz i)
  let w i (X : UDual q.G) := ‖X.fourier (fun x => l i x)‖ ^ 2
  let P (X : UDual q.G) := X.dual.toParam.comp q.proj
  refine ⟨Σ i, ↥(s i), inferInstance, fun a => P a.2, fun a => w a.1 a.2,
    fun _ => sq_nonneg _, ?_, ?_⟩
  · intro k
    rw [Fintype.sum_sigma]
    simp_rw [hh, map_mul, map_inv]
    rw [integral_finsetSum, Complex.ofReal_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [projInt (fun u => corr (l i) (u * q.proj k * u⁻¹)) ((cc i).comp (continuous_conj _)),
        center_corr (cl i) (hsum i),
        Finset.sum_coe_sort (s i) (fun X => (w i X : ℂ) * (P X).char k)]
      simp [P,w]
    · exact fun i _ => integrable_haarProb_continuous (((cc i).comp (continuous_conj _)).comp q.proj.continuous)

  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_coe_sort (s i) (fun X => w i X * (-((D (P X)).half p.corr).re))]
    exact hp.age_Q hZ (cl i) (hf i) (hsum i) (D := fun X => D (P X))
      (fun X hx => hD X (by rintro rfl; exact hs i hx))

end OAI.NumberTheory.Langlands


namespace OAI.NumberTheory.Langlands

theorem Roll.Live.play [WeilFormula]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.HasLoc K]
    {S : Roll K} (h : S.Live) : S.Play Param.ratEuler := by
  refine S.play_of_atoms _ (fun q => ?_)
  obtain ⟨Z,a,e⟩ := h q
  refine ⟨Z,a,fun X hx => ?_⟩
  rw [← UDual.poleNum_zero hx]
  exact e X

end OAI.NumberTheory.Langlands
