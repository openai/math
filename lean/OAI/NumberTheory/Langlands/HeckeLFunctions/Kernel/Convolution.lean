module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.FieldTrace
public import OAI.NumberTheory.Langlands.Harmonic.ScalarGraph
import OAI.Analysis.Langlands.ConvCont
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Convolution identities for kernels

Paper 3, §§9,26.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open Analysis.Langlands

open _root_.MeasureTheory CompactlySupported TimeGroup

section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [T2Space G] [LocallyCompactSpace G]

/-- Usual group convolution. -/
@[no_expose] def starHaar (μ : Measure G) [μ.IsHaarMeasure] (b c : C_c(G, ℂ)) :
    C_c(G, ℂ) :=
  let hb := IsSignal.of_continuous b.continuous b.hasCompactSupport
  let hc := IsSignal.of_continuous c.continuous c.hasCompactSupport
  ⟨⟨mulConv μ b c, hb.continuous_mulConv hc⟩, (hb.mulConv hc).hasCompactSupport⟩

lemma starHaar_apply (μ : Measure G) [μ.IsHaarMeasure] (b c : C_c(G, ℂ)) (x) :
    starHaar μ b c x = ∫ y, b y * c (y⁻¹ * x) ∂μ := by rfl

private lemma starHaar_acts
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [CompleteSpace V]
    (μ : Measure G) [μ.IsHaarMeasure] (b c : C_c(G, ℂ)) {A : G → V}
    (h : Continuous A) {T : V →L[ℂ] V}
    (ht : ∀ y, T (A y) = ∫ z, c z • A (y*z) ∂μ) :
    (∫ x, starHaar μ b c x • A x ∂μ) = T (∫ y, b y • A y ∂μ) := by
  simp_rw [starHaar_apply, ← integral_smul_const]
  rw [integral_integral_swap_of_hasCompactSupport, ← T.integral_comp_comm]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [map_smul, ht, ← integral_smul,
      ← integral_mul_left_eq_self (fun x => (b y * c (y⁻¹ * x)) • A x) y]
    simp_rw [inv_mul_cancel_left, mul_smul]
  · exact (b.continuous.smul h).integrable_of_hasCompactSupport
      b.hasCompactSupport.smul_right
  · unfold Function.uncurry
    fun_prop
  · apply HasCompactSupport.of_support_subset_isCompact
      ((b.hasCompactSupport.mul c.hasCompactSupport).prod b.hasCompactSupport)
    rintro ⟨x,y⟩ (hn : (b y * c (y⁻¹*x)) • A x ≠ 0)
    obtain ⟨hb,hc⟩ := mul_ne_zero_iff.mp (left_ne_zero_of_smul hn)
    have hb' := subset_tsupport _ hb
    exact ⟨⟨_,hb',_,subset_tsupport _ hc,mul_inv_cancel_left ..⟩,hb'⟩

end

section

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  (H : Harmonic K)

theorem scalar_average_convolution (b c : C_c(TimeGroup K, ℂ)) (x) :
    H.average (starHaar (kappa K) b c) x = H.average c (H.average b x) := by
  rw [H.average_apply, H.average_apply b]
  refine starHaar_acts _ _ _ (H.continuous_unaryPull x) ?_
  intro y
  simp_rw [H.average_apply, H.unaryPull_mul]

/-- Composition via the cube gives the graph kernel of group convolution. -/
theorem scalar_convolution [Nontrivial H] {b c} {w w' : H.R 2}
    (hb : H.KernelGraph b w) (hc : H.KernelGraph c w') :
    H.KernelGraph (starHaar (kappa K) b c) (H.scalarChart.cube w w') := by
  rw [H.kernelGraph_iff, ← H.scalar_valid]
  refine ⟨(H.scalar_diagonal.cube
      ((H.scalar_valid w).mpr hb.homog)
      ((H.scalar_valid w').mpr hc.homog)).1, ContinuousLinearMap.ext fun x => ?_⟩
  rw [scalar_average_convolution, ← hb.action, ← hc.action]
  exact Chart.act_cube H.scalar_compatible w w' x

end

open HilbRep

namespace TimeTest

/-- Ordinary convolution on the time variable. -/
@[no_expose] def starTime (f g : TimeTest) : TimeTest where
  val x := ∫ y, f y * g (x - y)
  smooth := g.compact.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
    f.continuous.locallyIntegrable g.smooth
  compact := f.compact.convolution (ContinuousLinearMap.mul ℝ ℂ) g.compact

lemma starTime_apply (f g : TimeTest) (x) :
    f.starTime g x = ∫ y, f y * g (x - y) := by rfl

private def test (f : TimeTest) : C_c(Multiplicative ℝ, ℂ) :=
  ⟨⟨fun x => pulse f x.toAdd, continuous_pulse f.continuous⟩,
    hasCompactSupport_pulse f.compact⟩

private lemma test_starTime (f g : TimeTest) :
    test (f.starTime g) = starHaar volume f.test g.test := by
  ext1 x
  rw [starHaar_apply]
  change pulse (f.starTime g) x.toAdd =
    ∫ y, pulse f y * pulse g (-y + x.toAdd)
  rw [pulse, starTime_apply, ← integral_mul_const]
  congr 1
  ext1 y
  rw [pulse, pulse, show -y + x.toAdd = x.toAdd - y by ring]
  have e : (Real.exp (-x.toAdd / 2) : ℂ) =
      (Real.exp (-y / 2) : ℂ) * Real.exp (-(x.toAdd - y) / 2) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  rw [e]
  ring

private lemma integrate_test (V : HilbRep (Multiplicative ℝ)) (f : TimeTest) (v) :
    V.integrate f v = ∫ x, f.test x • V.ρ x v :=
  V.integrate_apply f.continuous f.compact v

theorem integrate_starTime (V : HilbRep (Multiplicative ℝ)) (f g : TimeTest) :
    V.integrate (f.starTime g) = V.integrate g ∘L V.integrate f := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.comp_apply, integrate_test, test_starTime, integrate_test V f]
  refine starHaar_acts _ _ _ (V.continuous_ρ v) ?_
  intro y
  simp_rw [integrate_test, mul_comm y, map_mul]
  rfl

end TimeTest

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [LocalReg K] {H : Harmonic K}
  {B : OpenSubgroup K} {E : HilbRep (TimeGroup B)} [FiniteDimensional ℂ E]

/-- Composition via the cube gives the kernel at time convolution. -/
theorem FieldTrace.convolution
    (h : (H.fieldChart E B.index).Diagonal)
    {f g : TimeTest} {w w' w''}
    (hf : FieldTrace H E f w)
    (hg : FieldTrace H E g w')
    (hfg : FieldTrace H E (f.starTime g) w'') :
    (H.fieldChart E B.index).cube w w' = w'' := by
  have k := h.cube hf.valid hg.valid
  refine h.ext k.1 hfg.valid fun d => ?_
  rw [k.2, hfg.acts, hf.acts, hg.acts, TimeTest.integrate_starTime]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
