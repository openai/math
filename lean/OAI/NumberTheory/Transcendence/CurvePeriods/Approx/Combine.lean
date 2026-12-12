module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Spec
public import OAI.NumberTheory.Transcendence.Exponential.ME.Spec
import OAI.NumberTheory.Transcendence.Curves.PeriodBasic
import Mathlib.Analysis.Complex.IsIntegral

/-!
# Sharp approximation for periods: assembly

Apply the generic results to the period fields using the sharp
subspace theorem. Also work out the examples of π, iπ and π+i.
-/

public section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

namespace Approx

theorem PeriodRank.assemblyStep (rank : RankCore) (iq : IQReal) : PeriodRank :=
  rank _ iq

theorem PeriodLists.assemblyStep (lists : ListsCore) (rank : PeriodRank) : PeriodLists :=
  lists _ rank

theorem PeriodRealLaw.assemblyStep (real : RealCore) (lists : PeriodLists) : PeriodRealLaw :=
  real _ lists

theorem PeriodMV.assemblyStep (mv : MVCore) (lists : PeriodLists) : PeriodMV :=
  mv _ lists

theorem PeriodForm.assemblyStep (form : FormCore) (iq : IQComplex) : PeriodForm :=
  form _ iq

theorem PeriodExtension.assemblyStep (ext : ExtensionCore) (form : PeriodForm) :
    PeriodExtension :=
  ext _ form

theorem PeriodComplexMV.assemblyStep (mv : ComplexMVCore) (ext : PeriodExtension) :
    PeriodComplexMV :=
  mv _ ext

private theorem complex_mem {z : ℂ} (h : IsAlgebraic ℚ z) : z ∈ PeriodComplex :=
  Curves.qbar_subset_periodField <| mem_algebraicClosure_iff.mpr h

private theorem I_alg : IsAlgebraic ℚ Complex.I :=
  (Complex.isIntegral_I ℚ).isAlgebraic

private theorem coe_alg {x : ℝ} (h : IsAlgebraic ℚ x) : IsAlgebraic ℚ (x : ℂ) :=
  h.algHom (algebraMap ℝ ℂ).toRatAlgHom

theorem RealAlgebraicLaw.assemblyStep (alg : RealAlgebraicCore) (lists : PeriodLists) :
    RealAlgebraicLaw :=
  alg _ lists fun _ h ↦ complex_mem (coe_alg h)

theorem ConjStable.assemblyStep : ConjStable :=
  fun _ ↦ Curves.conj_mem_periodField

theorem PeriodComplexLaw.assemblyStep (compl : ComplexCore) (rank : PeriodRank)
    (iq : IQReal) (conj : ConjStable) : PeriodComplexLaw := by
  apply compl PeriodReal PeriodComplex iq rank
  intro z hz
  change (z.re : ℂ) ∈ PeriodComplex ∧ (z.im : ℂ) ∈ PeriodComplex
  rw [Complex.re_eq_add_conj, Complex.im_eq_sub_conj]
  have hm : (2 : ℂ) ∈ PeriodComplex := by simp
  exact ⟨div_mem (add_mem hz (conj z hz)) hm, div_mem (sub_mem hz (conj z hz))
    (mul_mem hm (complex_mem I_alg))⟩

theorem PiPeriod.assemblyStep : PiPeriod := Curves.pi_mem_periodField

theorem PiTranscendental.assemblyStep (hLW : Exponential.ME.LindemannWeierstrass) :
    PiTranscendental := by
  intro h
  let z : qbar := ⟨2 * Real.pi * Complex.I, mul_mem
    (mul_mem (by simp) (mem_algebraicClosure_iff.mpr (coe_alg h)))
    (mem_algebraicClosure_iff.mpr I_alg)⟩
  have hz : z = 0 := LinearIndependent.injective hLW (by
    change Complex.exp (2 * Real.pi * Complex.I) = Complex.exp 0
    rw [Complex.exp_two_pi_mul_I, Complex.exp_zero])
  have hz' : 2 * Real.pi * Complex.I = 0 := congr_arg Subtype.val hz
  simp [Complex.I_ne_zero, Real.pi_ne_zero] at hz'

theorem PiHeadline.assemblyStep (real : PeriodRealLaw) (mem : PiPeriod)
    (ht : PiTranscendental) : PiHeadline :=
  RealLaw.headline real Real.pi mem ht

private theorem rat_alg (q : ℚ) : IsAlgebraic ℚ (q : ℝ) :=
  isAlgebraic_algebraMap q

private theorem pi_no_relation (lines : LinesCircles) (ht : Transcendental ℚ Real.pi) :
    ¬ relation (Real.pi + Complex.I) := by
  rw [lines _ (by simp)]
  rintro (⟨a,ha⟩|⟨a,b,_,heq⟩)
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero] at ha
    exact ht (ha.symm ▸ rat_alg a)
  · have h : Transcendental ℚ (Real.pi - a) := fun hh ↦ ht <| by
      simpa using hh.add (rat_alg a)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at heq
    simp at heq
    apply h.pow (n := 2) (by decide)
    rw [sq, eq_sub_of_add_eq heq]
    simpa using rat_alg (b - 1)

private theorem even_floor (z : ℂ) (h : relation z) (d : ℕ) :
    complexExponent z d = ((d/2 : ℕ) : ℝ) := by
  unfold complexExponent
  split
  · next he =>
      rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0)]
      exact_mod_cast (show d = d/2*2 by have := Nat.even_iff.mp he.1; omega)
  · next he =>
      have hm : ¬Even d := fun e ↦ he ⟨e,h⟩
      rw [Nat.even_iff] at hm
      rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0), sub_eq_iff_eq_add]
      exact_mod_cast (show d = d/2*2+1 by omega)

theorem ComplexExamples.assemblyStep (law : PeriodComplexLaw) (mem : PiPeriod)
    (ht : PiTranscendental) (lines : LinesCircles) : ComplexExamples := by
  have ht' : Transcendental ℚ (Real.pi : ℂ) :=
    fun h ↦ ht ((isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).mp h)
  have mp : (Real.pi : ℂ) ∈ PeriodComplex := mem
  have mi := complex_mem I_alg
  constructor
  · intro d hd
    have hr : relation (Complex.I * Real.pi) := ⟨0,1,0, by simp, by simp⟩
    rw [← even_floor _ hr]
    apply law _ (mul_mem mi mp) (by simp) _ d hd
    exact fun h ↦ ht' (by simpa [← mul_assoc] using I_alg.neg.mul h)
  · intro d hd
    have he : complexExponent (Real.pi + Complex.I) d = ((d:ℝ) - 1)/2 :=
      ite_eq_right (fun h ↦ pi_no_relation lines ht h.2)
    rw [← he]
    apply law _ (add_mem mp mi) (by simp) _ d hd
    exact fun h ↦ ht' (by simpa using h.sub I_alg)

end Approx

namespace Count

open Approx

theorem general_of_independent (inputs : LocalInputs) {S : Finset Nat.Primes}
    {T : System S} {F : Family} (h : T.Independent F) : T.General F :=
  ⟨h.size, inputs.spark _ _ h.arch, fun p ↦ inputs.spark _ _ (h.finite p),
    fun p ↦ inputs.witness F _ (h.size.finite p) (h.finite p) (h.valOK p)⟩

theorem IntegerCount.assemblyStep (core : IntegerCountCore) (inputs : LocalInputs) :
    IntegerCount :=
  fun S E Ep iq ↦ ⟨fun F T hf h ↦ core S E Ep iq F T hf (general_of_independent inputs h),
    core S E Ep iq⟩

theorem PeriodCount.assemblyStep (count : IntegerCount) (iq : IQReal) :
    PeriodCount :=
  count ∅ _ _ iq

theorem PeriodNearest.assemblyStep (core : NearestCore) (count : PeriodCount) :
    PeriodNearest :=
  core _ count

theorem PeriodCubic.assemblyStep (core : CubicCore) (count : PeriodCount)
    (mem : PiPeriod) (pair : CubicPair) : PeriodCubic := by
  obtain ⟨y,hz,hy,hi⟩ := pair
  exact ⟨y, hz, core _ count _ y mem hy hi⟩

end Count

end OAI.NumberTheory.Transcendence.CurvePeriods
