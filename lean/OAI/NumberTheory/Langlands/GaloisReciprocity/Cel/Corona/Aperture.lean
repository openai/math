module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Rate
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Clear
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Flash
import OAI.GroupTheory.Langlands.FejerExist
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Resolvent moments, by prism input
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


namespace Corona

open GroupTheory.Langlands MeasureTheory.Langlands

variable (s : Corona L) {f g : Frame L} {T : Finset (Mode L)}

@[expose] public def aperture (a : ℝ) (i : Mode L) :=
  (a + costStar) / (a + s.rate i)

lemma measure_of_sunny (hf : Sunny f) :
    ∃ ν : Measure L.G, ∀ i : Mode L,
      (∫ x, conj (i.e x) ∂ν) = i.facet f 1 := by
  refine ⟨weightMeasure (haarProb L.G) (pale f), fun i => ?_⟩
  rw [integral_weightMeasure (pale_signal _).measurable hf.pos,
    i.eval_one,Frame.inner_def]
  simp [Complex.real_smul,hf.lift,mul_comm]

lemma aperture_start {a : ℝ} (ha : |costStar| < a) (k : FejerKernel L.H) :
    ∃ ν : ProbabilityMeasure L.G, ∀ i : Mode L,
      (∫ x, i.e x ∂(ν : Measure L.G)) =
      (s.aperture a i : ℂ) * k.weight i.root * i.peak := by
  obtain ⟨g,su,eq⟩ := s.clear_solution ha (trig_prism k) (sunny_prism k)
  have hp : 0 < a + costStar := by linarith [neg_le_abs costStar]
  obtain ⟨ν,e⟩ := measure_of_sunny (su.smul hp.le)
  have q (i : Mode L) : (∫ x, i.e x ∂ν) =
      (s.aperture a i : ℂ) * k.weight i.root * i.peak := by
    apply (starRingEnd ℂ).injective
    rw [← integral_conj,e, ← Complex.coe_smul,map_smul,eq,i.prism_facet]
    simp [aperture]
    ring
  have m := q .scalar
  have w : k.weight 1 = 1 := by simp [k.weight_eq]
  simp [Mode.root,w,Mode.peak,aperture,s.star_cost,hp.ne',Mode.e] at m
  have prob : IsProbabilityMeasure ν := ⟨(ENNReal.toReal_eq_one_iff _).mp m⟩
  exact ⟨⟨ν,prob⟩,q⟩

public lemma aperture_law {a : ℝ} (ha : |costStar| < a) :
    ∃ ν : Measure L.G, IsProbabilityMeasure ν ∧ ∀ i : Mode L,
      (∫ x, i.e x ∂ν) = (s.aperture a i : ℂ) * i.peak := by
  obtain ⟨k,hk⟩ := exists_fejerApprox L.H
  choose p e using fun n => s.aperture_start ha (k n)
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨ν,-,hn⟩ := isCompact_univ.ultrafilter_le_nhds (u.map p) (by simp)
  have lim : Tendsto p u (𝓝 ν) := hn
  refine ⟨ν,inferInstance,fun i => ?_⟩
  have t : Tendsto (fun n => ∫ x, i.e x ∂(p n : Measure L.G)) u
      (𝓝 (∫ x, i.e x ∂(ν : Measure L.G))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp lim
      (BoundedContinuousFunction.mkOfCompact ⟨_,i.continuous_e⟩)
  simp_rw [e] at t
  refine tendsto_nhds_unique t (Tendsto.mono_left ?_ (Ultrafilter.of_le atTop))
  simpa using ((hk.tendsto_weight i.root).ofReal.const_mul (s.aperture a i : ℂ)).mul_const
    (i.peak : ℂ)

end Corona

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
