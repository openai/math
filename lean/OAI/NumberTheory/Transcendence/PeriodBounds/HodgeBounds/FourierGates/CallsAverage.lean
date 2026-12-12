module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.SumTransfer
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Distance of arrays with compact alphabets

Finite-width approximations/chopping not needed for compact continuous
entries: the row distribution has a weak ultralimit and we may
integrate strike after this limit.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation Batch ShiftedLattice MeasureTheory Filter Topology

variable {ι : Type} {K : Type*} [MetricSpace K] [CompactSpace K]

private lemma law [MeasurableSpace K] [BorelSpace K]
    (U : Ultrafilter ι) (J : Reg ι) (x : ∀ i, J i → K) :
    ∃ μ : ProbabilityMeasure K, ∀ f : K → ℝ, Continuous f →
      Tendsto (fun i => (∑ j, f (x i j)) / J.dim i) U (𝓝 (∫ a, f a ∂μ)) := by
  let p : ι → ProbabilityMeasure K := fun i =>
    ⟨Measure.sum (fun j => ENNReal.ofReal (J.dim i)⁻¹ • Measure.dirac (x i j)),
     HasSum.isProbabilityMeasure_sum_dirac
       (fun _ => inv_nonneg_of_nonneg (J.dim_pos _).le) (by
         convert hasSum_fintype (fun _ : J i => (J.dim i)⁻¹) using 1
         simp [Frame.dim, Fintype.card_ne_zero])⟩
  refine ⟨(U.map p).lim, fun f hf => ?_⟩
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (show Tendsto p U _ from (U.map p).le_nhds_lim) (.mkOfCompact ⟨f,hf⟩)).congr
  intro i
  have h : Integrable f (p i) := hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_sum_measure h).trans ?_
  rw [tsum_fintype]
  simp only [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (inv_nonneg_of_nonneg (J.dim_pos i).le),
    smul_eq_mul, ← Finset.sum_div, ← div_eq_inv_mul]

variable {X Y : Type*} [Lattice X] [Book X] [MetricSpace X] [Priced X]
  [Lattice Y] [Book Y] [MetricSpace Y] [Priced Y]

lemma dist_average (U : Ultrafilter ι) (J : Reg ι) (x : ∀ i, J i → K)
    {f g : K → X} (hf : Continuous f) (hg : Continuous g) {A B : Y}
    (h : ∀ t : ℝ, Tendsto (fun i =>
        (∑ j, (call (f (x i j)) (g (x i j)) t + call (g (x i j)) (f (x i j)) t)) / J.dim i)
      U (𝓝 (call A B t + call B A t))) :
    Tendsto (fun i => (∑ j, dist (f (x i j)) (g (x i j)) ^ 2) / J.dim i)
      U (𝓝 (dist A B ^ 2)) := by
  borelize K
  obtain ⟨μ, law⟩ := law U J x
  let c a t := call (f a) (g a) t + call (g a) (f a) t
  have hc : Continuous (Function.uncurry c) := by unfold Function.uncurry c; fun_prop
  have h1 (t) : ∫ a, c a t ∂μ = call A B t + call B A t :=
    tendsto_nhds_unique (law _ (hc.comp (continuous_id.prodMk continuous_const))) (h t)
  have h2 (a) : dist (f a) (g a) ^ 2 = 2 * ∫ t in Set.Ioi 0, c a t := Priced.dist_sq ..
  have hi : Integrable (Function.uncurry c) ((μ : Measure K).prod (volume.restrict (Set.Ioi 0))) := by
    refine (integrable_prod_iff hc.aestronglyMeasurable).mpr
      ⟨.of_forall (fun a => (integrable_call (f a) (g a)).add (integrable_call (g a) (f a))), ?_⟩
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    have nn a t : 0 ≤ c a t := add_nonneg (call_nonneg ..) (call_nonneg ..)
    simp_rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (nn _ _)]
    have e a : ∫ t in Set.Ioi 0, c a t = dist (f a) (g a) ^ 2 / 2 := by rw [h2]; ring
    simp_rw [e]
    fun_prop
  have e : ∫ a, dist (f a) (g a) ^ 2 ∂μ = dist A B ^ 2 := by
    simp_rw [h2]
    rw [integral_const_mul, integral_integral_swap hi]
    simp_rw [h1]
    exact (Priced.dist_sq ..).symm
  rw [← e]
  exact law (fun a => dist (f a) (g a) ^ 2) (by fun_prop)

/-- Entrywise relative version: pointwise ultralimits compatible
with every `Batch.Mean` determine the empirical limit for a continuous
family. -/
lemma realize_mean {U : Ultrafilter ι} {J : Reg ι} (x : ∀ i, J i → K)
    {f : K → ℝ} (hf : Continuous f) {a : ℝ}
    (h : ∀ b,
      Mean U J (fun j => f ((U.map fun i => x i (j i)).lim)) b →
      b = a) :
    Tendsto (fun i => (∑ j, f (x i j)) / J.dim i) U (𝓝 a) := by
  borelize K
  obtain ⟨μ, law⟩ := law U J x
  have mh := law _ hf
  rw [← h _ ⟨fun i j => f (x i j), ?_, mh⟩]
  · exact mh
  · intro j
    exact (hf.tendsto _).comp (U.map _).le_nhds_lim

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
