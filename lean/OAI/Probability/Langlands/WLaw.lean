module

public import OAI.Probability.Langlands.QuantileRep
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Wasserstein space on real laws

Realized as masses paired with increasing quantiles in Lp.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OAI.Probability.Langlands

lemma measure_ext_of_quantile {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : μ.real univ = ν.real univ) (h : quantile μ =ᵐ[volume] quantile ν) : μ = ν := by
  rw [← quantile_map μ, ← quantile_map ν, hm]
  exact Measure.map_congr (ae_restrict_of_ae h)

namespace WLaw

variable {p : ℝ≥0∞}

/-- Raw mass. -/
def mass (μ : WLaw p) : ℝ := μ.toMeasure.real univ

lemma mass_nonneg (μ : WLaw p) : 0 ≤ μ.mass := measureReal_nonneg

lemma q_memLp (μ : WLaw p) : MemLp (quantile μ) p volume := (memLp_quantile _).mpr μ.memLp

/-- The quantile as a point of Lp. -/
def q (μ : WLaw p) : Lp ℝ p (volume : Measure ℝ) := μ.q_memLp.toLp _

lemma q_ae (μ : WLaw p) : μ.q =ᵐ[volume] quantile μ := μ.q_memLp.coeFn_toLp

def embed (μ : WLaw p) := (μ.mass, μ.q)

lemma embed_injective : Function.Injective (embed (p := p)) := by
  intro μ ν h
  obtain ⟨hm,hq⟩ := Prod.mk.inj h
  apply WLaw.ext
  refine measure_ext_of_quantile hm (μ.q_ae.symm.trans ?_)
  rw [hq]
  exact ν.q_ae

variable [Fact (1 ≤ p)]

instance : MetricSpace (WLaw p) := .induced embed embed_injective inferInstance

lemma isometry_embed : Isometry (embed (p := p)) := fun _ _ ↦ rfl

@[fun_prop] lemma continuous_mass : Continuous (mass (p := p)) :=
  isometry_embed.continuous.fst

@[fun_prop] lemma continuous_q : Continuous (q (p := p)) :=
  isometry_embed.continuous.snd

lemma dist_q (μ ν : WLaw p) : dist μ.q ν.q = wDist p μ ν := by
  rw [dist_eq_norm, q, q, ← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm]
  rfl

lemma dist_def (μ ν : WLaw p) : dist μ ν = max |μ.mass - ν.mass| (wDist p μ ν) := by
  rw [← isometry_embed.dist_eq, embed, embed, Prod.dist_eq, ← Real.dist_eq, ← dist_q]

lemma tendsto_iff {ι : Type*} {f : ι → WLaw p} {μ : WLaw p} {l : Filter ι} :
    Tendsto f l (𝓝 μ) ↔ Tendsto (fun i ↦ (f i).mass) l (𝓝 μ.mass) ∧
      Tendsto (fun i ↦ wDist p (f i) μ) l (𝓝 0) := by
  simp_rw [← dist_q]
  rw [← tendsto_iff_dist_tendsto_zero, isometry_embed.isEmbedding.tendsto_nhds_iff]
  exact ⟨fun h ↦ ⟨h.fst_nhds,h.snd_nhds⟩, fun h ↦ h.1.prodMk_nhds h.2⟩

omit [Fact (1 ≤ p)] in
lemma exists_of_ae_limit {m : ℝ} {u : Lp ℝ p (volume : Measure ℝ)}
    (μ : ℕ → WLaw p) (hm : Tendsto (fun n ↦ (μ n).mass) atTop (𝓝 m))
    (hu : ∀ᵐ r : ℝ, Tendsto (fun n ↦ quantile (μ n) r) atTop (𝓝 (u r))) :
    (m,u) ∈ range embed := by
  have hm0 : 0 ≤ m := ge_of_tendsto' hm (fun n ↦ (μ n).mass_nonneg)
  have iu := (Lp.memLp u).restrict (Ioo 0 m)
  let ν : WLaw p := ⟨(rankMeasure m).map u, inferInstance,
    (memLp_map_measure_iff (by fun_prop) iu.aemeasurable).mpr iu⟩
  have hmν : ν.toMeasure.real univ = m :=
    (real_map_univ iu.aemeasurable).trans (real_rankMeasure_univ hm0)
  have eq : quantile ν =ᵐ[rankMeasure m] u := by
    refine quantile_rep hm0 iu.aemeasurable ((ae_restrict_of_ae hu).and
      (ae_rankMeasure _)) ?_
    intro x hx y hy hxy
    apply le_of_tendsto_of_tendsto hx.1 hy.1
    filter_upwards [hm.eventually (eventually_gt_nhds hy.2.2)] with n hn
    exact quantile_monotoneOn _ ⟨hx.2.1,hxy.trans_lt hn⟩ ⟨hy.2.1,hn⟩ hxy
  refine ⟨ν, Prod.ext hmν (Lp.ext (ν.q_ae.trans ?_))⟩
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp eq, hu,
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := volume) m)] with r hr hur hrm
  by_cases hr' : r ∈ Ioo 0 m
  · exact hr hr'
  rw [quantile_of_notMem (by rwa [hmν])]
  symm
  refine tendsto_nhds_unique_of_eventuallyEq hur tendsto_const_nhds ?_
  rcases le_or_gt r 0 with h|h
  · exact .of_forall fun n ↦ quantile_of_notMem (fun hh ↦ h.not_gt hh.1)
  have hmr : m < r := lt_of_le_of_ne (le_of_not_gt (fun h' ↦ hr' ⟨h,h'⟩)) (Ne.symm hrm)
  filter_upwards [hm.eventually (eventually_lt_nhds hmr)] with n hn
  exact quantile_of_notMem (fun hh ↦ hn.not_gt hh.2)

lemma isClosed_range_embed : IsClosed (range (embed (p := p))) := by
  apply IsSeqClosed.isClosed
  rintro u ⟨m,v⟩ hu hl
  choose μ hμ using hu
  rw [← funext hμ] at hl
  obtain ⟨s,hs,h⟩ := (tendstoInMeasure_of_tendsto_Lp hl.snd_nhds).exists_seq_tendsto_ae
  apply exists_of_ae_limit (μ ∘ s) (hl.fst_nhds.comp hs.tendsto_atTop)
  filter_upwards [h, ae_all_iff.mpr (fun n ↦ (μ n).q_ae)] with r hr hq
  exact hr.congr (fun _ ↦ hq _)

instance : CompleteSpace (WLaw p) :=
  isometry_embed.isUniformInducing.completeSpace isClosed_range_embed.isComplete

end WLaw

section

variable {p : ℝ≥0∞} {μ ν ρ : Measure ℝ}
variable [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]

lemma wDist_triangle (hp : 1 ≤ p)
    (hμ : MemLp id p μ) (hν : MemLp id p ν) (hρ : MemLp id p ρ) :
    wDist p μ ρ ≤ wDist p μ ν + wDist p ν ρ := by
  let a : WLaw p := ⟨μ,inferInstance,hμ⟩
  let b : WLaw p := ⟨ν,inferInstance,hν⟩
  let c : WLaw p := ⟨ρ,inferInstance,hρ⟩
  have : Fact (1 ≤ p) := ⟨hp⟩
  simpa only [WLaw.dist_q] using dist_triangle a.q b.q c.q

lemma wDist_eq_zero_iff (hp : 1 ≤ p) (hμ : MemLp id p μ) (hν : MemLp id p ν)
    (hm : μ.real univ = ν.real univ) : wDist p μ ν = 0 ↔ μ = ν := by
  let a : WLaw p := ⟨μ,inferInstance,hμ⟩
  let b : WLaw p := ⟨ν,inferInstance,hν⟩
  have : Fact (1 ≤ p) := ⟨hp⟩
  change wDist p a b = 0 ↔ a.toMeasure = b.toMeasure
  rw [← WLaw.dist_q, dist_eq_zero]
  refine ⟨fun h ↦ congrArg _ (WLaw.embed_injective (a₁ := a) (a₂ := b) (Prod.ext hm h)),
    fun h ↦ congrArg WLaw.q (WLaw.ext h)⟩

end

lemma wDist_nonneg (p : ℝ≥0∞) (μ ν : Measure ℝ) : 0 ≤ wDist p μ ν := lpNorm_nonneg

@[simp] lemma wDist_self (p : ℝ≥0∞) (μ : Measure ℝ) : wDist p μ μ = 0 := by
  simp [wDist]

lemma wDist_comm (p : ℝ≥0∞) (μ ν : Measure ℝ) : wDist p μ ν = wDist p ν μ := by
  rw [wDist,wDist, ← lpNorm_neg]
  congr 1
  ext
  simp

end OAI.Probability.Langlands
