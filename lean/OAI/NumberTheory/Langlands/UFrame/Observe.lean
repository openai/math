module

public import OAI.NumberTheory.Langlands.UFrame.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Standard-parts of observables

If each sequence of points has a limiting observation, the limit observable on the
ultraproduct is measurable (for metric-space observations); for real values we get
convergence of means to Loeb integral.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.UFrame

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {I : Type*} (U : UFrame I) {X : I → Type*} {Y Z : Type*}

/-- Pointwise ultralimit of an observable. -/
def ObsLim [TopologicalSpace Y] (g : ∀ i, X i → Y) (G : U.Germ X → Y) : Prop :=
  ∀ x, Tendsto (fun i => g i (x i)) U.f (𝓝 (G (U.cls x)))

/-- Totalized pointwise ultralimit. See `obsLim_of_compact`. -/
noncomputable def obs [TopologicalSpace Y] [Nonempty Y] (g : ∀ i, X i → Y)
    (x : U.Germ X) : Y :=
  limUnder U.f (fun i => g i (x.rep i))

theorem obsLim_of_compact [TopologicalSpace Y] [T2Space Y] [Nonempty Y]
    {g : ∀ i, X i → Y} {s : Set Y} (hs : IsCompact s)
    (h : ∀ᶠ i in U.f, ∀ x, g i x ∈ s) : U.ObsLim g (U.obs g) := by
  intro x
  obtain ⟨y,_,hy⟩ := hs.ultrafilter_le_nhds' (U.ultra.map (fun i => g i ((U.cls x).rep i)))
    (h.mono fun _ hi => hi _)
  change Tendsto _ U.f (𝓝 y) at hy
  rw [obs,hy.limUnder_eq]
  apply hy.congr'
  filter_upwards [Germ.rep_cls (U := U) x] with i hi
  rw [hi]

theorem obsLim [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [Nonempty Y]
    (g : ∀ i, X i → Y) : U.ObsLim g (U.obs g) :=
  U.obsLim_of_compact isCompact_univ (Eventually.of_forall fun _ _ => mem_univ _)

namespace ObsLim

variable {U} {g : ∀ i, X i → Y} {G : U.Germ X → Y}

theorem tendsto_rep [TopologicalSpace Y] (h : U.ObsLim g G) (x : U.Germ X) :
    Tendsto (fun i => g i (x.rep i)) U.f (𝓝 (G x)) := by
  simpa using h x.rep

theorem comp [TopologicalSpace Y] [TopologicalSpace Z] (h : U.ObsLim g G)
    {p : Y → Z} (hp : Continuous p) :
    U.ObsLim (fun i x => p (g i x)) (fun x => p (G x)) :=
  fun _ => hp.continuousAt.tendsto.comp (h _)


theorem measurable [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (h : U.ObsLim g G) : Measurable G := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Y
  refine measurable_of_isOpen fun s hs => ?_
  let a (q : ℚ) (i) := {x | Metric.ball (g i x) (q : ℝ) ⊆ s}
  have eq : G ⁻¹' s = ⋃ q : ℚ, ⋃ (_ : 0 < (q : ℝ)), U.internalSet (a q) := by
    ext x; obtain ⟨x, rfl⟩ := U.cls_surjective x
    simp only [mem_preimage, mem_iUnion, cls_mem_internalSet]
    constructor
    · intro hx
      obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp hs _ hx
      obtain ⟨q,qpos,hq⟩ := exists_rat_btwn (half_pos hε)
      refine ⟨q,qpos,?_⟩
      filter_upwards [Metric.tendsto_nhds.mp (h x) (q:ℝ) qpos] with i hi
      exact (Metric.ball_subset_ball' (by linarith)).trans hs
    · rintro ⟨q,qpos,hq⟩
      obtain ⟨i,hi,hball⟩ := (hq.and (Metric.tendsto_nhds.mp (h x) q qpos)).exists
      exact hi (Metric.mem_ball'.mpr hball)
  rw [eq]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => U.measurableSet_internalSet _


variable [U.CI] {g : ∀ i, X i → ℝ} {G : U.Germ X → ℝ}

theorem bounded [∀ i, Nonempty (X i)] (h : U.ObsLim g G) :
    ∃ c : ℝ, (∀ᶠ i in U.f, ∀ x, |g i x| ≤ c) ∧ ∀ x, |G x| ≤ c := by
  let s (n : ℕ) := U.internalSet fun i => {x | |g i x| ≤ n}
  obtain ⟨d,hd⟩ := IsInternal.univ.finite_subcover (t := s)
    (fun _ => U.isInternal_internalSet _) (by
      rintro x -
      obtain ⟨x,rfl⟩ := U.cls_surjective x
      obtain ⟨n,hn⟩ := exists_nat_gt |G (U.cls x)|
      exact mem_iUnion.mpr ⟨n, (h x).abs.eventually (ge_mem_nhds hn)⟩)
  obtain ⟨m,hm⟩ := d.bddAbove
  have hu : ∀ᶠ i in U.f, ∀ x, |g i x| ≤ m := by
    refine U.eventually_forall.mpr fun x => ?_
    obtain ⟨n,hn,hx⟩ := mem_iUnion₂.mp (hd (mem_univ (U.cls x)))
    exact ((U.cls_mem_internalSet x _).mp hx).mono fun _ hi =>
      le_trans hi (Nat.cast_le.mpr (hm hn))
  exact ⟨m,hu,fun x => le_of_tendsto (h.tendsto_rep x).abs (hu.mono fun _ hi => hi _)⟩


variable (μ : ∀ i, Mean (X i))

theorem integrable (h : U.ObsLim g G) : Integrable G (U.loeb μ) := by
  have : ∀ i, Nonempty (X i) := fun i => (μ i).nonempty
  obtain ⟨c,_,hc⟩ := h.bounded
  exact Integrable.of_bound h.measurable.aestronglyMeasurable c (Eventually.of_forall hc)

omit [U.CI] in
private theorem step_ind (s : ∀ i, Set (X i)) (q : ℝ) :
    U.ObsLim (fun i => (s i).indicator (fun _ => q))
      ((U.internalSet s).indicator (fun _ => q)) := by
  intro x
  by_cases hx : U.cls x ∈ U.internalSet s
  · rw [indicator_of_mem hx]
    exact tendsto_const_nhds.congr' (((U.cls_mem_internalSet x _).mp hx).mono
      fun _ hi => (indicator_of_mem hi _).symm)
  · rw [indicator_of_notMem hx]
    rw [cls_mem_internalSet, ← Ultrafilter.eventually_not] at hx
    exact tendsto_const_nhds.congr' (hx.mono fun _ hi => (indicator_of_notMem hi _).symm)

private theorem step_integral (s : ∀ i, Set (X i)) (q : ℝ) :
    Tendsto (fun i => μ i ((s i).indicator (fun _ => q))) U.f
      (𝓝 (∫ x, (U.internalSet s).indicator (fun _ => q) x ∂U.loeb μ)) := by
  simp only [Mean.indicator_const, integral_indicator (U.measurableSet_internalSet s),
    setIntegral_const, smul_eq_mul, mul_comm _ q]
  exact (U.tendsto_loeb_real μ s).const_mul q


private theorem approx (h : U.ObsLim g G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g' G', U.ObsLim g' G' ∧
      (∀ᶠ i in U.f, ∀ x, dist (g i x) (g' i x) ≤ δ) ∧
      Tendsto (fun i => μ i (g' i)) U.f (𝓝 (∫ x, G' x ∂U.loeb μ)) := by
  classical
  have : ∀ i, Nonempty (X i) := fun i => (μ i).nonempty
  obtain ⟨c,hc,_⟩ := h.bounded
  obtain ⟨s,_,hs,hcov⟩ := (isCompact_Icc (a := -c) (b := c)).finite_cover_balls hδ
  have : ∀ y : ℝ, ∃ q : ℝ, |y| ≤ c → q ∈ s ∧ dist y q ≤ δ := by
    intro y
    by_cases hy : |y| ≤ c
    · obtain ⟨q,hq,hd⟩ := mem_iUnion₂.mp (hcov (abs_le.mp hy))
      exact ⟨q, fun _ => ⟨hq, (Metric.mem_ball.mp hd).le⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose r hr using this
  let t (q : ℝ) (i) := {x | r (g i x) = q}
  refine ⟨fun i x => ∑ q ∈ hs.toFinset, (t q i).indicator (fun _ => q) x,
    fun x => ∑ q ∈ hs.toFinset, (U.internalSet (t q)).indicator (fun _ => q) x,
    fun x => tendsto_finsetSum _ (fun q _ => step_ind (t q) q x), ?_, ?_⟩

  · filter_upwards [hc] with i hi x
    obtain ⟨hq,hd⟩ := hr _ (hi x)
    rw [Finset.sum_eq_single_of_mem _ (hs.mem_toFinset.mpr hq)]
    · rw [indicator_of_mem (show x ∈ t (r (g i x)) i from rfl)]
      exact hd
    · intro q _ hq
      exact indicator_of_notMem (show x ∉ t q i from hq.symm) _
  · simp only [Mean.sum]
    rw [integral_finsetSum _ (fun q _ => (step_ind _ q).integrable μ)]
    exact tendsto_finsetSum _ fun q _ => step_integral μ _ q


/-- Real means converge to the Loeb integral. -/
theorem integral (h : U.ObsLim g G) :
    Tendsto (fun i => μ i (g i)) U.f (𝓝 (∫ x, G x ∂U.loeb μ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨g',G',h',hg,ht⟩ := approx μ h hδ
  have ub (x) : ‖G x - G' x‖ ≤ ε/3 :=
    le_of_tendsto ((h.tendsto_rep x).sub (h'.tendsto_rep x)).norm (hg.mono fun _ hi => hi _)
  have close : dist (∫ x, G' x ∂U.loeb μ) (∫ x, G x ∂U.loeb μ) ≤ ε/3 := by
    rw [dist_comm, dist_eq_norm, ← integral_sub (h.integrable μ) (h'.integrable μ)]
    exact (norm_integral_le_of_norm_le_const (Eventually.of_forall ub)).trans (by simp)
  filter_upwards [hg, Metric.tendsto_nhds.mp ht _ hδ] with i hi hti
  exact (dist_triangle4 _ (μ i (g' i)) _ _).trans_lt
    ((add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt ((μ i).dist_le hi) hti) close).trans_eq (by ring))

end ObsLim
end OAI.NumberTheory.Langlands.UFrame
