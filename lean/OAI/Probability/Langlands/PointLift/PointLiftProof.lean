module

public import OAI.Probability.Langlands.PointLift
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Process.PartitionFiltration

/-!
# Construction of pointwise liftings

Take any ultrafilter containing the density-one sets from an increasing
sequence of finite partitions. Density via upward martingale convergence.

-/



noncomputable section

namespace OAI.Probability.Langlands

namespace PointLift

open Filter MeasureTheory MeasurableSpace Topology Set ProbabilityTheory

private theorem countable_sets {α : Type*} (s : Set (Set α)) [Finite s] :
    Countable {t : Set α // MeasurableSet[generateFrom s] t} := by
  classical
  let f (x : α) : s → Bool := fun t => decide (x ∈ t.val)
  have h : generateFrom s ≤ MeasurableSpace.comap f ⊤ := by
    refine generateFrom_le fun t ht => ?_
    exact ⟨{z | z ⟨t,ht⟩}, trivial, by ext; simp [f]⟩
  have sub : {t : Set α | MeasurableSet[generateFrom s] t} ⊆
      range (fun U => f ⁻¹' U) := by
    intro t ht
    obtain ⟨U,_,he⟩ := h t ht
    exact ⟨U,he⟩
  exact ((countable_range _).mono sub).to_subtype

variable {α : Type*} [MeasurableSpace α] [CountablyGenerated α]
variable (μ : Measure α) [IsFiniteMeasure μ]

private def Good (x : α) :=
  ∀ n : ℕ, ∀ s, MeasurableSet[countableFiltration α n] s → s ∈ ae μ → x ∈ s

omit [IsFiniteMeasure μ] in
private theorem good : ∀ᵐ x ∂μ, Good μ x := by
  refine ae_all_iff.mpr fun n => ?_
  have : Countable {s // MeasurableSet[countableFiltration α n] s} :=
    countable_sets (countablePartition α n)
  have h : ∀ᵐ x ∂μ, ∀ s : {s // MeasurableSet[countableFiltration α n] s},
      s.val ∈ ae μ → x ∈ s.val :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun e => e
  exact h.mono fun _ hx _ hs => hx ⟨_,hs⟩

private def Large (x : α) (s : Set α) :=
  ∃ f : α → ℝ, Integrable f μ ∧ (∀ᵐ y ∂μ, 0 ≤ f y ∧ (y ∉ s → 1 ≤ f y)) ∧
    Tendsto (fun n => μ[f | countableFiltration α n] x) atTop (𝓝 0)

private theorem large_ae (x : α) {s} (hs : s ∈ ae μ) : Large μ x s := by
  refine ⟨fun _ => 0, integrable_const _, ?_, ?_⟩
  · exact (show ∀ᵐ y ∂μ, y ∈ s from hs).mono fun _ h => ⟨le_rfl,fun k => (k h).elim⟩
  · simp_rw [condExp_const ((countableFiltration α).le _)]
    exact tendsto_const_nhds

private def densityFilter {x} (hx : Good μ x) : Filter α where
  sets := {s | Large μ x s}
  univ_sets := large_ae μ x univ_mem
  sets_of_superset := by
    rintro s t ⟨f,i,h,e⟩ st
    exact ⟨f,i,h.mono (fun _ p => ⟨p.1, fun k => p.2 (mt (@st _) k)⟩),e⟩
  inter_sets := by
    rintro s t ⟨f,i,h,e⟩ ⟨g,j,k,d⟩
    refine ⟨f+g,i.add j,?_,?_⟩
    · filter_upwards [h,k] with y h1 h2
      refine ⟨add_nonneg h1.1 h2.1,fun l => ?_⟩
      by_cases p : y ∈ s
      · exact (h2.2 (fun q => l ⟨p,q⟩)).trans (le_add_of_nonneg_left h1.1)
      · exact (h1.2 p).trans (le_add_of_nonneg_right h2.1)
    · rw [← add_zero (0 : ℝ)]
      refine (e.add d).congr (fun n => ?_)
      symm
      refine hx n {y | μ[f+g | countableFiltration α n] y =
        μ[f | countableFiltration α n] y + μ[g | countableFiltration α n] y}
        (measurableSet_eq_fun stronglyMeasurable_condExp.measurable
          (stronglyMeasurable_condExp.measurable.add stronglyMeasurable_condExp.measurable))
        (condExp_add i j _)

private theorem density_neBot {x} (hx : Good μ x) : (densityFilter μ hx).NeBot := by
  refine ⟨fun e => ?_⟩
  obtain ⟨f,i,h,d⟩ := show ∅ ∈ densityFilter μ hx from e.symm ▸ mem_bot
  have low : (fun _ => (1 : ℝ)) ≤ᵐ[μ] f := h.mono fun _ p => p.2 id
  apply not_le_of_gt (show (0:ℝ)<1 from zero_lt_one)
  refine ge_of_tendsto' d fun n => ?_
  have k := condExp_mono (m := countableFiltration α n) (integrable_const _) i low
  rw [condExp_const ((countableFiltration α).le n)] at k
  exact hx n {y | 1 ≤ μ[f | countableFiltration α n] y}
    (measurableSet_le measurable_const stronglyMeasurable_condExp.measurable) k

private theorem large {s : Set α} (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, x ∈ s → Large μ x s := by
  let f := sᶜ.indicator (fun _ => (1 : ℝ))
  have i : Integrable f μ := (integrable_const _).indicator hs.compl
  have m : StronglyMeasurable[⨆ n, countableFiltration α n] f := by
    rw [iSup_countableFiltration]
    exact (measurable_const.indicator hs.compl).stronglyMeasurable
  filter_upwards [i.tendsto_ae_condExp m] with x d hx
  refine ⟨f,i,Eventually.of_forall fun y => ?_,?_⟩
  · by_cases h : y ∈ s <;> simp [f,h]
  · rwa [← (show f x = 0 by simp [f,hx])]

private theorem finite_case [NeZero μ] : Nonempty (PointLift μ) := by
  have aux (x) : ∃ u : Ultrafilter α, ↑u ≤ ae μ ∧
      (Good μ x → ∀ s, Large μ x s → s ∈ u) := by
    by_cases h : Good μ x
    · have := density_neBot μ h
      obtain ⟨u,hu⟩ := Filter.exists_ultrafilter_le (densityFilter μ h)
      exact ⟨u,fun _ hs => hu (large_ae μ x hs),fun _ _ hs => hu hs⟩
    · obtain ⟨u,hu⟩ := Filter.exists_ultrafilter_le (ae μ)
      exact ⟨u,hu,fun k => (h k).elim⟩
  choose u ua ul using aux
  refine ⟨u,ua,?_⟩
  intro s hs
  filter_upwards [good μ, large μ hs, large μ hs.compl] with x hx h k
  refine ⟨fun h' => by_contra fun e => ?_,fun h' => ul x hx s (h h')⟩
  exact (Ultrafilter.compl_mem_iff_notMem.mp (ul x hx _ (k e))) h'

public theorem api : API where
  nonempty μ _ _ := by
    obtain ⟨L⟩ := finite_case μ.toFinite
    refine ⟨L.atPoint,fun x => ?_,?_⟩
    · simpa using L.le_ae x
    · intro s hs
      simpa using L.respects hs

end PointLift

end OAI.Probability.Langlands
