module

public import OAI.NumberTheory.Langlands.RectangularProfile
public import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.StepOn.Approx

/-!
# Step profile approximation
-/

@[expose] public noncomputable section

open Filter Set Function Multiplicative MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.Profile

open Analysis.Langlands

open TimeGroup

private lemma stepMeas {f : ℝ → ℝ} (hf : Langlands.Step f) : Measurable f := by
  obtain ⟨s, hs, h⟩ := hf
  have := hs.fintype
  let π (x : ℝ) (i : s) : ℕ := if x ≤ i then 0 else 1
  have hπ : Measurable π :=
    Measurable.of_eval fun _ =>
      measurable_const.ite measurableSet_Iic measurable_const
  have hF : FactorsThrough f π := fun {x y} e =>
    h (mem_univ _) (mem_univ _) fun i hi => by
      have he := congrFun e ⟨i, hi⟩
      simp only [π] at he
      split_ifs at he <;> grind
  rw [← hF.extend_comp (fun _ => 0)]
  exact (measurable_of_countable _).comp hπ

variable {G : Type*} [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G]

lemma le_slab {a b c : ℝ} {f : Profile G}
    (hb : ∀ z, f z ≤ c) (hs : ∀ z, f z ≠ 0 → z.1.toAdd ∈ Ioc a b) :
    f ≤ slab a b c := by
  intro z
  by_cases h : f z = 0
  · simpa only [h] using (slab a b c).nonneg_apply z
  rw [bar_mem _ _ (mem_rect.mpr ⟨hs z h, mem_univ _⟩)]
  exact le_max_of_le_left (hb z)

lemma slab_le {a b c : ℝ} (hc : 0 ≤ c) (z : TimeGroup G) : slab a b c z ≤ c := by
  classical
  rw [slab, coe_bar, indicator_apply, max_eq_left hc]
  split <;> simp [hc]

lemma in_slab {a b c : ℝ} {f : Profile G} (h : f ≤ slab a b c) (z)
    (hz : f z ≠ 0) : z.1.toAdd ∈ Ioc a b := by
  by_contra hx
  have := h z
  rw [bar_notMem _ _ (show z ∉ rect a b univ from fun hm => hx hm.1)] at this
  exact hz (le_antisymm this (f.nonneg_apply _))

lemma exists_slab (f : Profile G) :
    ∃ a b c : ℝ, a < b ∧ 0 < c ∧ f ≤ slab a b c := by
  obtain ⟨C, hC⟩ := (f.hasCompactSupport.exists_bound_of_continuousOn <|
    show ContinuousOn (fun z => z.1.toAdd) _ from continuous_fst.continuousOn)
  obtain ⟨M, hM⟩ := f.bdd
  refine ⟨-(|C| + 1), |C| + 1, |M| + 1, by linarith [abs_nonneg C], by positivity, ?_⟩
  apply le_slab (fun z => ?_) (fun z hz => ?_)
  · have := hM z
    rw [norm_apply] at this
    linarith [le_abs_self M]
  · have h := hC z (subset_closure hz)
    have hz' : |z.1.toAdd| < |C| + 1 := lt_of_le_of_lt h (by linarith [le_abs_self C])
    exact Ioo_subset_Ioc_self (abs_lt.mp hz')

variable [BorelSpace G] [Finite G] [DiscreteTopology G]

lemma exists_step_of_le_slab {u : TimeGroup G → ℝ} (hu : 0 ≤ u)
    {a b c : ℝ} (hb : u ≤ (slab a b c).toFun)
    (hs : Langlands.Step (fun x g => u (ofAdd x, g))) :
    ∃ f : Profile G, f.toFun = u ∧ f.Step ∧ f ≤ slab a b c := by
  have hi : IsSignal u := by
    constructor
    · apply measurable_from_prod_countable_left
      exact fun g => stepMeas (hs.map (· g))
    · refine HasCompactSupport.of_support_subset_isCompact
        (slab (G := G) a b c).hasCompactSupport ?_
      intro z hz
      exact subset_closure ((lt_of_lt_of_le (lt_of_le_of_ne' (hu z) hz) (hb z)).ne')
    · obtain ⟨C, hC⟩ := (slab (G := G) a b c).bdd
      refine ⟨C, fun z => ?_⟩
      rw [Real.norm_of_nonneg (hu z)]
      exact (hb z).trans (by simpa only [norm_apply] using hC z)
  exact ⟨⟨u, hi, hu⟩, rfl, hs, hb⟩

lemma sample {f : Profile G} {a b c : ℝ} (hf : f ≤ slab a b c)
    {σ : ℝ → ℝ} (ht : StepOn σ (Ioc a b))
    (hm : ∀ x, σ x ∈ Ioc a b ↔ x ∈ Ioc a b) :
    ∃ g : Profile G, g.toFun = (fun z => f (ofAdd (σ z.1.toAdd), z.2)) ∧
      g.Step ∧ g ≤ slab a b c := by
  have hzero (x) (hx : x ∉ Ioc a b) (g) : f (ofAdd (σ x), g) = 0 :=

    by_contra fun h => hx ((hm _).mp (in_slab hf _ h))
  refine exists_step_of_le_slab (fun _ => f.nonneg_apply _) ?_ ?_
  · rintro ⟨x, g⟩
    by_cases hx : x.toAdd ∈ Ioc a b
    · have h := hf (ofAdd (σ x.toAdd), g)
      rwa [slab, bar_mem _ _ (show (ofAdd (σ x.toAdd), g) ∈ rect a b univ from ⟨(hm _).mpr hx, trivial⟩), ←
        bar_mem .univ _ (show (x, g) ∈ rect a b univ from ⟨hx, trivial⟩)] at h
    · simpa only [hzero _ hx] using (slab a b c).nonneg_apply (x, g)
  · refine StepOn.split (Step.mem_Ioc a b) ?_ ?_
    · rw [univ_inter]
      exact ht.map (fun x g => f (ofAdd x, g))
    · exact StepOn.constant fun x hx y hy => funext fun g => by
        exact (hzero x hx.2 g).trans (hzero y hy.2 g).symm


variable [Group G] [IsTopologicalGroup G]

lemma exists_step_approx {f : Profile G} {a b c : ℝ} (hf : f ≤ slab a b c) :
    ∃ g : ℕ → Profile G, (∀ n, (g n).Step) ∧ (∀ n, g n ≤ slab a b c) ∧
      Tendsto g atTop (𝓝 f) := by
  classical
  have hm : Measurable fun (x : ℝ) g => f (ofAdd x, g) :=
    Measurable.of_eval fun _ =>
      f.measurable.comp (preserving_ofAdd.measurable.prodMk measurable_const)
  have := Fintype.ofFinite G
  obtain ⟨σ₀, ht, hs, h⟩ := StepOn.sample_ae (a := a) (b := b)
    (StepOn.const ()) (.of_forall (mem_univ (α := ℝ))) hm
  let σ (n) x := if x ∈ Ioc a b then σ₀ n x else x
  have st n : StepOn (σ n) (Ioc a b) :=
    (ht n).congr fun _ hx => (ite_eq_left hx).symm
  have sm n x : σ n x ∈ Ioc a b ↔ x ∈ Ioc a b := by
    by_cases hx : x ∈ Ioc a b
    · simp only [σ, hx, ↓reduceIte, (hs n x hx).1.1]
    · simp only [σ, ite_eq_right hx]
  choose g hg hs' hle using fun n => sample hf (st n) (sm n)
  refine ⟨g, hs', hle, tendsto_of_dominated _ ?_ (.of_forall hle)⟩
  have hp : MeasurePreserving (fun z => z.1.toAdd) (kappa G) volume :=
    preserving_toAdd.comp measurePreserving_fst

  filter_upwards [hp.quasiMeasurePreserving.tendsto_ae.eventually
    ((ae_restrict_iff' measurableSet_Ioc).mp h)] with z hz
  simp_rw [hg]
  by_cases hx : z.1.toAdd ∈ Ioc a b
  · simp only [σ, ite_eq_left hx]
    exact tendsto_pi_nhds.mp (hz hx) z.2
  · simp only [σ, ite_eq_right hx]
    exact tendsto_const_nhds

theorem dense_step : Dense {f : Profile G | f.Step} := by
  intro f
  obtain ⟨a, b, c, -, -, hf⟩ := f.exists_slab
  obtain ⟨g, hs, -, ht⟩ := exists_step_approx hf
  exact mem_closure_of_tendsto ht (.of_forall hs)

end OAI.NumberTheory.Langlands.Profile
