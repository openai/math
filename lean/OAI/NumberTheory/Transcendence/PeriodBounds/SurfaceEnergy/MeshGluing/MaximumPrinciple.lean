module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Reciprocity
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.DiskGeometry

/-!
# Maximum principle for comparing fillings away from seams
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

universe u

theorem passage_bound
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    {ι : Type} [Finite ι] {P : ι → Port S} {Q : ι → Port T}
    (hp : Legal P) (loaded : Loaded P)
    {U : Set S} {e : S → T} (pass : Passage U e P Q)
    {X : Type u} [MetricSpace X] [WSpace X] [Space X] [DiskSpace X]
    {a : ι → X} {f : S → X} {g : T → X}
    (hf : Filled P a f) (hg : Filled Q a g)
    {r : S → ℝ} (hr : Continuous r)
    (harm : WeakHarmonic r (ocean P ∩ {x | r x < 1/2}))
    (low : ∀ i, ∀ x ∈ (P i).disk, 0 ≤ r x)
    (high : ∀ x, x ∉ U → 1/2 < r x)
    {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ x ∈ U, dist (f x) (g (e x)) ≤ E) :
    ∀ x ∈ U, dist (f x) (g (e x)) ≤ 2 * E * r x := by
  let K := {x | r x ≤ 1/2}
  let V := {x | r x < 1/2}
  have Vk : V ⊆ K := fun x h => (show r x < _ from h).le
  have Vo : IsOpen V := isOpen_lt hr continuous_const
  have Kc : IsCompact K := (isClosed_le hr continuous_const).isCompact
  have Ku : K ⊆ U := fun x hx => by
    by_contra hh
    exact (high x hh).not_ge hx
  let d x := dist (f x) (g (e x)) - 2 * E * r x
  have cont : ContinuousOn d K := fun x hx => ContinuousAt.continuousWithinAt
    ((hf.continuous.continuousAt.dist
      (hg.continuous.continuousAt.comp (pass.hol x (Ku hx)).continuousAt)).sub
      (continuousAt_const.mul hr.continuousAt))
  have sh : SH d (ocean P ∩ V) := by
    have sub : ocean P ∩ V ⊆ U := inter_subset_right.trans (Vk.trans Ku)
    have gg : WeakHarmonic (g ∘ e) (ocean P ∩ V) :=
      hg.weakHarmonic.comp_hol (fun x hx => pass.hol x (sub hx))
        (fun _ hx => pass.ocean ⟨sub hx,hx.1⟩)
    exact ((hf.weakHarmonic.mono inter_subset_left).sh_dist gg).sub (harm.mul _)
  have edge x (hu : x ∈ U) (hx : x ∉ V) : d x ≤ 0 := by
    have hr : 1/2 ≤ r x := not_lt.mp hx
    refine sub_nonpos.mpr ((h x hu).trans ?_)
    linarith [mul_le_mul_of_nonneg_left hr hE]
  have dry i x (hk : x ∈ K) (hx : x ∈ (P i).disk) : d x ≤ 0 := by
    unfold d
    rw [hf.eq i hx, hg.eq i (pass.disk i ⟨Ku hk, hx⟩), dist_self]
    exact sub_nonpos.mpr (mul_nonneg (by positivity) (low i x hx))
  intro x hx
  apply sub_nonpos.mp
  by_cases hc : x ∈ K
  · refine le_of_plateau Kc cont hc (fun y _ hk ha => ?_) ?_
    · have hv : y ∈ V := by
        by_contra hnv
        exact ha.not_ge (edge y (Ku hk) hnv)
      have ho : y ∈ ocean P := mem_ocean.mpr fun i hi => ha.not_ge (dry i y hk hi)
      refine ⟨interior_maximal Vk Vo hv, sh.of_localMax ?_⟩
      rw [(hp.isOpen_ocean.inter Vo).interior_eq]
      exact ⟨ho,hv⟩
    · obtain ⟨i,hi⟩ := loaded x
      exact ⟨_,hi,fun hk => dry i _ hk (P i).center_mem_disk⟩
  · exact edge x hx (fun hv => hc (Vk hv))

theorem Barrier.of_prerequisites : Barrier.{u} where
  bound := by
    intro S _ _ _ _ T _ _ _ _ ι _ P Q hp _ loaded U e pass X _ _ _ _ _ _ _ a f g hf hg
        b r hr hb high E hE h
    exact passage_bound hp loaded pass hf hg hr.continuous (hr.weakHarmonic.mono inter_subset_left)
      (fun i x hx => (hr.eq i hx).symm ▸ hb i) high hE h

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
