module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.Flow
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.EnergyVariation

/-!
# Flow packet

Convenience geometry overlaps with JetCost.Mirror on interior;
indeed LaceProof (inline in Mirror's proof) had that 2-line
rewrite on the nose; repeated here to keep dependencies lean.
Corollaries from existing API.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

variable {ι : Type} [Finite ι] {P : ι → Port S}
section
variable [T2Space S]

lemma Legal.rim_mem_sea (hp : Legal P) (i : ι) (z : Circle) :
    (P i).read 0 z ∈ sea P := by
  obtain ⟨_,hh,h⟩ := hp.buffer
  exact (h.width hh i).read_sea hp (left_mem_Icc.mpr hh.le) z

lemma Legal.interior_sea (hp : Legal P) : interior (sea P) = ocean P := by
  rw [sea,interior_compl,closure_iUnion_of_finite]
  simp_rw [fun i => (hp.sound i).closure_core]
  rfl

lemma Legal.shore.{u} (hp : Legal P) : GeometricPeriods.{u} P where
  frontier i := (hp.sound i).frontier_disk
  laws := by
    refine ⟨hp.isOpen_ocean,hp.interior_sea, Set.Subset.antisymm ?_
      (union_subset ocean_subset_sea (iUnion_subset fun i =>
        range_subset_iff.mpr (hp.rim_mem_sea i)))⟩
    intro x hx
    by_cases h : x ∈ ocean P
    · exact Or.inl h
    rw [mem_ocean] at h
    push Not at h
    obtain ⟨i,h⟩ := h
    exact Or.inr (mem_iUnion.mpr ⟨i, by rw [← (hp.sound i).rim]; exact ⟨h,mem_sea.mp hx i⟩⟩)
  solution a f := by
    refine ⟨?_, fun ⟨hc,h,b⟩ => hp.fill_sea hc h b⟩
    rintro ⟨g,hg,e⟩
    exact ⟨hg.continuous.continuousOn.congr e.symm, hg.weakHarmonic.congr (e.symm.mono ocean_subset_sea),
      fun i z => (e.symm (hp.rim_mem_sea i z)).trans (hg.eq i ((P i).read_zero_mem z))⟩
  collar hh h i := ⟨h.width hh i, fun _ hs z =>
    ⟨(h.width hh i).read_ocean hs z,(h.width hh i).read_bay hs.2.le z⟩⟩

end

universe u

lemma Legal.estuary [IsSurface S] [CompactSpace S] [Motion.{u}]
    (hp : Legal P)
    (X : Type u) [MetricSpace X] [Space X] [WSpace X] [CompleteSpace X]
    [DiskSpace X] [PureSpace X] [Nonempty X] :
    IntegratedVariation P X where
  radius_convex := by
    -- As for Legal.levels
    obtain ⟨d,hd,h⟩ := hp.buffer
    refine ⟨Iic (fun _ => d), ?_, fun _ hr => h.puff_widen hr, (h.rates X).box_wide⟩
    exact eventually_all.mpr fun i => ((continuous_apply i).tendsto 0).eventually (ge_mem_nhds hd)
  integrated := by
    intro l r le a ha f hf
    obtain ⟨hac,hd⟩ := (Motion.boundaryVariationBounds hp X).balance.value le a ha
    have e : boundaryVariation P a f =ᵐ[volume.restrict (uIoc l r)] deriv (fee P ∘ a) := by
      rw [uIoc_of_le le]
      refine ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self ?_
      filter_upwards [hd,ae_restrict_mem measurableSet_Icc] with t ht h
      exact (ht _ (hf _ h)).deriv.symm
    rw [intervalIntegral.integral_congr_ae_restrict e, hac.integral_deriv_eq_sub]
    exact ⟨intervalIntegrable_iff.mpr
      ((intervalIntegrable_iff.mp hac.intervalIntegrable_deriv).congr e.symm), rfl⟩

theorem FlowClaim.of_prerequisites [Water.{u}] [Charge.{u}] [Motion.{u}] [Whirl.{u}] :
    FlowClaim.{u} where
  shore := Legal.shore
  legal hh hp := hp.puff_base hh
  water := inferInstance
  charge := inferInstance
  variation := inferInstance
  continuity := inferInstance
  estuary := Legal.estuary

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
