module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.Equicontinuity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.Ultrafilters
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.BoundaryFlux

/-! # Equicontinuity and ultralimits of fillings -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

open UL

universe u v
variable {ι : Type u} {U : Ultrafilter ι} {X : ι → Type v} [∀ i, MetricSpace (X i)]
  {o : ∀ i, X i}

section
variable {K : Type*} [TopologicalSpace K] {f : ∀ i, K → X i}

theorem Quiet.exists_limC (hf : Quiet U f) (h : ∀ x, Near U (fun i => f i x) o) :
    ∃ g : K → UL U o, Continuous g ∧ LimC f g := by
  choose g hg using fun x => (h x).lim
  refine ⟨g, continuous_iff_continuousAt.mpr fun x =>
    Metric.tendsto_nhds.mpr fun ε he => ?_, ?_⟩
  · obtain ⟨s, hs, b⟩ := hf x (ε/2) (half_pos he)
    exact (eventually_mem_set.mpr hs).mono fun y hy =>
      lt_of_le_of_lt (le_of_tendsto ((hg y).dist (hg x)) (b.mono fun _ hi => (hi y hy).le))
        (half_lt_self he)
  · intro y x hy
    refine (hg x).congr_dist (Metric.tendsto_nhds.mpr fun ε he => ?_)
    obtain ⟨s, hs, b⟩ := hf x ε he
    filter_upwards [hy.eventually (eventually_mem_set.mpr hs), b] with i hi hb
    rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg, dist_comm]
    exact hb _ hi

theorem Quiet.near [PreconnectedSpace K] (hf : Quiet U f) {x : K}
    (h : Near U (fun i => f i x) o) (y : K) : Near U (fun i => f i y) o := by
  suffices hc : IsLocallyConstant (fun z => Near U (fun i => f i z) o) from
    hc.apply_eq_of_preconnectedSpace x y ▸ h
  rw [IsLocallyConstant.iff_exists_open]
  intro z
  obtain ⟨s, hs, b⟩ := hf z 1 one_pos
  obtain ⟨t, ht, ho, hz⟩ := mem_nhds_iff.mp hs
  refine ⟨t, ho, hz, fun w hw => ?_⟩
  have e : Near U (fun i => f i w) (fun i => f i z) :=
    ⟨1, b.mono fun _ hi => (hi _ (ht hw)).le⟩
  exact propext ⟨e.symm.trans, e.trans⟩

theorem quiet_of_limC [CompactSpace K] {g : K → UL U o} (hg : Continuous g)
    (h : LimC f g) : Quiet U f := by
  intro x ε he
  refine ⟨_, Metric.tendsto_nhds.mp (hg.tendsto x) (ε/2) (half_pos he), ?_⟩
  have b := h.tendstoUniformly_dist (h.point x).limC_const hg continuous_const
  filter_upwards [Metric.tendstoUniformly_iff.mp b _ (half_pos he)] with i hi
  intro y (hy : dist (g y) (g x) < ε/2)
  linarith [abs_lt.mp (show |dist (g y) (g x) - dist (f i y) (f i x)| < ε/2 from hi y)]

end

theorem EquicontinuousFillings.of_prerequisites : EquicontinuousFillings.{u,v} where
  quiet {ι} U {X} _ _ _ _ _ {f} hf := by
    have e (o : ∀ i, X i) (ho : Near U (fun i => f i 1) o) :
        ∃ b : C(Circle, UL U o), LimC (fun i => f i) b := by
      obtain ⟨g, hc, hg⟩ := hf.exists_limC (hf.near ho)
      exact ⟨⟨g, hc⟩, hg⟩
    obtain ⟨b, hb⟩ := e _ (.refl _)
    obtain ⟨_, hw⟩ := Ultrafilters.agree (U := U) (o := fun i => f i 1)
    exact ⟨quiet_of_limC (continuousOn_iff_continuous_domRestrict.mp (continuousOn_fill b))
      (Ultrafilters.fill_lim hw hb), e⟩

namespace SweepEstimates

variable [∀ i, WSpace (X i)] [∀ i, DiskSpace (X i)] [MeromorphicJets.ImmersionExistence]
  [IsSurface S] [CompactSpace S] {J : Type} [Finite J] {P : J → Port S}
  {a : ∀ i, J → X i} {b : J → UL U o} {f : ∀ i, S → X i}

theorem quiet_filled (hp : Legal P) (ha : ∀ j, Lim (fun i => a i j) (b j))
    (hf : ∀ i, Filled P (a i) (f i)) : Quiet U f := by
  obtain ⟨D, hD, d⟩ := diameter_bound b
  have da : ∀ᶠ i in (U : Filter ι), ∀ j k, dist (a i j) (a i k) ≤ D+1 := by
    rw [eventually_all]
    exact fun j => eventually_all.mpr fun k =>
      (((ha j).dist (ha k)).eventually_lt_const ((d j k).trans_lt (lt_add_one _))).mono
        fun _ h => h.le
  intro x ε he
  obtain ⟨t, hz, rfl⟩ := Tile.exists_center x
  obtain ⟨C, hC, k, hk, c⟩ := hp.equi.{v} t hz
  have hn : ∀ᶠ z : ℂ in 𝓝 0, C*(D+1)*dist z 0 < ε :=
    (tendsto_const_nhds.mul (tendsto_id.dist tendsto_const_nhds)).eventually_lt_const
      (by simpa)
  refine ⟨_, t.image_mem_nhds hz (inter_mem hk hn), da.mono fun i hi => ?_⟩
  rintro _ ⟨z, ⟨hz, hl⟩, rfl⟩
  exact lt_of_le_of_lt (sub_nonpos.mp (c Tester.distance (hf i) _ (by positivity)
    (fun j k => sub_nonpos.mpr (hi j k)) _ hz _ (mem_of_mem_nhds hk))) hl

omit [∀ i, WSpace (X i)] [∀ i, DiskSpace (X i)] [MeromorphicJets.ImmersionExistence] in
theorem data_norm {J : Type*} [Finite J]
    {a : ∀ i, J → X i} {b : J → UL U o} (ha : ∀ j, Lim (fun i => a i j) (b j)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in (U : Filter ι), ∀ j, dist (a i j) (o i) ≤ M := by
  obtain ⟨M, hM⟩ := (finite_range fun j => dist (b j) (base U o)).bddAbove
  exact ⟨max (M+1) 0, le_max_right .., eventually_all.mpr fun j =>
    (((ha j).dist lim_base).eventually_lt_const
      ((hM (mem_range_self j)).trans_lt (lt_add_one _))).mono fun _ h => le_max_of_le_left h.le⟩

variable [∀ i, Space (X i)] [∀ i, CompleteSpace (X i)] [WSpace (UL U o)]

theorem filled_lim (hw : Agrees U o) (hp : Legal P)
    (ha : ∀ j, Lim (fun i => a i j) (b j))
    (hf : ∀ i, Filled P (a i) (f i)) {g : S → UL U o} (hg : Filled P b g) :
    LimC (fun i => (bay P).domRestrict (f i)) ((bay P).domRestrict g) := by
  choose h hh ho using fun i => hp.filled_off (a i) (o i)
  obtain ⟨M,hM,d⟩ := data_norm ha
  have dn (x) : Near U (fun i => h i x) o := by
    refine ⟨M, d.mono fun i hi => ?_⟩
    by_cases hx : x ∈ bay P
    · exact (hh i).max hp hi x hx
    simpa [ho i x hx]
  obtain ⟨k, hc, hl⟩ := (quiet_filled hp ha hh).exists_limC dn
  have hk : Filled P b k := by
    refine ⟨hc, fun j x hx => ((hl.point x).congr (.of_forall fun i => (hh i).eq j hx)).unique
      (ha j), fun t => Ultrafilters.wHolo hw ?_ ?_ fun i => (hh i).weakHarmonic t⟩
    · exact hl.comp (continuousOn_iff_continuous_domRestrict.mp (t.continuousOn.mono inter_subset_left))
    · exact (hc.comp_continuousOn t.continuousOn).mono inter_subset_left
  intro x y hy
  rw [domRestrict_apply, hg.unique hp hk y.prop]
  exact (hl (tendsto_subtype_rng.mp hy)).congr (.of_forall fun i =>
    (hh i).unique hp (hf i) (x i).prop)

end SweepEstimates
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
