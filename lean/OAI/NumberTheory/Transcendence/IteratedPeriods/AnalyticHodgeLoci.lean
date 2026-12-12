module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeLocusCharts
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AnalyticHodgeFlags
public import OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeLoci

/-!
# Hodge loci of covered period families

The local Hodge equations on the charts propagate across an entire connected
base. The generic Mumford–Tate group occurs away from proper Hodge loci.
-/

public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open OAI.Analysis OAI.Analysis.Nash Groups Filter Set Topology

variable {n : Type} [DecidableEq n] [Fintype n]
variable {T : Type} [TopologicalSpace T] {τ : T → HodgeAction n}

namespace JointPeriodData

namespace HasAnalyticHodgeLoci

variable {L : JointPeriodData n}

lemma exists_coordinateSection (h : HasAnalyticHodgeLoci L) (t : L.T) : ∃ q, LocalCoordinateSection L.coordinates t q := by
  obtain ⟨q, a, -⟩ := h.local_comparison_family t
  exact ⟨q, a⟩

lemma dense_isGeneric (h : HasAnalyticHodgeLoci L) : Dense {t | L.IsGeneric t} :=
  LocalCoordinateSection.dense_eventual_polynomial_vanishing ℚ h.exists_coordinateSection h.continuous

lemma vectorChevalley_withTateAction_at [Chevalley] (h : HasAnalyticHodgeLoci L) (t : L.T) :
    RSys.VectorChevalley (mumfordTateGroupOfAction (withTateAction (L.action t))) := by
  obtain ⟨q, a, X, -, st, e⟩ := h.local_comparison_family t
  have := vectorChevalley_withTateAction st.mixed.self_of_nhds
  rwa [e, a.base] at this

lemma mem_interior_of_mem_closure_interior (h : HasAnalyticHodgeLoci L) {s : Set T} {f : L.T → T}
    (hf : IsLocalHomeomorph f) (ha : L.IsLocallyAnalytic (f ⁻¹' s))
    (t : L.T) (ht : f t ∈ closure (interior s)) :
    f t ∈ interior s := by
  obtain ⟨q, a⟩ := h.exists_coordinateSection t
  obtain ⟨k, g, ag, e⟩ := ha t
  have ag' : AnalyticAt ℂ (g ∘ (L.coordinates ∘ q)) (L.coordinates t) :=
    AnalyticAt.comp (by simpa [a.base] using ag) a.an
  refine mem_interior_of_local_analytic_equation (f ∘ q) ?_ ?_ ag' (a.tendsto.eventually e) ht
  · rw [← Filter.map_map, ← a.full h.continuous, hf.map_nhds_eq]
  · exact a.cont.mono fun _ c => hf.continuous.continuousAt.comp c

variable [Parametrization] [NashTheory] {f : L.T → T}

omit [TopologicalSpace T] in
lemma isLocallyAnalytic_pullback_of_comparison_families (h : HasAnalyticHodgeLoci L) {m : Type} [DecidableEq m] [Fintype m]
    {μ : T → HodgeAction m}
    (hμ : ∀ t, ∃ q, LocalCoordinateSection L.coordinates t q ∧
      ∃ X : ∀ y, RSys (aclQ ((L.coordinates ∘ q) y)) HT m,
        AnalyticHodgeFamily (L.coordinates ∘ q) (L.coordinates t) X ∧
        ∀ y, (X y).T = μ (f (q y))) :
    ∀ s ∈ hodgeLoci μ, L.IsLocallyAnalytic (f ⁻¹' s) := by
  intro s hs t
  obtain ⟨e, v, hv, rfl⟩ := mem_hodgeLoci_iff.mp hs
  obtain ⟨q, a, X, sh, he⟩ := hμ t
  obtain ⟨k, g, ag, eg⟩ := (sh.eval e).exists_analytic_tensorFixingLocus hv
  refine ⟨k, g, ag, ?_⟩
  filter_upwards [a.right, (h.continuous.tendsto t).eventually eg] with u hu eg
  have ru : q (L.coordinates u) = u := hu
  simp only [RSys.eval_T, he, ru] at eg
  exact eg

lemma isLocallyAnalytic_pullback (h : HasAnalyticHodgeLoci L) (hf : L.Presents τ f) :
    ∀ s ∈ hodgeLoci τ, L.IsLocallyAnalytic (f ⁻¹' s) := by
  refine h.isLocallyAnalytic_pullback_of_comparison_families fun t => ?_
  obtain ⟨q, a, X, sh, -, e⟩ := h.local_comparison_family t
  exact ⟨q, a, X, sh, fun y => (e y).trans (hf.agree _).symm⟩

lemma isLocallyAnalytic_pullback_withTate (h : HasAnalyticHodgeLoci L) (hf : L.Presents τ f) :
    ∀ s ∈ hodgeLoci (withTateAction ∘ τ), L.IsLocallyAnalytic (f ⁻¹' s) := by
  refine h.isLocallyAnalytic_pullback_of_comparison_families fun t => ?_
  obtain ⟨q, a, X, -, sh, e⟩ := h.local_comparison_family t
  exact ⟨q, a, _, sh, fun y => congrArg withTateAction ((e y).trans (hf.agree _).symm)⟩

end HasAnalyticHodgeLoci
end JointPeriodData

variable [PreconnectedSpace T] [Parametrization] [NashTheory]
variable {P : Type 1} {periodData : P → JointPeriodData n}

theorem hodgeLocusFacts_of_analyticHodgeLoci [Chevalley] (h : ∀ p, (periodData p).HasAnalyticHodgeLoci)
    (cov : IsCoveredBy periodData τ) : HodgeLocusFacts periodData τ := by
  have gen (p) {f} (hf : (periodData p).Presents τ f) {t} (ht : (periodData p).IsGeneric t) :
      IsHodgeGeneric τ (f t) := by
    intro s hs m
    have hit : f t ∈ interior s := by
      rw [mem_interior_iff_mem_nhds, ← hf.isLocalHomeomorph.map_nhds_eq, mem_map]
      filter_upwards [(h p).eventually_mumfordTateGroup_le _ ht] with y hy
      exact mem_hodgeLocus_of_mumfordTateGroup_le hs m (by simpa only [Function.comp_apply, hf.agree])
    have cl : IsClosed (interior s) := by
      refine isClosed_of_closure_subset fun y hy => ?_
      obtain ⟨p', _, g, u, rfl⟩ := cov y
      exact (h p').mem_interior_of_mem_closure_interior g.isLocalHomeomorph ((h p').isLocallyAnalytic_pullback_withTate g s hs) u hy
    have all : interior s = univ :=
      IsClopen.eq_univ ⟨cl, isOpen_interior⟩ ⟨_, hit⟩
    exact fun y => interior_subset (by rw [all]; trivial)
  have mx {t} (ht : IsHodgeGeneric τ t) : mumfordTateGroupOfAction (τ t) = genericMumfordTateGroup τ := by
    obtain ⟨p, f, hf, u, rfl⟩ := cov t
    exact mumfordTateGroup_eq_generic_of_isHodgeGeneric ht (by rw [hf.agree]; exact (h p).vectorChevalley_withTateAction_at _)
  refine {
    countable := countable_hodgeLoci _
    analytic p _ := (h p).isLocallyAnalytic_pullback_withTate
    dense := ?_
    general := gen
    mt_eq := mx
    countable₀ := countable_hodgeLoci _
    analytic₀ p _ := (h p).isLocallyAnalytic_pullback
    outside := avoidsProperHodgeLoci_of_mumfordTateGroup_eq_generic
    mt_eq₀ ht _ out := mx (fun s hs => out s (ht.hodgeLoci_withTateAction_subset hs))
  }
  intro t
  obtain ⟨p, f, hf, u, rfl⟩ := cov t
  rw [mem_closure_iff_frequently, ← hf.isLocalHomeomorph.map_nhds_eq, frequently_map]
  exact (mem_closure_iff_frequently.mp ((h p).dense_isGeneric u)).mono (fun _ => gen p hf)

end OAI.NumberTheory.Transcendence.IteratedPeriods
