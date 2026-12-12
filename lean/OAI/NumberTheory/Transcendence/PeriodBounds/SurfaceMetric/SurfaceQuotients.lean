module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.FiniteMaps
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DeckGroups
import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize
import OAI.NumberTheory.Transcendence.Analytic.Manifold

/-!
# Surfaces on covers and quotients

Assembly proofs of `Hull` and `Boarding`. Last ingredient: building
surfaces by prescribing tiles (cf. Mathlib's charted-space constructions
for local homeomorphisms & quotient manifolds; Sail for the sphere;
and Geo.RET.Trace pulling cPlots back).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Set Filter
open scoped Manifold ContDiff

namespace QuotientCharts

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]

/-- Take these for tiles. -/
lemma prescribe (a : OpenPartialHomeomorph ℂ X → Prop)
    (cov : ∀ x, ∃ e, a e ∧ x ∈ e.target)
    (compat : ∀ e d, a e → a d → ∀ z ∈ e.source, e z ∈ d.target →
      HolAt (d.symm ∘ e) z) :
    ∃ _ : ChartedSpace ℂ X, IsManifold 𝓘(ℂ) ω X ∧
      ∀ e, a e → ∀ z ∈ e.source, HolAt e z := by
  choose e he he' using cov
  let : ChartedSpace ℂ X := {
    atlas := {d | a d.symm}
    chartAt := fun x => (e x).symm
    mem_chart_source := he'
    chart_mem_atlas := he }
  have : IsManifold 𝓘(ℂ) ω X := by
    apply isManifold_of_contDiffOn
    intro u v hu hv z hz
    apply ContDiffAt.contDiffWithinAt
    exact contMDiffAt_iff_contDiffAt.mp (compat _ _ hu hv z hz.1.1 hz.1.2)
  refine ⟨inferInstance, this, fun d hd z hz => ?_⟩
  exact contMDiffAt_symm_of_mem_maximalAtlas (e := d.symm)
    (IsManifold.subset_maximalAtlas hd) hz

/-- Surfaces descend. -/
lemma descend [T2Space X] {p : S → X} (hp : Reg p) (hh : ∀ γ : deck p, Hol γ.val) :
    ∃ _ : ChartedSpace ℂ X, IsSurface X ∧ Hol p := by
  let a (e : OpenPartialHomeomorph ℂ X) :=
    ∃ (c : Tile S) (l : OpenPartialHomeomorph S X), p = l ∧ e = c.trans l
  refine (prescribe a ?cov ?compat).imp fun cs h => ?body
  case body =>
    obtain ⟨m, ok⟩ := h
    have ho := hp.cover.isOpenMap
    have := _root_.Topology.IsOpenQuotientMap.secondCountableTopology
      (show IsOpenQuotientMap p from ⟨hp.surj, hp.cover.continuous, ho⟩)
    refine ⟨{}, ?_⟩
    intro s
    obtain ⟨c, hz, rfl⟩ := Tile.exists_center s
    apply (c.holAt_source hz _).mpr
    obtain ⟨l, hl, rfl⟩ := hp.cover.isLocalHomeomorph (c 0)
    exact ok (c.trans l) ⟨c, l, rfl, rfl⟩ _ ⟨hz, hl⟩
  · rintro x
    obtain ⟨s, rfl⟩ := hp.surj x
    obtain ⟨c, hz, rfl⟩ := Tile.exists_center s
    obtain ⟨l, hl, rfl⟩ := hp.cover.isLocalHomeomorph (c 0)
    exact ⟨_, ⟨c, l, rfl, rfl⟩, (c.trans l).map_source (x := 0) ⟨hz, hl⟩⟩
  · rintro _ _ ⟨c, l, el, rfl⟩ ⟨d, r, er, rfl⟩ z hz ht
    change HolAt (d.symm ∘ r.symm ∘ l ∘ c) z
    refine ContMDiffAt.comp _ (d.hol_symm ?_) ?_
    · exact ht.2
    obtain ⟨γ, hγ⟩ := hp.transitive (show p (c z) = p (r.symm (l (c z))) by
      rw [congrFun el (c z), er]
      exact (r.right_inv ht.1).symm)
    have h := (hh γ _).comp _ (c.hol hz.1)
    apply h.congr_of_eventuallyEq
    have hs : γ.val (c z) ∈ r.source := hγ ▸ r.map_target ht.1
    filter_upwards [h.continuousAt (r.open_source.mem_nhds hs)] with w hw
    dsimp
    rw [← el, ← deck_act γ (c w), congrFun er (γ.val (c w))]
    exact r.left_inv hw

/-- Surfaces ascend. -/
lemma ascend [T2Space X] [SecondCountableTopology X] {p : X → S}
    (hp : IsLocalHomeomorph p) :
    ∃ _ : ChartedSpace ℂ X, IsSurface X ∧ Hol p := by
  let a (e : OpenPartialHomeomorph ℂ X) :=
    ∀ z ∈ e.source, HolAt (p ∘ e) z
  have cov (x : X) : ∃ e, a e ∧ x ∈ e.target := by
    obtain ⟨l, hx, el⟩ := hp x
    let c := Tile.here (l x)
    refine ⟨c.trans l.symm, ?_, ⟨hx, ?_⟩⟩
    · intro z hz
      apply (c.hol hz.1).congr_of_eventuallyEq
      filter_upwards [(c.trans l.symm).open_source.mem_nhds hz] with w hw
      rw [el]
      exact l.right_inv hw.2
    · exact Tile.mem_here _
  refine (prescribe a cov ?compat).imp fun cs h => ?body
  case body =>
    obtain ⟨m, ok⟩ := h
    have : IsSurface X := {}
    refine ⟨this, ?_⟩
    intro x
    obtain ⟨e, he, hx⟩ := cov x
    rw [← e.right_inv hx]
    exact ((Tile.ofHol e (ok e he)).holAt_source (e.map_target hx) _).mpr
      (he _ (e.map_target hx))
  intro e d he hd z hz ht
  refine FiniteSurfaceMaps.holAt_cancel (p := p ∘ d) ((d.symm.continuousAt ht).comp (e.continuousAt hz))
    (hd _ (d.map_target ht)) ?_ ?_
  · obtain ⟨l, hl, el⟩ := hp (d ((d.symm ∘ e) z))
    rw [el]
    exact ⟨_, (d.trans l).open_source.mem_nhds ⟨d.map_target ht, hl⟩, (d.trans l).injOn⟩
  · apply (he _ hz).congr_of_eventuallyEq
    filter_upwards [e.continuousAt hz (d.open_target.mem_nhds ht)] with w hw
    exact congrArg p (d.right_inv hw)

lemma surface_cover {p : X → S} (hp : IsCoveringMap p) (hc : ∀ x, (p ⁻¹' {x}).Countable) :
    ∃ _ : ChartedSpace ℂ X, IsSurface X ∧ Hol p := by
  have := DeckQuotients.t2 hp
  have := DeckQuotients.second hp hc
  exact ascend hp.isLocalHomeomorph

private theorem lp (Y : Type) [TopologicalSpace Y] [ChartedSpace ℂ Y] :
    LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace ℂ Y
attribute [local instance] lp

lemma surface_cover_reg {p : X → S} (hp : Reg p) :
    ∃ _ : ChartedSpace ℂ X, IsSurface X ∧ Hol p := by
  have := hp.connected
  have := Curves.Covering.locallyPath_of_localHomeomorph hp.cover.isLocalHomeomorph
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact surface_cover hp.cover (DeckQuotients.countable_cover hp.cover)

variable (S)

lemma slc : StronglyLocallyContractibleSpace S := by
  let := Analytic.Plots.ofManifold ℂ S
  have := (Analytic.Plots.atlasOK ℂ S).cManifold
  exact Analytic.CManifold.slc S

lemma universal [ConnectedSpace S] :
    ∃ (U : Type) (_ : TopologicalSpace U) (_ : ChartedSpace ℂ U) (p : U → S),
      IsSurface U ∧ SimplyConnectedSpace U ∧ Reg p ∧ Hol p := by
  have := slc S
  obtain ⟨U, tu, p, hs, hp⟩ := Reg.universal S
  obtain ⟨cs, su, hol⟩ := surface_cover_reg hp
  exact ⟨U, tu, cs, p, su, hs, hp, hol⟩

variable {S} {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
variable {p : T → S}

section
omit [IsSurface S] [IsSurface T] [ChartedSpace ℂ T]
lemma pathConnectedSpace [ConnectedSpace S] : PathConnectedSpace S :=
  pathConnectedSpace_iff_connectedSpace.mpr inferInstance

lemma ncard_cover [PreconnectedSpace S] (hp : IsCoveringMap p) (x : S) :
    (p ⁻¹' {x}).ncard = fiberDegree p := by
  have : ConnectedSpace S := ⟨⟨x⟩⟩
  have : PathConnectedSpace S := pathConnectedSpace
  unfold fiberDegree
  have h : ∀ y : S, (p ⁻¹' {y}).ncard = (p ⁻¹' {x}).ncard :=
    fun y => DeckQuotients.ncard hp (PathConnectedSpace.joined _ _)
  rw [iSup_congr (g := fun _ => (p ⁻¹' {x}).ncard) h, ciSup_const]

lemma card_deck (hp : Reg p) : Nat.card (deck p) = fiberDegree p := by
  have := hp.connected
  let x := p (Classical.ofNonempty)
  have := hp.surj.connectedSpace hp.cover.continuous
  rw [← ncard_cover hp.cover x, hp.ncard]

end

lemma branch_compact (hp : Hol p) (hp' : IsProperMap p)
    (h : ∃ K : Set S, IsCompact K ∧ range p ⊆ K) :
    (branchValues p).Finite := by
  obtain ⟨K, hK, hs⟩ := h
  obtain ⟨hc, hd⟩ := FiniteSurfaceMaps.closed_branch hp hp'
  exact (hK.of_isClosed_subset hc ((image_subset_range _ _).trans hs)).finite hd

lemma factor_universal
    {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [SimplyConnectedSpace U]
    {p : U → S} {b : T → S} (hp : Reg p) (hh : Hol p) (hb : Reg b) (h : Hol b) :
    ∃ (q : U → T) (ψ : deck p →* deck b),
      Reg q ∧ Hol q ∧ (∀ x, b (q x) = p x) ∧
      Function.Surjective ψ ∧ (∀ (γ : deck p) x, q (γ.val x) = (ψ γ).val (q x)) := by
  have := hb.connected
  have : PathConnectedSpace T := pathConnectedSpace
  obtain ⟨t, ht⟩ := hb.surj (p Classical.ofNonempty)
  obtain ⟨q, hq, -, eqn⟩ := FiniteSurfaceMaps.lift h hb.cover hh ht
  have r := hp.between hb.cover hq.continuous eqn
  obtain ⟨ψ, hψ, sr⟩ := hp.descend hb hq.continuous r.surj eqn
  exact ⟨q, ψ, r, hq, congrFun eqn, sr, hψ⟩

end QuotientCharts

theorem Boarding.of_prerequisites : Boarding :=
  { slc := QuotientCharts.slc
    universal := Reg.universal
    pi := Reg.pi
    small := DeckQuotients.small
    deck_hol := FiniteSurfaceMaps.deck_hol
    deck_finite := FiniteSurfaceMaps.deck_finite }

attribute [local instance] QuotientCharts.lp

theorem Hull.of_prerequisites : Hull :=
  { simply_plane := inferInstanceAs (∀ k : Kind, SimplyConnectedSpace k.Plane)
    model_reg := fun h => Reg.of_simply h.cover h.surj
    reg := Reg.of_simply
    holAt_cancel := FiniteSurfaceMaps.holAt_cancel
    hol_cancel := FiniteSurfaceMaps.hol_cancel
    deck_hol := FiniteSurfaceMaps.hol_cover
    deck_ext := Reg.deck_ext
    deck_finite := Reg.finite
    card_deck := QuotientCharts.card_deck
    lift := FiniteSurfaceMaps.lift
    lift_tile := FiniteSurfaceMaps.lift_tile
    ncard_cover := QuotientCharts.ncard_cover
    proper_cover := DeckQuotients.proper
    reg_between := by
      intro U _ _ _ T _ _ _ S _ _ _ _ p b q hp hb hq e
      have : PathConnectedSpace T := QuotientCharts.pathConnectedSpace
      exact hp.between hb hq (funext e)
    descend_deck := by
      intro U _ _ _ T _ _ _ S _ _ _ p b q hp hb hq e
      have := hb.connected
      have : PathConnectedSpace T := QuotientCharts.pathConnectedSpace
      exact hp.descend hb hq (hp.between hb.cover hq (funext e)).surj (funext e)
    power := FiniteSurfaceMaps.power
    finiteHol := FiniteHol.of_nonconstant
    comp := FiniteHol.comp
    isOpenMap := FiniteHol.isOpenMap
    surj := FiniteHol.surj
    closed_branch := fun h => FiniteSurfaceMaps.closed_branch h.hol h.proper
    finite_branch := fun h =>
      QuotientCharts.branch_compact h.hol h.proper ⟨_, isCompact_univ, subset_univ _⟩
    cover := FiniteHol.cover
    degree_pos := FiniteHol.degree_pos
    ncard_le := FiniteHol.ncard_le
    ncard := FiniteHol.ncard
    degree_comp := FiniteHol.degree_comp
    quotient_surface := QuotientCharts.descend
    cover_compact := fun h =>
      have hp := h.continuous.isProperMap
      ⟨QuotientCharts.branch_compact h hp ⟨_, isCompact_range h.continuous, subset_rfl⟩,
       FiniteSurfaceMaps.cover_on h hp⟩
    generic_degree := fun h _ hx =>
      have hp := h.continuous.isProperMap
      ⟨FiniteSurfaceMaps.finite_regular h hp hx, FiniteSurfaceMaps.regular_degree h hp hx⟩
    deriv_ne := FiniteSurfaceMaps.deriv_ne
    factor_universal := QuotientCharts.factor_universal }

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
