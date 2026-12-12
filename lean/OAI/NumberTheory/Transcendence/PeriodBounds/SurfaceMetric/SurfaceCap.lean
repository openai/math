module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceQuotients
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DeckModels
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveDisks

/-!
# Capping a surface

* Cap: compactification by finitely many punctures, dense image.
* Prolongation of proper holomorphic maps. Uses the finite-cluster
  limit lemma from MCurve.Disks (also used there for cusps;
  cf. OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Disp.Completion).
* Characterize existence of a Cap: the cocompact filter splits
  into finitely many disjoint punctured-disk ends (`CoverCompactification`).
  For the sufficiency direction we fill the ends, defining the
  topology via neighborhoods and the atlas via `QuotientCharts.prescribe`.
  We only need end tiles good on punctured neighborhoods and don't
  require globally disjoint targets.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Set Filter Topology Metric

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

namespace Cap

lemma dense (c : Cap S) : DenseRange c.ι := by
  simpa only [DenseRange, compl_compl] using FiniteSurfaceMaps.dense c.finite.countable

lemma conn [ConnectedSpace S] (c : Cap S) : ConnectedSpace c.X :=
  (FiniteSurfaceMaps.removal c.embed.isInducing c.finite.countable).2.mp inferInstance

/-- Intrinsic neighborhood, possibly at a puncture. -/
@[expose] def lee (c : Cap S) (x : c.X) : Filter S :=
  comap c.ι (𝓝 x)

variable (c : Cap S)

lemma di : IsDenseInducing c.ι := ⟨c.embed.isInducing, c.dense⟩

instance (x : c.X) : (c.lee x).NeBot := c.di.comap_nhds_neBot x

lemma lee_in (s : S) : c.lee (c.ι s) = 𝓝 s := (c.embed.isInducing.nhds_eq_comap s).symm

lemma lee_base (x : c.X) {u} (hu : u ∈ c.lee x) :
    ∃ v ∈ c.lee x, IsPreconnected v ∧ v ⊆ u := by
  obtain ⟨u', hu', sub⟩ := hu
  obtain ⟨d, hd, i, -, h⟩ := FiniteSurfaceMaps.disk hu' c.finite.countable
  refine ⟨c.ι ⁻¹' d, preimage_mem_comap hd, ?_, (preimage_mono i).trans sub⟩
  rw [← c.embed.isInducing.isPreconnected_image, image_preimage_eq_inter_range]
  exact h.isConnected.isPreconnected

lemma lee_escape {x : c.X} (hx : x ∉ range c.ι) : c.lee x ≤ cocompact S := by
  intro u hu
  obtain ⟨K, hK, sub⟩ := mem_cocompact.mp hu
  exact ⟨_, (hK.image c.hol.continuous).isClosed.isOpen_compl.mem_nhds
    (fun e => hx (image_subset_range _ _ e)), fun s hs => sub
      (fun hs' => hs (mem_image_of_mem _ hs'))⟩

lemma lee_split : (⨆ x : ↥((range c.ι)ᶜ), c.lee x) = cocompact S := by
  apply le_antisymm (iSup_le fun x => c.lee_escape x.property)
  intro u hu
  let K := closure (c.ι '' uᶜ)
  have sub : K ⊆ range c.ι := by
    intro x hx
    by_contra h
    obtain ⟨v, hv, i⟩ := (mem_iSup.mp hu ⟨x,h⟩ : u ∈ c.lee x)
    obtain ⟨_, hz, s, hs, rfl⟩ := mem_closure_iff_nhds.mp hx v hv
    exact hs (i hz)
  have hK : IsCompact K := isClosed_closure.isCompact
  have h : IsCompact (c.ι ⁻¹' K) := by
    rw [c.embed.isInducing.isCompact_iff, image_preimage_eq_of_subset sub]
    exact hK
  refine mem_cocompact.mpr ⟨_, h, ?_⟩
  exact fun s hs => by_contra fun n => hs (subset_closure ⟨s,n,rfl⟩)

lemma no_cluster [LocallyCompactSpace S] (s : S) :
    ¬ ClusterPt (c.ι s) (map c.ι (cocompact S)) := by
  obtain ⟨K, hK, k⟩ := exists_compact_mem_nhds s
  intro h
  have q : ∃ᶠ t in cocompact S, c.ι t ∈ c.ι '' K :=
    frequently_map.mp (h.frequently (eventually_mem_set.mpr
      (c.embed.isOpenMap.image_mem_nhds k)))
  obtain ⟨t, ⟨v, hv, e⟩, ht⟩ := (q.and_eventually
    (eventually_mem_set.mpr hK.compl_mem_cocompact)).exists
  exact ht (c.embed.injective e ▸ hv)

end Cap

namespace CoverCompactification

lemma escape {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {f : A → B}
    (hf : IsProperMap f) : Tendsto f (cocompact A) (cocompact B) :=
  CocompactMap.tendsto_of_forall_preimage fun _ => hf.isCompact_preimage

private lemma limit (a : Cap T) (c : Cap S) {b : T → S} (hb : IsProperMap b)
    {x : a.X} (hx : x ∉ range a.ι) :
    ∃ y ∈ (range c.ι)ᶜ, Tendsto (c.ι ∘ b) (a.lee x) (𝓝 y) := by
  refine OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve.limit_of_finite_cluster _ ?_ c.finite ?_
  · intro u hu
    obtain ⟨v, hv, h, sub⟩ := a.lee_base x (mem_map.mp hu)
    exact ⟨_, image_mem_map hv, h.image _ (c.hol.continuous.comp hb.continuous).continuousOn,
      image_subset_iff.mpr sub⟩
  · have := ChartedSpace.locallyCompactSpace ℂ S
    rintro _ hy ⟨s, rfl⟩
    refine c.no_cluster s (hy.mono ?_)
    rw [← map_map]
    exact map_mono ((escape hb).mono_left (a.lee_escape hx))

private lemma hol [IsSurface T] (a : Cap T) (c : Cap S) {b : T → S} (hb : Hol b)
    {f : a.X → c.X} (hf : Continuous f) (e : f ∘ a.ι = c.ι ∘ b) : Hol f := by
  have h : ∀ x ∈ range a.ι, HolAt f x := by
    rintro _ ⟨t,rfl⟩
    have : Nonempty T := ⟨t⟩
    let d := a.embed.toOpenPartialHomeomorph _
    have h := (c.hol.comp hb)
    rw [← e] at h
    have ht : t ∈ d.source := trivial
    refine ((h _).comp _ (holAt_symm ht (a.hol _))).congr_of_eventuallyEq ?_
    exact (d.eventually_right_inverse (d.map_source ht)).mono fun _ h => congrArg f h.symm
  intro x
  apply FiniteSurfaceMaps.removable hf.continuousAt
  exact (eventually_mem_set.mpr
    (nhdsNE_le_cofinite x (show range a.ι ∈ cofinite from a.finite))).mono h

lemma prolong [IsSurface T] {b : T → S} (hb : Hol b) (hp : IsProperMap b)
    (a : Cap T) (c : Cap S) : ∃! z, Prolong a c b z := by
  let f := a.di.extend (c.ι ∘ b)
  have e : f ∘ a.ι = c.ι ∘ b := funext (a.di.extend_eq (c.hol.continuous.comp hp.continuous))
  have cont : Continuous f := by
    refine a.di.continuous_extend fun x => ?_
    by_cases hx : x ∈ range a.ι
    · obtain ⟨t,rfl⟩ := hx
      change ∃ y, Tendsto _ (a.lee (a.ι t)) (𝓝 y)
      rw [a.lee_in]
      exact ⟨_, (c.hol.continuous.comp hp.continuous).tendsto _⟩
    obtain ⟨_, -, h⟩ := limit a c hp hx
    exact ⟨_, h⟩
  refine ⟨f, ⟨hol a c hb cont e, congrFun e, ?_⟩, fun z hz => ?_⟩
  · intro x h
    by_contra hx
    obtain ⟨y, hy, t⟩ := limit a c hp hx
    rw [← e] at t
    have eqn : y = f x := tendsto_nhds_unique t ((cont.tendsto x).comp tendsto_comap)
    exact hy (eqn.symm ▸ h)
  · exact a.dense.equalizer hz.hol.continuous cont ((funext hz.comm).trans e.symm)

end CoverCompactification

namespace Prolong

variable {b : T → S} {a : Cap T} {c : Cap S} {z : a.X → c.X}

lemma fiber (h : Prolong a c b z) (s : S) :
    z ⁻¹' {c.ι s} = a.ι '' (b ⁻¹' {s}) := by
  refine Subset.antisymm (fun x hx => ?_) (image_subset_iff.mpr fun x hx =>
    (h.comm x).trans (congrArg _ hx))
  obtain ⟨t, rfl⟩ := h.clean _ ⟨s, Eq.symm hx⟩
  exact ⟨t, c.embed.injective ((h.comm t).symm.trans hx), rfl⟩

lemma finiteHol (h : Prolong a c b z) (hb : FiniteHol b) : FiniteHol z := by
  refine ⟨h.hol, h.hol.continuous.isProperMap, fun y => ?_⟩
  by_cases hy : y ∈ range c.ι
  · obtain ⟨s, rfl⟩ := hy
    rw [h.fiber]
    exact (hb.finite _).image _
  apply a.finite.subset
  rintro x hx ⟨t, rfl⟩
  exact hy ⟨_, (h.comm t).symm.trans hx⟩

lemma regular (h : Prolong a c b z) {s} (hs : s ∉ branchValues b) :
    c.ι s ∉ branchValues z := by
  rintro ⟨x, bad, e⟩
  obtain ⟨t, ht, rfl⟩ := show x ∈ a.ι '' (b ⁻¹' {s}) by rwa [← h.fiber]
  obtain ⟨u, hu, i⟩ := not_not.mp (fun n => hs ⟨t, n, ht⟩)
  refine bad ⟨_, a.embed.isOpenMap.image_mem_nhds hu, ?_⟩
  rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ he
  rw [h.comm, h.comm] at he
  exact congrArg a.ι (i hv hw (c.embed.injective he))

lemma degree [IsSurface S] [IsSurface T] [ConnectedSpace S] (h : Prolong a c b z)
    (hb : FiniteHol b) : fiberDegree z = fiberDegree b := by
  have := c.conn
  obtain ⟨s, hs⟩ := (FiniteSurfaceMaps.dense hb.countable_branch).nonempty
  rw [← (h.finiteHol hb).ncard (h.regular hs), h.fiber, ncard_image_of_injective _ a.embed.injective,
    hb.ncard hs]

end Prolong

namespace CoverCompactification

variable {I : Type}

@[expose] def tail (p : Tile S) : Filter S :=
  map p (𝓝[≠] 0)

structure Ends (p : I → Tile S) : Prop where
  good : ∀ i, (p i).source ∈ 𝓝[≠] 0
  disjoint : Pairwise fun i j => Disjoint (tail (p i)) (tail (p j))
  total : (⨆ i, tail (p i)) = cocompact S

abbrev rond : Set ℂ := ball 0 1 \ {0}

lemma rond_mem : rond ∈ 𝓝[≠] (0 : ℂ) :=
  inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ zero_lt_one)) self_mem_nhdsWithin

variable [IsSurface S]

lemma collar (c : Cap S) {x} (hx : x ∉ range c.ι) {u} (hu : u ∈ 𝓝 x) :
    ∃ (p : Tile S) (d : Tile c.X),
      p.source = rond ∧ tail p = c.lee x ∧ d.source = ball 0 1 ∧ d 0 = x ∧
      d.target ⊆ u ∧ EqOn (c.ι ∘ p) d p.source := by
  have he : insert x (range c.ι) ∈ 𝓝 x :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (nhdsNE_le_cofinite x c.finite) |>.elim fun _ h =>
      mem_of_superset h.1 fun y hy => (eq_or_ne y x).imp_right fun ne => h.2 ⟨hy, ne⟩
  obtain ⟨d, hd, rfl, sub⟩ := Tile.exists_disk (inter_mem he hu) zero_lt_one
  have hd0 : (0 : ℂ) ∈ d.source := by simp [hd]
  have : Nonempty c.X := ⟨d 0⟩
  have := c.dense.nonempty
  let e := c.embed.toOpenPartialHomeomorph _
  have image : e.target = range c.ι := IsOpenEmbedding.toOpenPartialHomeomorph_target ..
  let p : Tile S := Tile.ofHol (d.trans e.symm) (fun z hz => by
    have g := holAt_symm (e.map_target hz.2) (c.hol _)
    rw [e.right_inv hz.2] at g
    exact g.comp _ (d.hol hz.1))
  have dom {z} (hz : z ∈ d.source) : d z ∈ range c.ι ↔ z ≠ 0 :=
    ⟨fun h e => hx (e ▸ h),
     fun ne => (sub (d.map_source hz)).1.resolve_left (fun e => ne (d.injOn hz hd0 e))⟩
  have eqn : p.source = rond := by
    change d.source ∩ d ⁻¹' e.target = ball 0 1 \ {0}
    rw [image, ← hd]
    exact Set.ext fun z => and_congr_right dom
  have near : 𝓝[d ⁻¹' range c.ι] 0 = 𝓝[≠] 0 :=
    nhdsWithin_eq_iff_eventuallyEqSet.mpr <|
      (d.open_source.eventually_mem hd0).mono fun _ h => propext (dom h)
  refine ⟨p, d, eqn, map_injective c.embed.injective ?_, hd, rfl,
    sub.trans inter_subset_right, fun _ hz => e.right_inv hz.2⟩
  unfold tail Cap.lee
  rw [map_map, map_comap, ← nhdsWithin, ← d.map_nhdsWithin_preimage_eq hd0, near]
  refine Filter.map_congr ?_
  have ps : p.source ∈ 𝓝[≠] 0 := eqn.symm ▸ rond_mem
  filter_upwards [ps] with z hz
  exact e.right_inv hz.2

lemma ends (c : Cap S) :
    ∃ (J : Type) (_ : Finite J) (p : J → Tile S), Ends p ∧ ∀ i, (p i).source = rond := by
  choose p d dom lee more using fun i : ↥((range c.ι)ᶜ) => collar c i.property univ_mem
  refine ⟨_, c.finite.to_subtype, p, ⟨fun i => (dom i).symm ▸ rond_mem, ?_, ?_⟩, dom⟩
  · intro i j ne
    rw [lee, lee]
    exact disjoint_comap (disjoint_nhds_nhds.mpr (Subtype.val_injective.ne ne))
  · simpa only [lee] using c.lee_split

private inductive Camp (p : I → Tile S)
  | day (x : S)
  | tip (i : I)

namespace Camp

variable {p : I → Tile S}
omit [IsSurface S]

private def patch (i : I) (z : ℂ) : Camp p :=
  if z = 0 then tip i else day ((p i) z)

private lemma patch_zero (i : I) : patch i 0 = (tip i : Camp p) := ite_eq_left rfl

private lemma patch_ne (i : I) {z : ℂ} (hz : z ≠ 0) :
    patch i z = (day ((p i) z) : Camp p) :=
  ite_eq_right hz

private def air : Camp p → Filter (Camp p)
  | day x => map day (𝓝 x)
  | tip i => map (patch i) (𝓝 0)

private instance : TopologicalSpace (Camp p) := .mkOfNhds air

private lemma patch_map (i : I) {z} (hz : z = 0 ∨ z ∈ (p i).source) :
    map (patch i) (𝓝 z) = air (patch i z : Camp p) := by
  by_cases ne : z = 0
  · rw [ne, patch_zero]; rfl
  rw [patch_ne _ ne]
  change _ = map day (𝓝 ((p i) z))
  rw [← (p i).map_nhds_eq (hz.resolve_left ne), map_map]
  exact Filter.map_congr ((eventually_ne_nhds ne).mono (fun _ hw => patch_ne _ hw))

private lemma patch_good (h : Ends p) (i : I) :
    ∀ᶠ z in 𝓝 (0 : ℂ), z = 0 ∨ z ∈ (p i).source := by
  rw [← nhdsNE_sup_pure, eventually_sup]
  exact ⟨(eventually_mem_set.mpr (h.good i)).mono fun _ => Or.inr, Or.inl rfl⟩

variable (h : Ends p)
include h

private lemma nhds_air (x : Camp p) : 𝓝 x = air x := by
  refine TopologicalSpace.nhds_mkOfNhds _ _ ?_ ?_
  · rintro (x | i) u hu
    · have := mem_of_mem_nhds (mem_map.mp hu)
      exact this
    · rw [mem_pure, ← patch_zero]
      have := mem_of_mem_nhds (mem_map.mp hu)
      exact this
  · rintro (x | i) u hu
    · exact eventually_map.mpr (eventually_eventually_nhds.mpr (mem_map.mp hu))
    · rw [air, eventually_map]
      filter_upwards [patch_good h i, eventually_eventually_nhds.mpr (mem_map.mp hu)] with z hz hz'
      rw [← patch_map i hz]
      exact hz'

private lemma nhds_day (x : S) : 𝓝 (day x : Camp p) = map day (𝓝 x) := nhds_air h _

private lemma nhds_tip (i : I) :
    𝓝 (tip i : Camp p) = map day (tail (p i)) ⊔ pure (tip i) := by
  have e : map (patch i) (𝓝[≠] 0) = map (day : S → Camp p) (tail (p i)) := by
    rw [tail, map_map]
    exact Filter.map_congr (eventually_mem_nhdsWithin.mono (fun _ hz => patch_ne i hz))
  rw [nhds_air h, air, ← nhdsNE_sup_pure, map_sup, map_pure, patch_zero, e]

private lemma day_open : IsOpenEmbedding (day : S → Camp p) := by
  have inh (x : S) := (nhds_day h x).symm
  have cont := continuous_iff_continuousAt.mpr (fun x => (inh x).le)
  exact .of_continuous_injective_isOpenMap cont (fun _ _ => day.inj) (isOpenMap_iff_nhds_le.mpr
    fun x => (inh x).ge)

private lemma t2 [T2Space S] : T2Space (Camp p) := by
  have hd (f : Filter S) (i : I) : Disjoint (map day f) (pure (tip i : Camp p)) := by
    refine Filter.disjoint_iff.mpr ⟨_, range_mem_map, {tip i}, rfl, disjoint_left.mpr ?_⟩
    rintro _ ⟨x,rfl⟩ e
    cases e
  have inj := (day_open h).injective
  have he (x : S) (i : I) : Disjoint (𝓝 (day x : Camp p)) (𝓝 (tip i)) := by
    have := ChartedSpace.locallyCompactSpace ℂ S
    rw [nhds_day h, nhds_tip h, disjoint_sup_right, disjoint_map inj]
    exact ⟨(disjoint_nhds_cocompact x).mono_right ((le_iSup _ i).trans h.total.le), hd _ _⟩
  apply t2Space_iff_disjoint_nhds.mpr
  rintro (x|i) (y|j) ne
  · rw [nhds_day h, nhds_day h, disjoint_map inj]
    exact disjoint_nhds_nhds.mpr (ne ∘ congrArg _)
  · exact he _ _
  · exact (he _ _).symm
  · rw [nhds_tip h, nhds_tip h, disjoint_sup_left, disjoint_sup_right, disjoint_map inj,
      disjoint_sup_right]
    exact ⟨⟨h.disjoint (ne ∘ congrArg _), hd _ _⟩,
      (hd _ _).symm, disjoint_pure_pure.mpr ne⟩

private lemma compact [Finite I] : CompactSpace (Camp p) := by
  classical
  refine ⟨isCompact_of_finite_subcover ?_⟩
  intro α U o cov
  obtain ⟨s, hs⟩ := (finite_range (tip : I → Camp p)).isCompact.elim_finite_subcover
    U o ((subset_univ _).trans cov)
  have outer : day ⁻¹' (⋃ i ∈ s, U i) ∈ cocompact S := by
    rw [← h.total, mem_iSup]
    intro i
    have n := (isOpen_biUnion fun index (_ : index ∈ s) => o index).mem_nhds
      (hs (mem_range_self i))
    rw [nhds_tip h, mem_sup] at n
    exact n.1
  obtain ⟨K, hk, sub⟩ := mem_cocompact.mp outer
  obtain ⟨t, ht⟩ := (hk.image (day_open h).continuous).elim_finite_subcover
    U o ((subset_univ _).trans cov)
  refine ⟨s ∪ t, ?_⟩
  rw [Finset.set_biUnion_union]
  rintro (x|i) -
  · by_cases hx : x ∈ K
    · exact .inr (ht ⟨_, hx, rfl⟩)
    · exact .inl (sub hx)
  · exact .inl (hs (mem_range_self _))

private structure Good (e : OpenPartialHomeomorph ℂ (Camp p)) : Prop where
  day : ∀ z ∈ e.source, ∀ x, e z = Camp.day x →
    ∃ c : Tile S, z ∈ c.source ∧ c z = x ∧ Camp.day ∘ c =ᶠ[𝓝 z] e
  tip : ∀ z ∈ e.source, ∀ i, e z = Camp.tip i → z = 0 ∧ ⇑e = patch i

private lemma day_good (c : Tile S) :
    ∃ e : OpenPartialHomeomorph ℂ (Camp p),
      Good e ∧ ⇑e = day ∘ c ∧ c.source ⊆ e.source := by
  have : Nonempty S := ⟨c 0⟩
  let d := (day_open h).toOpenPartialHomeomorph _
  refine ⟨c.trans d, ⟨?_, ?_⟩, rfl, fun _ hz => ⟨hz, trivial⟩⟩
  · exact fun z hz _ eqn => ⟨c, hz.1, day.inj eqn, .rfl⟩
  · intro z hz i eqn
    change day (c z) = _ at eqn
    cases eqn

private lemma tip_good (i : I) : ∃ e, Good e ∧ (tip i : Camp p) ∈ e.target := by
  let f := (patch i : ℂ → Camp p)
  obtain ⟨u, sub, o, h0⟩ := _root_.mem_nhds_iff.mp (patch_good h i)
  have m {z} (hz : z ∈ u) : map f (𝓝 z) = 𝓝 (f z) := by
    rw [nhds_air h]; exact patch_map i (sub hz)
  have c : ContinuousOn f u := fun _ hz => ContinuousAt.continuousWithinAt (m hz).le
  have op : IsOpenMap (u.domRestrict f) := by
    rw [isOpenMap_iff_nhds_le]
    intro z
    change 𝓝 (f z) ≤ map (f ∘ Subtype.val) _
    rw [← map_map, o.isOpenEmbedding_subtypeVal.map_nhds_eq, m z.property]
  have j : InjOn f u := by
    intro z hz w hw e
    unfold f patch at e
    split_ifs at e with a b b
    · exact a.trans b.symm
    · exact (p i).injOn ((sub hz).resolve_left a) ((sub hw).resolve_left b) (day.inj e)
  -- As in Tile.ofInjOn.
  let d := OpenPartialHomeomorph.ofContinuousOpenRestrict (j.toPartialEquiv f u) c op o
  refine ⟨d, ⟨?_, ?_⟩, ?_⟩
  · intro z hz x hx
    change patch i z = _ at hx
    by_cases z0 : z = 0
    · rw [z0, patch_zero] at hx
      cases hx
    rw [patch_ne _ z0] at hx
    exact ⟨p i, (sub hz).resolve_left z0, day.inj hx,
      (eventually_ne_nhds z0).mono fun _ hw => (patch_ne _ hw).symm⟩
  · intro z hz k hx
    change patch i z = _ at hx
    by_cases z0 : z = 0
    · rw [z0, patch_zero] at hx
      cases hx
      exact ⟨z0, rfl⟩
    rw [patch_ne _ z0] at hx
    cases hx
  · rw [← patch_zero]
    exact d.map_source (x := 0) h0

end Camp

open Camp

omit [IsSurface S] in
private lemma compat {p : I → Tile S} (e d : OpenPartialHomeomorph ℂ (Camp p))
    (he : Good e) (hd : Good d) (z : ℂ) (hz : z ∈ e.source) (ht : e z ∈ d.target) :
    HolAt (d.symm ∘ e) z := by
  let w := d.symm (e z)
  have hw : w ∈ d.source := d.map_target ht
  have ew : d w = e z := d.right_inv ht
  cases eqn : e z with
  | tip i =>
    obtain ⟨z0, ep⟩ := he.tip _ hz i eqn
    obtain ⟨w0, dp⟩ := hd.tip _ hw i (ew.trans eqn)
    have hw' : z ∈ d.source := (z0.trans w0.symm).symm ▸ hw
    rw [ep.trans dp.symm]
    exact contMDiffAt_id.congr_of_eventuallyEq (d.eventually_left_inverse hw')
  | day x =>
    obtain ⟨a, ha, ea, la⟩ := he.day _ hz x eqn
    obtain ⟨b, hb, eb, lb⟩ := hd.day _ hw x (ew.trans eqn)
    have h : a z ∈ b.target := eb.trans ea.symm ▸ b.map_source hb
    have g : HolAt (b.symm ∘ a) z := (b.hol_symm h).comp _ (a.hol ha)
    have t : Tendsto (b.symm ∘ a) (𝓝 z) (𝓝 w) := by
      simpa only [Function.comp_apply, ea, ← eb, b.left_inv hb] using
        (show Tendsto _ _ _ from g.continuousAt)
    refine g.congr_of_eventuallyEq ?_
    filter_upwards [la, t.eventually lb, t (d.open_source.mem_nhds hw),
      a.continuousAt ha (b.open_target.mem_nhds h)] with v e1 e2 hv hav
    simp only [Function.comp_apply] at e1 e2 ⊢
    rw [b.right_inv hav, e1] at e2
    rw [e2]
    exact d.left_inv hv

lemma cap [Finite I] {p : I → Tile S} (h : Ends p) : Nonempty (Cap S) := by
  have cov (x : Camp p) : ∃ e, Good e ∧ x ∈ e.target := by
    cases x with
    | tip i => exact tip_good h i
    | day s =>
      obtain ⟨c, hz, rfl⟩ := Tile.exists_center s
      obtain ⟨e, he, eqn, sub⟩ := day_good h c
      have ez : e 0 = day (c 0) := congrFun eqn 0
      exact ⟨_, he, ez ▸ e.map_source (sub hz)⟩
  obtain ⟨_, m, ok⟩ := QuotientCharts.prescribe Good cov compat
  have := compact h
  have : IsSurface (Camp p) := {
    t2 := t2 h
    second := ChartedSpace.secondCountable_of_sigmaCompact ℂ _ }
  refine ⟨{ X := Camp p, ι := day, hol := ?_, embed := day_open h, finite := ?_ }⟩
  · intro s
    obtain ⟨c, hz, rfl⟩ := Tile.exists_center s
    obtain ⟨e, he, eqn, sub⟩ := day_good h c
    apply (c.holAt_source hz _).mpr
    rw [← eqn]
    exact ok e he _ (sub hz)
  · refine (finite_range tip).subset ?_
    rintro (s|i) hx
    · exact (hx (mem_range_self _)).elim
    · exact mem_range_self _

end CoverCompactification
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
