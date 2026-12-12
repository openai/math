module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.GlobalTiling
import OAI.NumberTheory.Transcendence.Geo.RET.Removal

/-!
# Splitting the cut

*Arithmetic estimates* §C7 (6518), smooth triangulation.
Given any weak tiling, construct the actual cut piece `Piece`. Only
topology: use the connected-component germs. The disjoint union of
the triangles already labels these. Take the quotient.

We characterize branches, and prove lifting and uniqueness results.
Credits especially Geo.RET.Removal for extension. Related also
OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Disp.Completion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter Set MetricMesh Topology
open scoped ContDiff

variable {S X T : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace T]
  {U N C D : Set S} {p : X → S} {π : T → S} {x : X}

/-- Trace-connected neighborhood bases. -/
structure Whole (A : Set X) : Prop where
  dense : Dense A
  basis (x : X) (V : Set X) : V ∈ 𝓝 x →
    ∃ B ∈ 𝓝[A] x, B ⊆ V ∩ A ∧ IsPreconnected B

lemma Piece.whole (h : Piece U π) : Whole (π ⁻¹' U) :=
  ⟨h.dense, h.normal⟩

/-- Labels for the germ of the core near a point. -/
def tag (U : Set S) (p : X → S) (N C : Set S) : Set X :=
  {x | p x ∈ N ∧
    ∀ᶠ y in 𝓝 x, p y ∈ U → connectedComponentIn (N ∩ U) (p y) = C}

structure Tagged (U : Set S) (p : X → S) : Prop where
  continuous : Continuous p
  dense : Dense (p ⁻¹' U)
  exists_tag {N : Set S} {x : X} : IsOpen N → p x ∈ N → ∃ C, x ∈ tag U p N C

lemma Whole.tagged (h : Whole (p ⁻¹' U)) (hp : Continuous p) : Tagged U p := by
  refine ⟨hp, h.dense, fun {N x} ho hx => ?_⟩
  obtain ⟨B, hm, hs, hb⟩ := h.basis x _ ((ho.preimage hp).mem_nhds hx)
  replace hm := eventually_nhdsWithin_iff.mp (eventually_mem_set.mpr hm)
  obtain ⟨z, hz⟩ : B.Nonempty :=
    ((mem_closure_iff_frequently.mp (h.dense x)).mp hm).exists
  have hc := (hb.image p hp.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem p hz) (show p '' B ⊆ N ∩ U from image_subset_iff.mpr hs)
  exact ⟨_, hx, hm.mono fun y hy hy' =>
    (connectedComponentIn_eq (hc (mem_image_of_mem p (hy hy')))).symm⟩

namespace Tagged

lemma tag_open (h : Tagged U p) (ho : IsOpen N) (C) : IsOpen (tag U p N C) :=
  isOpen_iff_mem_nhds.mpr fun _ hx =>
    inter_mem ((ho.preimage h.continuous).mem_nhds hx.1) (eventually_eventually_nhds.mpr hx.2)

lemma unique (h : Tagged U p) (hc : x ∈ tag U p N C) (hd : x ∈ tag U p N D) :
    C = D := by
  obtain ⟨_, hy, a, b⟩ :=
    ((mem_closure_iff_frequently.mp (h.dense x)).and_eventually (hc.2.and hd.2)).exists
  exact (a hy).symm.trans (b hy)

lemma core (h : Tagged U p) (ho : IsOpen N) (hx : p x ∈ U) :
    x ∈ tag U p N C ↔ p x ∈ N ∧ connectedComponentIn (N ∩ U) (p x) = C := by
  refine ⟨fun hc => ⟨hc.1, hc.2.self_of_nhds hx⟩, ?_⟩
  rintro ⟨hn, rfl⟩
  obtain ⟨D, hd⟩ := h.exists_tag ho hn
  rwa [hd.2.self_of_nhds hx]

end Tagged

/-- The intermediate criterion for a piece. -/
structure SplitOver (U : Set S) (p : X → S) : Prop extends Tagged U p where
  hausdorff : T2Space X
  compact : CompactSpace X
  one (z) : z ∈ U → ∃! x, p x = z
  finite (z) : (p ⁻¹' {z}).Finite

lemma Piece.splitOver (h : Piece U π) : SplitOver U π :=
  ⟨h.whole.tagged h.continuous, h.hausdorff, h.compact, h.unique, h.finite⟩

namespace SplitOver

variable [T2Space S]

lemma proper (h : SplitOver U p) : IsProperMap p := by
  have := h.compact
  exact h.continuous.isProperMap

lemma core_nhds (h : SplitOver U p) {x} (hx : p x ∈ U) : comap p (𝓝 (p x)) ≤ 𝓝 x := by
  have : p ⁻¹' {p x} = {x} :=
    Set.ext fun _ => ⟨fun e => (h.one _ hx).unique e rfl, congrArg p⟩
  simpa [this] using h.proper.isClosedMap.comap_nhds_le (y := p x)

lemma lift_core (h : SplitOver U p) {f : T → S} (hf : Continuous f)
    (hm : ∀ t, f t ∈ U) :
    ∃ g : T → X, Continuous g ∧ ∀ t, p (g t) = f t := by
  choose g hg using fun t => (h.one _ (hm t)).exists
  refine ⟨g, continuous_iff_continuousAt.mpr fun t =>
    Tendsto.mono_right ?_ (h.core_nhds (by rw [hg]; exact hm _)), hg⟩
  rw [tendsto_comap_iff, show p ∘ g = f from funext hg, hg]
  exact hf.continuousAt

lemma preimage_conn (h : SplitOver U p) (hc : IsConnected C) (hcu : C ⊆ U) :
    IsConnected (p ⁻¹' C) := by
  obtain ⟨g, ct, hg⟩ := h.lift_core (T := C) continuous_subtype_val (fun z => hcu z.property)
  have := isConnected_iff_connectedSpace.mp hc
  convert isConnected_range ct using 1
  refine Set.ext fun x => ⟨fun hx =>
    ⟨⟨_, hx⟩, (h.one _ (hcu hx)).unique (hg _) rfl⟩, ?_⟩
  rintro ⟨z, rfl⟩
  exact show p (g z) ∈ C from hg z ▸ z.property

omit [T2Space S] in
lemma trace_tag (h : SplitOver U p) (ho : IsOpen N) (z : S) :
    tag U p N (connectedComponentIn (N ∩ U) z) ∩ p ⁻¹' U =
    p ⁻¹' connectedComponentIn (N ∩ U) z := by
  refine Set.ext fun x => ⟨fun ⟨hc, hx⟩ => ?_, fun hx => ?_⟩
  · rw [← ((h.core ho hx).mp hc).2]
    exact mem_connectedComponentIn ⟨hc.1, hx⟩
  · obtain ⟨hn, hu⟩ := connectedComponentIn_subset _ _ hx
    exact ⟨(h.core ho hu).mpr ⟨hn, (connectedComponentIn_eq hx).symm⟩, hu⟩

lemma tag_conn (h : SplitOver U p) (ho : IsOpen N) (hx : x ∈ tag U p N C) :
    IsConnected (tag U p N C ∩ p ⁻¹' U) := by
  obtain ⟨y, hu, hy⟩ :=
    ((mem_closure_iff_frequently.mp (h.dense x)).and_eventually
      ((h.tag_open ho C).eventually_mem hx)).exists
  have hnu : p y ∈ N ∩ U := ⟨hy.1, hu⟩
  rw [← hy.2.self_of_nhds hu, h.trace_tag ho]
  exact h.preimage_conn ⟨⟨_, mem_connectedComponentIn hnu⟩, isPreconnected_connectedComponentIn⟩
    ((connectedComponentIn_subset _ _).trans inter_subset_right)

lemma tag_small (h : SplitOver U p) {V} (hv : V ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 (p x), ∀ N, IsOpen N → N ⊆ W → ∀ C, x ∈ tag U p N C → tag U p N C ⊆ V := by
  have := h.hausdorff
  have := h.compact
  have f := (h.finite (p x)).sdiff (t := {x}) |>.isClosed
  obtain ⟨K, hm, hk, hs⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem hv (f.isOpen_compl.mem_nhds (by simp)))
  have xi := mem_interior_iff_mem_nhds.mpr hm
  have ho := (h.proper.isClosedMap (K \ interior K) (hk.sdiff isOpen_interior)).isOpen_compl
  refine ⟨_, ho.mem_nhds ?_, fun N hn sub C hx => ?_⟩
  · rintro ⟨y, ⟨hy, no⟩, e⟩
    exact (hs hy).2 ⟨e, fun h => no ((show y = x from h) ▸ xi)⟩
  have pc := (h.tag_conn hn hx).isPreconnected.subset_closure inter_subset_left
    (fun y hy => (h.tag_open hn C).inter_closure ⟨hy, h.dense y⟩)
  refine (pc.subset_of_closure_inter_subset isOpen_interior ⟨_, hx, xi⟩ ?_).trans
    (interior_subset.trans (hs.trans inter_subset_left))
  exact fun y ⟨hc, hy⟩ => Classical.byContradiction fun no =>
    sub hy.1 ⟨y, ⟨closure_minimal interior_subset hk hc, no⟩, rfl⟩

lemma basis (h : SplitOver U p) {V} (hv : V ∈ 𝓝 x) :
    ∃ B, IsOpen B ∧ x ∈ B ∧ B ⊆ V ∧ IsConnected (B ∩ p ⁻¹' U) := by
  obtain ⟨W, hw, H⟩ := h.tag_small hv
  obtain ⟨N, sub, hn, hn'⟩ := mem_nhds_iff.mp hw
  obtain ⟨C, hc⟩ := h.exists_tag hn hn'
  exact ⟨_, h.tag_open hn C, hc, H N hn sub C hc, h.tag_conn hn hc⟩

lemma piece (h : SplitOver U p) : Piece U p := by
  refine ⟨h.hausdorff, h.compact, h.continuous, h.dense, h.one, h.finite, fun x V hv => ?_⟩
  obtain ⟨B, ho, hx, sub, hc⟩ := h.basis hv
  exact ⟨_, mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨_, ho.mem_nhds hx, subset_rfl⟩,
    inter_subset_inter_left _ sub, hc.2⟩

end SplitOver

lemma Whole.basis_open [T2Space X] [CompactSpace X] {A : Set X} (h : Whole A)
    (x) {V} (hv : V ∈ 𝓝 x) :
    ∃ B, IsOpen B ∧ x ∈ B ∧ B ⊆ V ∧ IsConnected (B ∩ A) := by
  have sp : SplitOver A id :=
    ⟨h.tagged continuous_id, inferInstance, inferInstance, fun x _ => ⟨x,rfl,fun _ e => e⟩,
      finite_singleton⟩
  exact sp.basis hv

/-- Lifting across a piece from any compact source, given some trace-dense
part mapping into the core. -/
lemma Piece.lift [T2Space S] [T2Space X] [CompactSpace X] (h : Piece U π)
    {A : Set X} (w : Whole A) (hp : Continuous p) (m : MapsTo p A U) :
    ∃ g : X → T, Continuous g ∧ ∀ x, π (g x) = p x := by
  have := h.hausdorff
  obtain ⟨g, ct, e⟩ := h.splitOver.lift_core (T := A)
    (hp.comp continuous_subtype_val) (fun x => m x.property)
  obtain ⟨l, cl, hl, _⟩ := Analytic.extends_lift_finite_proper w.dense w.basis_open
    h.splitOver.proper h.finite hp ct e
  exact ⟨l, cl, hl⟩

lemma Piece.project [T2Space S] (h : Piece U π) {V : Set S} (hp : Piece V p) (s : V ⊆ U) :
    ∃ g : X → T, Continuous g ∧ ∀ x, π (g x) = p x := by
  have := hp.hausdorff
  have := hp.compact
  exact h.lift hp.whole hp.continuous (fun _ hx => s hx)

lemma Piece.rigid (h : Piece U π) {g : T → T} (ct : Continuous g)
    (e : ∀ t, π (g t) = π t) (t) : g t = t := by
  have := h.hausdorff
  exact closure_minimal
    (show π ⁻¹' U ⊆ {t | g t = id t} from fun t ht => (h.unique _ ht).unique (e t) rfl)
    (isClosed_eq ct continuous_id) (h.dense t)

lemma Piece.equiv [T2Space S] (h : Piece U π) (hp : Piece U p) :
    ∃ g : X ≃ₜ T, ∀ x, π (g x) = p x := by
  obtain ⟨g, cg, eg⟩ := h.project hp subset_rfl
  obtain ⟨f, cf, ef⟩ := hp.project h subset_rfl
  exact ⟨⟨⟨g, f, hp.rigid (cf.comp cg) (fun x => (ef _).trans (eg x)),
    h.rigid (cg.comp cf) (fun t => (eg _).trans (ef t))⟩, cg, cf⟩, eg⟩

lemma Piece.range_eq [T2Space S] (h : Piece U π) : range π = closure U :=
  Subset.antisymm
    (range_subset_iff.mpr fun t => (mapsTo_preimage π U).closure h.continuous (h.dense t))
    (closure_minimal (fun x hx => (h.unique x hx).exists)
      h.splitOver.proper.isClosedMap.isClosed_range)

/-- Given a weak cover with labels, quotient by equality of labels. -/
lemma Tagged.split [T2Space S] [CompactSpace X] (h : Tagged U p) (s : U ⊆ range p)
    (f : ∀ z, (p ⁻¹' {z}).Finite) :
    ∃ (T : Type) (_ : TopologicalSpace T) (π : T → S), Piece U π := by
  let lab (x : X) (N C : Set S) := IsOpen N ∧ x ∈ tag U p N C
  let r := Setoid.ker fun x => (p x, lab x)
  let q := Quotient.mk r
  have rel (x y) : q x = q y ↔ p x = p y ∧ lab x = lab y :=
    Quotient.eq.trans (iff_of_eq (Prod.mk.injEq ..))
  let m : Quotient r → S := Quotient.lift p (fun _ _ e => congrArg Prod.fst e)
  let l : Quotient r → Set S → Set S → Prop :=
    Quotient.lift lab (fun _ _ e => congrArg Prod.snd e)
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have ct : Continuous m := hq.continuous_iff.mpr h.continuous
  have near {x N C} (ho : IsOpen N) (hc : x ∈ tag U p N C) :
      ∀ᶠ t in 𝓝 (q x), l t N C := by
    have : IsOpen {t | l t N C} :=
      show IsOpen {x | IsOpen N ∧ x ∈ tag U p N C} from by
        simpa [ho] using h.tag_open ho C
    exact this.mem_nhds ⟨ho, hc⟩
  have criterion (x y) (e : p x = p y)
      (u : ∀ N C D, IsOpen N → x ∈ tag U p N C → y ∈ tag U p N D → C = D) :
      q x = q y := by
    refine (rel ..).mpr ⟨e, ?_⟩
    funext N C
    apply propext
    constructor
    · rintro ⟨ho, hc⟩
      obtain ⟨D, hd⟩ := h.exists_tag ho (show p y ∈ N from e ▸ hc.1)
      rw [u _ _ _ ho hc hd]
      exact ⟨ho, hd⟩
    · rintro ⟨ho, hc⟩
      obtain ⟨D, hd⟩ := h.exists_tag ho (show p x ∈ N from e ▸ hc.1)
      rw [← u _ _ _ ho hd hc]
      exact ⟨ho, hd⟩
  refine ⟨_, _, m, SplitOver.piece
    ⟨⟨ct, ?_, ?_⟩, ?_, inferInstance, ?_, ?_⟩⟩
  · rintro ⟨x⟩
    exact (show MapsTo q (p ⁻¹' U) (m ⁻¹' U) from fun _ hx => hx).closure
      hq.continuous (h.dense x)
  · rintro N ⟨x⟩ ho hx
    obtain ⟨C, hc⟩ := h.exists_tag (x := x) ho hx
    refine ⟨C, hx, (near ho hc).mono ?_⟩
    rintro ⟨y⟩ ⟨-, hy⟩
    exact hy.2.self_of_nhds
  · apply t2_iff_nhds.mpr
    rintro ⟨x⟩ ⟨y⟩ nb
    change NeBot (𝓝 (q x) ⊓ 𝓝 (q y)) at nb
    have e := tendsto_nhds_unique (ct.continuousAt.tendsto.mono_left
      (inf_le_left (a := 𝓝 (q x)) (b := 𝓝 (q y)))) (ct.continuousAt.tendsto.mono_left inf_le_right)
    refine criterion x y e (fun N C D ho hc hd => ?_)
    obtain ⟨⟨z⟩, ⟨-, hc'⟩, -, hd'⟩ :=
      (((near ho hc).filter_mono inf_le_left).and ((near ho hd).filter_mono inf_le_right)).exists
    exact h.unique hc' hd'
  · intro z hz
    obtain ⟨x, rfl⟩ := s hz
    refine ⟨q x, rfl, ?_⟩
    rintro ⟨y⟩ (e : p y = p x)
    refine criterion y x e fun N C D _ hc hd => ?_
    rw [← hd.2.self_of_nhds hz, ← e]
    exact (hc.2.self_of_nhds (e ▸ hz)).symm
  · intro z
    rw [← image_preimage_eq_of_subset ((subset_univ (m ⁻¹' {z})).trans hq.surjective.range_eq.ge)]
    exact (f z).image q

/-! Weak tilings give splittings, and lift. -/

lemma patch_whole {A : Set patch} (ha : Subtype.val ⁻¹' interior patch ⊆ A) :
    Whole A := by
  have d : Dense (Subtype.val ⁻¹' interior patch : Set patch) := by
    intro z
    rw [closure_subtype, image_preimage_eq_of_subset ?_, closure_interior_patch]
    · exact z.property
    · rw [Subtype.range_val]; exact interior_subset
  refine ⟨d.mono ha, fun z V hv => ?_⟩
  obtain ⟨r, hr, s⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨_, mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨_, Metric.ball_mem_nhds z hr, subset_rfl⟩, inter_subset_inter_left _ s, ?_⟩
  have c : IsPreconnected (Metric.ball z r ∩ (Subtype.val ⁻¹' interior patch)) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    change IsPreconnected (Subtype.val '' ((Subtype.val ⁻¹' (Metric.ball z.val r ∩ interior patch)) :
      Set patch))
    rw [image_preimage_eq_of_subset]
    · exact ((convex_ball _ _).inter convex_patch.interior).isPreconnected
    · rw [Subtype.range_val]; exact inter_subset_right.trans interior_subset
  exact c.subset_closure (inter_subset_inter_right _ ha)
    (fun y hy => Metric.isOpen_ball.inter_closure ⟨hy.1, d y⟩)

variable {c : Coordinates S} [T2Space S]

lemma Cutting.split (h : Cutting c U) :
    ∃ (T : Type) (_ : TopologicalSpace T) (π : T → S), Piece U π := by
  obtain ⟨ι, _, t, ht⟩ := h.tileable
  let u (i : ι) := patch.domRestrict (t i)
  have g (i) : Tagged U (u i) := (patch_whole (fun _ hz => ht.maps i hz)).tagged
    (continuousOn_iff_continuous_domRestrict.mp (ht.continuous i))
  let e (x : Σ _ : ι, patch) := u x.1 x.2
  have : CompactSpace patch := isCompact_iff_compactSpace.mp isCompact_patch
  refine Tagged.split (p := e) ⟨?_, ?_, ?_⟩ ?_ ?_
  · exact continuous_sigma_iff.mpr fun i => (g i).continuous
  · rintro ⟨i, z⟩
    exact (mapsTo_preimage (Sigma.mk i) (e ⁻¹' U)).closure continuous_sigmaMk ((g i).dense z)
  · rintro N ⟨i,z⟩ ho hx
    obtain ⟨C, hc⟩ := (g i).exists_tag (x := z) ho hx
    refine ⟨C, hx, ?_⟩
    rw [← IsOpenEmbedding.sigmaMk.map_nhds_eq]
    exact eventually_map.mpr hc.2
  · intro x hx
    obtain ⟨i, z, hz, rfl⟩ := ht.cover hx
    exact ⟨⟨i, z, hz⟩, rfl⟩
  · intro x
    refine Set.Finite.of_finite_image (f := Sigma.fst) (toFinite _) ?_
    rintro ⟨i,z⟩ (hz : t _ _ = x) ⟨j,y⟩ (hy : t _ _ = x) (e : i = j)
    subst j
    exact congrArg (Sigma.mk _) (Subtype.ext ((ht.good i).inj z.property y.property
      (hz.trans hy.symm)))

def Block (c : Coordinates S) (π : T → S) (t : ℂ → T) :=
  Brick c (π ∘ t)

lemma Piece.tile_lift (h : Piece U π) {t : ℂ → S} (ct : ContinuousOn t patch)
    (m : MapsTo t (interior patch) U) :
    ∃ g : ℂ → T, ContinuousOn g patch ∧ EqOn (π ∘ g) t patch := by
  classical
  have : CompactSpace patch := isCompact_iff_compactSpace.mp isCompact_patch
  obtain ⟨f, cf, hf⟩ := h.lift (patch_whole subset_rfl) (continuousOn_iff_continuous_domRestrict.mp ct)
    (fun _ hz => m hz)
  let g z := if hz : z ∈ patch then f ⟨z, hz⟩ else f ⟨0, zero_mem_patch⟩
  have e : patch.domRestrict g = f := funext (fun z => dite_eq_left z.property)
  rw [← e] at cf hf
  exact ⟨g, continuousOn_iff_continuous_domRestrict.mpr cf, fun z hz => hf ⟨z, hz⟩⟩

lemma Piece.tileable (h : Piece U π) (hc : Cutting c U) : Tileable (Block c π) (π ⁻¹' U) := by
  obtain ⟨ι, fi, t, ht⟩ := hc.tileable
  choose g cg hg using fun i => h.tile_lift (ht.continuous i) (ht.maps i)
  refine ⟨ι, fi, g, ?_, cg, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨a, m, f, e, s⟩ := ht.good i
    exact ⟨a, m.congr (hg i).symm, f, (hg i).comp_left.trans e, s⟩
  · intro i z hz
    change (π ∘ g i) z ∈ U
    rw [hg i (interior_subset hz)]
    exact ht.maps i hz
  · intro i j ne
    rw [Function.onFun, disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact disjoint_left.mp (ht.apart ne)
      ⟨x, hx, (hg i (interior_subset hx)).symm⟩
      ⟨y, hy, (hg j (interior_subset hy)).symm.trans (congrArg π eq)⟩
  · intro x hx
    obtain ⟨i,z,hz,e⟩ := ht.cover hx
    exact ⟨i, z, hz, (h.unique _ hx).unique ((hg i hz).trans e) rfl⟩

/-! Calibration by local connected components. -/

lemma Piece.branches (h : Piece U π) (z : S) (V : T → Set T)
    (hv : ∀ t, π t = z → V t ∈ 𝓝 t) :
    ∃ W ∈ 𝓝 z, ∀ N, IsOpen N → z ∈ N → N ⊆ W →
      let approaches (C : Set S) :=
        (∃ y ∈ N ∩ U, connectedComponentIn (N ∩ U) y = C) ∧ z ∈ closure C
      let B (C : Set S) := closure (π ⁻¹' C)
      (∀ t, π t = z → ∃! C, approaches C ∧ t ∈ B C) ∧
      (∀ C, approaches C → ∃! t, π t = z ∧ t ∈ B C) ∧
      (∀ t, π t = z → ∀ C, approaches C → t ∈ B C →
        B C ∈ 𝓝 t ∧ B C ⊆ V t) := by
  have := h.hausdorff
  have := h.compact
  have k := h.splitOver
  have small (t : T) (e : π t = z) : ∃ W ∈ 𝓝 z, ∀ N, IsOpen N → N ⊆ W →
      ∀ C, t ∈ tag U π N C →
        closure (tag U π N C) ⊆ V t ∩ (π ⁻¹' {z} \ {t})ᶜ := by
    have hm := inter_mem (hv t e) (((h.finite z).sdiff (t := {t})).isClosed.isOpen_compl.mem_nhds
      (x := t) (by simp))
    obtain ⟨K, hm, hk, hs⟩ := exists_mem_nhds_isClosed_subset hm
    obtain ⟨W, hw, r⟩ := k.tag_small hm
    exact ⟨W, e ▸ hw, fun N ho sub C hc => (closure_minimal (r N ho sub C hc) hk).trans hs⟩
  choose! W m sm using small
  refine ⟨⋂ t ∈ π ⁻¹' {z}, W t,
    (biInter_mem (h.finite z)).mpr m, fun N ho hz sub => ?_⟩
  intro approaches B
  have near (t) (e : π t = z) (C) (hc : t ∈ tag U π N C) :
      approaches C ∧ B C ∈ 𝓝 t ∧ B C ⊆ V t ∩ (π ⁻¹' {z} \ {t})ᶜ := by
    obtain ⟨y, hy, yu⟩ := (k.tag_conn ho hc).nonempty
    have r : tag U π N C ∩ π ⁻¹' U = π ⁻¹' C := by
      rw [← hy.2.self_of_nhds yu, k.trace_tag ho]
    have a : tag U π N C ⊆ B C := by
      unfold B
      rw [← r]
      exact fun x hx => (k.tag_open ho C).inter_closure ⟨hx, h.dense x⟩
    refine ⟨⟨⟨_, ⟨hy.1, yu⟩, hy.2.self_of_nhds yu⟩, e ▸
      (mapsTo_preimage π C).closure h.continuous (a hc)⟩,
      mem_of_superset ((k.tag_open ho C).mem_nhds hc) a,
      Subset.trans ?_ (sm t e N ho (sub.trans (iInter₂_subset t e)) C hc)⟩
    exact closure_mono (r ▸ inter_subset_left)
  have belongs (t) (e : π t = z) (C) (ap : approaches C) (ht : t ∈ B C) :
      t ∈ tag U π N C := by
    obtain ⟨D, hd⟩ := k.exists_tag ho (e ▸ hz : π t ∈ N)
    obtain ⟨s, hs, hc⟩ := mem_closure_iff.mp ht _ (k.tag_open ho D) hd
    have r : tag U π N C ∩ π ⁻¹' U = π ⁻¹' C := by
      obtain ⟨y, -, rfl⟩ := ap.1
      exact k.trace_tag ho y
    rw [← r] at hc
    rwa [k.unique hc.1 hs]
  refine ⟨fun t e => ?_, fun C ap => ?_, fun t e C ap ht => ?_⟩
  · obtain ⟨C, hc⟩ := k.exists_tag ho (e ▸ hz : π t ∈ N)
    obtain ⟨ap, hm, -⟩ := near t e C hc
    exact ⟨C, ⟨ap, mem_of_mem_nhds hm⟩, fun D hd => k.unique (belongs t e D hd.1 hd.2) hc⟩
  · have subC : C ⊆ π '' B C := by
      obtain ⟨y, -, rfl⟩ := ap.1
      exact fun x hx => by
        obtain ⟨t, rfl⟩ := (h.unique x (connectedComponentIn_subset _ _ hx).2).exists
        exact ⟨t, subset_closure hx, rfl⟩
    obtain ⟨t, ht, e⟩ :=
      closure_minimal subC (k.proper.isClosedMap _ isClosed_closure) ap.2
    obtain ⟨-, -, hs⟩ := near t e C (belongs t e C ap ht)
    exact ⟨t, ⟨e, ht⟩, fun s g => Classical.byContradiction fun ne =>
      (hs g.2).2 ⟨g.1, ne⟩⟩
  · obtain ⟨-, hm, hs⟩ := near t e C (belongs t e C ap ht)
    exact ⟨hm, hs.trans inter_subset_left⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
