module

public import OAI.Yamabe.Manifolds.Tube.Domains
public import OAI.Yamabe.Manifolds.Tube.Gluing
public import OAI.Yamabe.Manifolds.Space.Basic
public import OAI.Yamabe.Manifolds.SpaceLocalDiffeomorphism
import Mathlib.Topology.Connected.TotallyDisconnected

namespace OAI

/-!
# Smooth Tube and Glue API

Topological facts, local diffeomorphisms, smooth gluing criterion.
-/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Yamabe.Manifolds

variable {X Y A B Z : Type*}

namespace Side

lemma abs_lt_of_mem (s : Side) {r x : ℝ} (hr : 0 < r) (hx : x ∈ s.span r) : |x| < r := by
  rw [_root_.abs_lt]
  cases s
  · exact ⟨hx.1, hx.2.trans_lt hr⟩
  · exact ⟨(neg_lt_zero.mpr hr).trans_le hx.1, hx.2⟩
  · exact hx

lemma mem_span (s : Side) {r x : ℝ} (hr : 0 < r) :
    x ∈ s.span r ↔ |x| < r ∧ (s = .neg → x ≤ 0) ∧ (s = .pos → 0 ≤ x) := by
  refine ⟨fun h => ⟨s.abs_lt_of_mem hr h, ?_, ?_⟩, ?_⟩
  · rintro rfl; exact h.2
  · rintro rfl; exact h.1
  rintro ⟨h, n, p⟩
  rw [_root_.abs_lt] at h
  cases s
  · exact ⟨h.1, n rfl⟩
  · exact ⟨p rfl, h.2⟩
  · exact h

lemma mem_interior (s : Side) {r x : ℝ} (hx : x ∈ s.span r) :
    x ∈ interior (s.span r) ↔ s = .both ∨ x ≠ 0 := by
  cases s
  · rw [span, interior_Ioc]
    exact ⟨fun h => .inr h.2.ne, fun h => ⟨hx.1, hx.2.lt_of_ne (h.resolve_left (by decide))⟩⟩
  · rw [span, interior_Ico]
    exact ⟨fun h => .inr h.1.ne', fun h => ⟨hx.1.lt_of_ne (h.resolve_left (by decide)).symm, hx.2⟩⟩
  · rw [span, interior_Ioo]
    exact iff_of_true hx (.inl rfl)

lemma cl_interior (s : Side) {r : ℝ} (hr : 0 < r) :
    s.span r ⊆ closure (_root_.interior (s.span r)) := by
  cases s
  · rw [span, interior_Ioc, closure_Ioo (neg_lt_zero.mpr hr).ne]
    exact Ioc_subset_Icc_self
  · rw [span, interior_Ico, closure_Ioo hr.ne]
    exact Ico_subset_Icc_self
  · rw [span, interior_Ioo]
    exact subset_closure

end Side

namespace Tube

variable (t : Tube X Y)

/-- Restrict to smaller width, unchanged maps. -/
def shrink {r : ℝ} (hr : 0 < r) (le : r ≤ t.width) : Tube X Y :=
  { t with width := r, width_pos := hr, left_inv := t.left_inv.mono (prod_mono (t.side.mono le) Subset.rfl) }

lemma shrink_domain_subset {r : ℝ} (hr : 0 < r) (le : r ≤ t.width) :
    (t.shrink hr le).domain ⊆ t.domain :=
  prod_mono (t.side.mono le) Subset.rfl

lemma mem_domain_iff {z} : z ∈ t.domain ↔
    |z.1| < t.width ∧ (t.side = .neg → z.1 ≤ 0) ∧ (t.side = .pos → 0 ≤ z.1) :=
  mem_domain.trans (t.side.mem_span t.width_pos)

lemma shrink_domain {r : ℝ} (hr : 0 < r) (le : r ≤ t.width) {z} :
    z ∈ (t.shrink hr le).domain ↔ z ∈ t.domain ∧ |z.1| < r := by
  rw [mem_domain_iff, mem_domain_iff]
  exact ⟨fun h => ⟨⟨h.1.trans_le le, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

lemma shrink_range_subset {r : ℝ} (hr : 0 < r) (le : r ≤ t.width) :
    (t.shrink hr le).range ⊆ t.range :=
  image_mono (t.shrink_domain_subset hr le)

variable [TopologicalSpace Y]

lemma interior_domain {z} (hz : z ∈ t.domain) :
    z ∈ interior t.domain ↔ t.side = .both ∨ z.1 ≠ 0 := by
  rw [domain, interior_prod_eq, interior_univ, mem_prod, and_iff_left (mem_univ _)]
  exact t.side.mem_interior hz.1

lemma cl_interior_domain : t.domain ⊆ closure (interior t.domain) := by
  rw [domain, interior_prod_eq, interior_univ, closure_prod_eq, closure_univ]
  exact prod_mono (t.side.cl_interior t.width_pos) Subset.rfl

lemma isOpen_domain (h : t.side = .both) : IsOpen t.domain := by
  rw [domain, span, h]
  exact isOpen_Ioo.prod isOpen_univ

lemma isCompact_strip [CompactSpace Y] {r : ℝ} (hr : r < t.width) :
    IsCompact {z ∈ t.domain | |z.1| ≤ r} := by
  let K := Icc (-r) r ×ˢ (univ : Set Y)
  have : {z ∈ t.domain | |z.1| ≤ r} = K ∩
      ((⋂ _ : t.side = .neg, {z | z.1 ≤ 0}) ∩ (⋂ _ : t.side = .pos, {z | 0 ≤ z.1})) := by
    ext z
    simp only [mem_domain_iff, K, mem_inter_iff, mem_prod, mem_Icc, ← abs_le,
      mem_univ, and_true, mem_iInter, mem_ofPred]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans_lt hr, h.2⟩, h.1⟩⟩
  rw [this]
  exact (isCompact_Icc.prod isCompact_univ).inter_right
    ((isClosed_iInter fun _ => isClosed_le continuous_fst continuous_const).inter
     (isClosed_iInter fun _ => isClosed_le continuous_const continuous_fst))

/-- A neighborhood of the zero strip contains a uniform strip. -/
lemma strip_of_nhds [CompactSpace Y] {s : Set (ℝ × Y)}
    (hs : ∀ y, s ∈ 𝓝[t.domain] (0, y)) :
    ∃ r > 0, r < t.width ∧ ∀ z ∈ t.domain, |z.1| ≤ r → z ∈ s := by
  let u := interior {z | z ∈ t.domain → z ∈ s}
  have h : ({0} : Set ℝ) ×ˢ univ ⊆ u := by
    rintro ⟨x, y⟩ ⟨(rfl : x = 0), _⟩
    exact mem_interior_iff_mem_nhds.mpr (mem_nhdsWithin_iff_eventually.mp (hs y))
  obtain ⟨v, w, hv, _, hz, hw, hsub⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_univ isOpen_interior h
  obtain ⟨δ, hδ, hv⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (hz rfl))
  obtain ⟨r, hr, h⟩ := exists_between (lt_min hδ t.width_pos)
  refine ⟨r, hr, (lt_min_iff.mp h).2, fun z hzd hzr => ?_⟩
  have : z.1 ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hzr.trans_lt (lt_min_iff.mp h).1
  exact interior_subset (hsub ⟨hv this, hw (mem_univ _)⟩) hzd

end Tube

namespace Glue

variable (g : Glue A B X Y)

/-- Shrink all tubes jointly. -/
def shrink {r : ℝ} (hr : 0 < r) (le : r ≤ g.tube.width) : Glue A B X Y :=
  { g with
    leftTube := g.leftTube.shrink hr (g.leftTube_width.symm ▸ le)
    rightTube := g.rightTube.shrink hr (g.rightTube_width.symm ▸ le)
    tube := g.tube.shrink hr le
    leftTube_width := rfl, rightTube_width := rfl
    left_eq := g.left_eq.mono (g.leftTube.shrink_domain_subset ..)
    right_eq := g.right_eq.mono (g.rightTube.shrink_domain_subset ..) }

lemma isOpen_dom [TopologicalSpace Y] : IsOpen g.tube.domain :=
  g.tube.isOpen_domain g.tube_side

@[elab_as_elim] lemma induction (motive : X → Prop)
    (left : ∀ a, a ∉ g.leftTube.seam → motive (g.left a))
    (right : ∀ b, b ∉ g.rightTube.seam → motive (g.right b))
    (seam : ∀ y, motive (g.tube.centralSlice y)) (x : X) : motive x := by
  rcases g.cases x with ⟨a, rfl⟩|⟨b, rfl⟩
  · by_cases ha : a ∈ g.leftTube.seam
    · rcases ha with ⟨y, rfl⟩; rw [g.left_mid]; exact seam _
    · exact left _ ha
  · by_cases hb : b ∈ g.rightTube.seam
    · rcases hb with ⟨y, rfl⟩; rw [g.right_mid]; exact seam _
    · exact right _ hb

end Glue

private lemma range_emb {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {f : M → N} {k : N → M} (he : Function.LeftInverse k f)
    (hf : Continuous f) (hk : ContinuousOn k (range f)) : IsEmbedding f :=
  IsEmbedding.subtypeVal.comp
    (IsEmbedding.of_leftInverse he hk.domRestrict hf.rangeFactorization)

variable [TopologicalSpace X] [Space X] [TopologicalSpace Y] [Space Y]
  [TopologicalSpace A] [Space A] [TopologicalSpace B] [Space B]
  [TopologicalSpace Z] {n : ℕ∞} {t : Tube X Y}

namespace Tube.RegularOn

variable {s : Set X} (h : t.RegularOn s)
include h

lemma continuousOn : ContinuousOn t.embedding t.domain :=
  h.smoothOn.continuousOn

lemma continuousOn_inv : ContinuousOn t.inv t.range :=
  h.smoothOn_inv.continuousOn

lemma map_nhdsWithin {z} (hz : z ∈ t.domain) :
    map t.embedding (𝓝[t.domain] z) = 𝓝[s] (t z) :=
  (t.left_inv.map_nhdsWithin_eq (t.inv_embedding hz)
    (h.continuousOn_inv _ (t.mapsTo hz)) (h.continuousOn _ hz)).trans
    (le_antisymm (nhdsWithin_mono _ h.sub) (nhdsWithin_le_of_mem (h.nhds (t.mapsTo hz))))

lemma shrink {r : ℝ} (hr : 0 < r) (le : r ≤ t.width) : (t.shrink hr le).RegularOn s := by
  refine ⟨h.smoothOn.mono (t.shrink_domain_subset hr le), h.smoothOn_inv.mono (t.shrink_range_subset hr le),
    (t.shrink_range_subset hr le).trans h.sub, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hz, hz'⟩ := (t.shrink_domain _ _).mp hz
  change _ ∈ 𝓝[s] t z
  rw [← h.map_nhdsWithin hz]
  refine mem_map.mpr ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_fst.abs continuous_const).mem_nhds hz')]
    with z hz hz' using (t.shrink hr le).mapsTo ((t.shrink_domain _ _).mpr ⟨hz, hz'⟩)

lemma compact_strip [CompactSpace Y] {r : ℝ} (hr : r < t.width) :
    IsCompact (t.embedding '' {z ∈ t.domain | |z.1| ≤ r}) :=
  (t.isCompact_strip hr).image_of_continuousOn (h.continuousOn.mono fun _ hz => hz.1)

lemma exists_shrink [CompactSpace Y] {u : Set X} (hu : ∀ y, u ∈ 𝓝[s] (t.centralSlice y)) :
    ∃ (r : ℝ) (hr : 0 < r) (lt : r < t.width), (t.shrink hr lt.le).range ⊆ u := by
  have hus : ∀ y, t.embedding ⁻¹' u ∈ 𝓝[t.domain] (0, y) := by
    intro y
    rw [← mem_map, h.map_nhdsWithin (t.centralSlice_domain _)]
    exact hu y
  obtain ⟨r, hr, lt, hsub⟩ := t.strip_of_nhds hus
  refine ⟨r, hr, lt, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hz, h'z⟩ := (t.shrink_domain _ _).mp hz
  exact hsub _ hz h'z.le

lemma smooth_centralSlice : Smooth ⊤ t.centralSlice :=
  smoothOn_univ.mp (h.smoothOn.comp (smoothOn_const.prodMk smoothOn_id) (fun y _ => t.centralSlice_domain y))

lemma compact_seam [CompactSpace Y] : IsCompact t.seam :=
  isCompact_range h.smooth_centralSlice.continuous

lemma smoothWithin_inv {x} (hx : x ∈ t.range) : SmoothWithin ⊤ t.inv s x :=
  (h.smoothOn_inv _ hx).mono_of_mem_nhdsWithin (h.nhds hx)

lemma localInverseWithin {z} (hz : z ∈ t.domain) :
    LocalInverseWithin ⊤ t.embedding t.inv t.domain s z :=
  have hr := h.nhds (t.mapsTo hz)
  ⟨hz, h.smoothOn _ hz, h.smoothWithin_inv (t.mapsTo hz),
   eventually_nhdsWithin_of_forall fun _ hz => h.sub (t.mapsTo hz),
   (eventually_mem_set.mpr hr).mono fun _ hx => t.mapsTo_inv hx,
   eventually_nhdsWithin_of_forall fun _ hz => t.inv_embedding hz,
   (eventually_mem_set.mpr hr).mono fun _ hx => t.embedding_inv hx⟩

lemma smoothWithin_iff [Space Z] {f : X → Z} {z} (hz : z ∈ t.domain) :
    SmoothWithin n f s (t z) ↔ SmoothWithin n (f ∘ t.embedding) t.domain z := by
  refine ⟨fun hf => hf.comp ((h.smoothOn _ hz).of_le le_top) (fun _ hz => h.sub (t.mapsTo hz)),
    fun hf => ?_⟩
  have hx := t.mapsTo hz
  exact ((hf.comp_of_eq ((h.smoothOn_inv _ hx).of_le le_top) t.mapsTo_inv (t.inv_embedding hz)).congr_of_mem
      (fun _ hx => congrArg f (t.embedding_inv hx).symm) hx).mono_of_mem_nhdsWithin (h.nhds hx)

lemma seam_closure_neg {u : Set X} (hs : t.side ≠ .pos)
    (hu : ∀ z ∈ t.domain, z.1 < 0 → t z ∈ u) : t.seam ⊆ closure u := by
  rintro _ ⟨y, rfl⟩
  have sub : Ioo (-t.width) 0 ×ˢ univ ⊆ t.domain := by
    rintro z ⟨⟨hz, hz'⟩, _⟩
    exact t.mem_domain_iff.mpr ⟨abs_lt.mpr ⟨hz, hz'.trans t.width_pos⟩, fun _ => hz'.le, fun e => (hs e).elim⟩
  refine ((h.continuousOn _ (t.centralSlice_domain y)).mono sub).mem_closure ?_
    (fun z hz => hu z (sub hz) hz.1.2)
  rw [closure_prod_eq, closure_univ, closure_Ioo (neg_lt_zero.mpr t.width_pos).ne]
  exact ⟨⟨(neg_lt_zero.mpr t.width_pos).le, le_rfl⟩, mem_univ _⟩

lemma seam_closure_pos {u : Set X} (hs : t.side ≠ .neg)
    (hu : ∀ z ∈ t.domain, 0 < z.1 → t z ∈ u) : t.seam ⊆ closure u := by
  rintro _ ⟨y, rfl⟩
  have sub : Ioo 0 t.width ×ˢ univ ⊆ t.domain := by
    rintro z ⟨⟨hz, hz'⟩, _⟩
    exact t.mem_domain_iff.mpr ⟨abs_lt.mpr ⟨(neg_lt_zero.mpr t.width_pos).trans hz, hz'⟩,
      fun e => (hs e).elim, fun _ => hz.le⟩
  refine ((h.continuousOn _ (t.centralSlice_domain y)).mono sub).mem_closure ?_
    (fun z hz => hu z (sub hz) hz.1.1)
  rw [closure_prod_eq, closure_univ, closure_Ioo t.width_pos.ne]
  exact ⟨⟨le_rfl, t.width_pos.le⟩, mem_univ _⟩

lemma dense_compl_seam : Dense t.seamᶜ := by
  intro x
  by_cases hx : x ∈ t.seam
  · by_cases e : t.side = .pos
    · exact h.seam_closure_pos (by rw [e]; decide)
        (fun _ hz hz' => (t.embedding_mem_seam hz).not.mpr hz'.ne') hx
    exact h.seam_closure_neg e (fun _ hz hz' => (t.embedding_mem_seam hz).not.mpr hz'.ne) hx
  exact subset_closure hx

end Tube.RegularOn

namespace Tube.Regular

variable (h : t.Regular)
include h

lemma mem_nhds {x} (hx : x ∈ t.range) : t.range ∈ 𝓝 x :=
  nhdsWithin_univ x ▸ h.nhds hx

lemma isOpen : IsOpen t.range :=
  isOpen_iff_mem_nhds.mpr fun _ hx => h.mem_nhds hx

lemma map_nhds {z} (hz : z ∈ t.domain) : map t.embedding (𝓝[t.domain] z) = 𝓝 (t z) :=
  (h.map_nhdsWithin hz).trans (nhdsWithin_univ _)

lemma shrink {r : ℝ} (hr : 0 < r) (le : r ≤ t.width) : (t.shrink hr le).Regular :=
  RegularOn.shrink h hr le

lemma smoothAt_inv {x} (hx : x ∈ t.range) : SmoothAt ⊤ t.inv x :=
  h.smoothWithin_inv hx

lemma smoothAt_iff [Space Z] {f : X → Z} {z} (hz : z ∈ t.domain) :
    SmoothAt n f (t z) ↔ SmoothWithin n (f ∘ t.embedding) t.domain z :=
  h.smoothWithin_iff hz

lemma localInverseAt {z} (hz : z ∈ interior t.domain) : LocalInverseAt ⊤ t.embedding t.inv z :=
  have hx := t.mapsTo (interior_subset hz)
  have hn := mem_interior_iff_mem_nhds.mp hz
  ⟨h.smoothOn.smoothAt hn, h.smoothAt_inv hx,
   (eventually_mem_set.mpr hn).mono fun _ hz => t.inv_embedding hz,
   (eventually_mem_set.mpr (h.mem_nhds hx)).mono fun _ hx => t.embedding_inv hx⟩

lemma localDiffeomorphismAt {z} (hz : z ∈ interior t.domain) :
    LocalDiffeomorphismAt ⊤ t.embedding z := ⟨_, h.localInverseAt hz⟩

end Tube.Regular

namespace Glue.Regular

variable {g : Glue A B X Y} (h : g.Regular)
include h

lemma shrink {r : ℝ} (hr : 0 < r) (le : r ≤ g.tube.width) : (g.shrink hr le).Regular :=
  { h with
    regular_leftTube := h.regular_leftTube.shrink hr (g.leftTube_width.symm ▸ le)
    regular_rightTube := h.regular_rightTube.shrink hr (g.rightTube_width.symm ▸ le)
    tube := h.tube.shrink hr le }

lemma isClosedEmbedding_left : IsClosedEmbedding g.left :=
  ⟨range_emb g.left_inv h.smooth_left.continuous h.smoothOn_left.continuousOn, h.closed_left⟩

lemma nhds_left {a} (ha : a ∉ g.leftTube.seam) : range g.left ∈ 𝓝 (g.left a) :=
  mem_of_superset (h.closed_right.isOpen_compl.mem_nhds (g.left_mem_right.not.mpr ha))
    (fun x hx => (g.cases x).resolve_right hx)

lemma smoothAt_leftInv {a} (ha : a ∉ g.leftTube.seam) : SmoothAt ⊤ g.leftInv (g.left a) :=
  h.smoothOn_left.smoothAt (h.nhds_left ha)

lemma localInverseAt_left {a} (ha : a ∉ g.leftTube.seam) : LocalInverseAt ⊤ g.left g.leftInv a :=
  ⟨h.smooth_left _, h.smoothAt_leftInv ha, Eventually.of_forall g.left_inv,
    (eventually_mem_set.mpr (h.nhds_left ha)).mono fun _ hx => g.left_leftInv hx⟩

lemma localDiffeomorphismAt_left {a} (ha : a ∉ g.leftTube.seam) :
    LocalDiffeomorphismAt ⊤ g.left a := ⟨_, h.localInverseAt_left ha⟩

lemma localInverseWithin_left (a) : LocalInverseWithin ⊤ g.left g.leftInv univ (range g.left) a :=
  ⟨mem_univ _, h.smooth_left _, h.smoothOn_left _ (mem_range_self a), Eventually.of_forall mem_range_self,
    Eventually.of_forall fun _ => mem_univ _, Eventually.of_forall g.left_inv,
    eventually_nhdsWithin_of_forall fun _ hx => g.left_leftInv hx⟩

lemma smoothAt_left [Space Z] {f : X → Z} {a} (ha : a ∉ g.leftTube.seam)
    (hf : SmoothAt n (f ∘ g.left) a) :
    SmoothAt n f (g.left a) :=
  (hf.comp_of_eq ((h.smoothAt_leftInv ha).of_le le_top) (g.left_inv a)).congr_of_eventuallyEq
    ((eventually_mem_set.mpr (h.nhds_left ha)).mono fun _ hx => congrArg f (g.left_leftInv hx).symm)

lemma isClosedEmbedding_right : IsClosedEmbedding g.right :=
  ⟨range_emb g.right_inv h.smooth_right.continuous h.smoothOn_right.continuousOn, h.closed_right⟩

lemma nhds_right {b} (hb : b ∉ g.rightTube.seam) : range g.right ∈ 𝓝 (g.right b) :=
  mem_of_superset (h.closed_left.isOpen_compl.mem_nhds (g.right_mem_left.not.mpr hb))
    (fun x hx => (g.cases x).resolve_left hx)

lemma smoothAt_rightInv {b} (hb : b ∉ g.rightTube.seam) : SmoothAt ⊤ g.rightInv (g.right b) :=
  h.smoothOn_right.smoothAt (h.nhds_right hb)

lemma localInverseAt_right {b} (hb : b ∉ g.rightTube.seam) : LocalInverseAt ⊤ g.right g.rightInv b :=
  ⟨h.smooth_right _, h.smoothAt_rightInv hb, Eventually.of_forall g.right_inv,
    (eventually_mem_set.mpr (h.nhds_right hb)).mono fun _ hx => g.right_rightInv hx⟩

lemma localDiffeomorphismAt_right {b} (hb : b ∉ g.rightTube.seam) :
    LocalDiffeomorphismAt ⊤ g.right b := ⟨_, h.localInverseAt_right hb⟩

lemma localInverseWithin_right (b) : LocalInverseWithin ⊤ g.right g.rightInv univ (range g.right) b :=
  ⟨mem_univ _, h.smooth_right _, h.smoothOn_right _ (mem_range_self b), Eventually.of_forall mem_range_self,
    Eventually.of_forall fun _ => mem_univ _, Eventually.of_forall g.right_inv,
    eventually_nhdsWithin_of_forall fun _ hx => g.right_rightInv hx⟩

lemma smoothAt_right [Space Z] {f : X → Z} {b} (hb : b ∉ g.rightTube.seam)
    (hf : SmoothAt n (f ∘ g.right) b) :
    SmoothAt n f (g.right b) :=
  (hf.comp_of_eq ((h.smoothAt_rightInv hb).of_le le_top) (g.right_inv b)).congr_of_eventuallyEq
    ((eventually_mem_set.mpr (h.nhds_right hb)).mono fun _ hx => congrArg f (g.right_rightInv hx).symm)

lemma localDiffeomorphismAt_tube {z} (hz : z ∈ g.tube.domain) :
    LocalDiffeomorphismAt ⊤ g.tube.embedding z :=
  h.tube.localDiffeomorphismAt (g.isOpen_dom.interior_eq.symm ▸ hz)

/-- Smooth gluing criterion. -/
lemma smooth [Space Z] {f : X → Z}
    (hl : Smooth n (f ∘ g.left)) (hr : Smooth n (f ∘ g.right))
    (ht : ∀ y, SmoothAt n (f ∘ g.tube.embedding) (0, y)) : Smooth n f :=
  g.induction (SmoothAt n f) (fun _ ha => h.smoothAt_left ha (hl _))
    (fun _ hb => h.smoothAt_right hb (hr _))
    (fun y => (h.tube.smoothAt_iff (g.tube.centralSlice_domain y)).mpr (ht y).smoothWithin)

lemma continuous {f : X → Z} (hl : Continuous (f ∘ g.left)) (hr : Continuous (f ∘ g.right)) :
    Continuous f := by
  rw [← continuousOn_univ, ← g.cover]
  apply ContinuousOn.union_of_isClosed _ _ h.closed_left h.closed_right
  · exact (hl.comp_continuousOn h.smoothOn_left.continuousOn).congr
      (fun _ hx => congrArg f (g.left_leftInv hx).symm)
  · exact (hr.comp_continuousOn h.smoothOn_right.continuousOn).congr
      (fun _ hx => congrArg f (g.right_rightInv hx).symm)

lemma continuous_join {p : A → Z} {q : B → Z} (hp : Continuous p) (hq : Continuous q)
    (hm : ∀ y, p (g.leftTube.centralSlice y) = q (g.rightTube.centralSlice y)) : Continuous (g.join p q) :=
  h.continuous (hp.congr fun _ => (g.join_left ..).symm)
    (hq.congr fun _ => (g.join_right hm _).symm)

lemma compact [CompactSpace A] [CompactSpace B] : CompactSpace X := by
  constructor
  rw [← g.cover]
  exact (isCompact_range h.smooth_left.continuous).union (isCompact_range h.smooth_right.continuous)

lemma connected [ConnectedSpace A] [ConnectedSpace B] [Nonempty Y] : ConnectedSpace X := by
  rw [connectedSpace_iff_univ, ← g.cover]
  apply IsConnected.union _ (isConnected_range h.smooth_left.continuous)
    (isConnected_range h.smooth_right.continuous)
  rw [g.inter]
  exact range_nonempty _

lemma connected_left [PreconnectedSpace X] [ConnectedSpace Y] : ConnectedSpace A := by
  let y := Classical.ofNonempty (α := Y)
  refine { toPreconnectedSpace := ?_, toNonempty := ⟨g.leftTube.centralSlice y⟩ }
  apply preconnectedSpace_of_forall_constant
  intro p hp a b
  let q : B → Bool := fun _ => p (g.leftTube.centralSlice y)
  have hm : ∀ z, p (g.leftTube.centralSlice z) = q (g.rightTube.centralSlice z) := fun _ =>
    PreconnectedSpace.constant inferInstance (hp.comp h.regular_leftTube.smooth_centralSlice.continuous)
  rw [← g.join_left p q a, ← g.join_left p q b]
  exact PreconnectedSpace.constant inferInstance (h.continuous_join hp continuous_const hm)

lemma connected_right [PreconnectedSpace X] [ConnectedSpace Y] : ConnectedSpace B := by
  let y := Classical.ofNonempty (α := Y)
  refine { toPreconnectedSpace := ?_, toNonempty := ⟨g.rightTube.centralSlice y⟩ }
  apply preconnectedSpace_of_forall_constant
  intro q hq a b
  let p : A → Bool := fun _ => q (g.rightTube.centralSlice y)
  have hm : ∀ z, p (g.leftTube.centralSlice z) = q (g.rightTube.centralSlice z) := fun _ =>
    PreconnectedSpace.constant inferInstance (hq.comp h.regular_rightTube.smooth_centralSlice.continuous)
  rw [← g.join_right hm a, ← g.join_right hm b]
  exact PreconnectedSpace.constant inferInstance (h.continuous_join continuous_const hq hm)

lemma closure_compl_right : closure (range g.right)ᶜ = range g.left := by
  refine Subset.antisymm
    (closure_minimal (fun x hx => (g.cases x).resolve_right hx) h.closed_left) ?_
  rintro _ ⟨a, rfl⟩
  exact (h.smooth_left.continuous.continuousAt.continuousWithinAt).mem_closure
    (h.regular_leftTube.dense_compl_seam a) (fun _ ha => g.left_mem_right.not.mpr ha)

lemma closure_compl_left : closure (range g.left)ᶜ = range g.right := by
  refine Subset.antisymm
    (closure_minimal (fun x hx => (g.cases x).resolve_left hx) h.closed_right) ?_
  rintro _ ⟨b, rfl⟩
  exact (h.smooth_right.continuous.continuousAt.continuousWithinAt).mem_closure
    (h.regular_rightTube.dense_compl_seam b) (fun _ hb => g.right_mem_left.not.mpr hb)

lemma cl_interior_left : closure (interior (range g.left)) = range g.left := by
  rw [interior_eq_compl_closure_compl, h.closure_compl_left, h.closure_compl_right]

lemma cl_interior_right : closure (interior (range g.right)) = range g.right := by
  rw [interior_eq_compl_closure_compl, h.closure_compl_right, h.closure_compl_left]

end Glue.Regular

end Yamabe.Manifolds

end

end

end OAI
