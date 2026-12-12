import OAI.Geometry.Skein.SeparatingCut.RegularSlice

/-!
Subdivide a compact oriented arc cover into a finite directed graph. For weights constant on
connected pieces, the sums over sources and sinks agree.
-/

/-! ## Oriented endpoint balance in rectangles, via finite graphs -/

namespace OAI.Topology.OrientedCurve

open scoped _root_.Topology
open Function Set Filter
noncomputable section

variable {M : Type} [TopologicalSpace M]

structure Arc (K L R : Set M) where
  strand : ℝ→M
  lo : ℝ
  hi : ℝ
  lt : lo < hi
  continuousOn : ContinuousOn strand (Icc lo hi)
  stays : MapsTo strand (Icc lo hi) K
  inj : InjOn strand (Icc lo hi)
  openSubarc_mem_nhds {u v t} : lo ≤ u → v ≤ hi → t ∈ Ioo u v → strand '' Ioo u v ∈ 𝓝[K] (strand t)
  avoids_sinks {t} : t ∈ Ico lo hi → strand t ∉ R
  avoids_sources {t} : t ∈ Ioc lo hi → strand t ∉ L

variable {K L R : Set M}
namespace Arc
variable (s : Arc K L R)

abbrev openArc := s.strand '' Ioo s.lo s.hi

abbrev traceSet := s.strand '' Icc s.lo s.hi

abbrev startPoint := s.strand s.lo

abbrev endPoint := s.strand s.hi

abbrev covers := s.openArc ∪ (L ∩ {s.startPoint} ∪ R ∩ {s.endPoint})

variable [T2Space M]

omit [T2Space M] in
lemma start_mem_traceSet : s.startPoint ∈ s.traceSet :=
  mem_image_of_mem _ (left_mem_Icc.mpr s.lt.le)

omit [T2Space M] in
lemma end_mem_traceSet : s.endPoint ∈ s.traceSet := mem_image_of_mem _ (right_mem_Icc.mpr s.lt.le)

omit [T2Space M] in
lemma openArc_traceSet : s.openArc ⊆ s.traceSet := image_mono Ioo_subset_Icc_self

omit [T2Space M] in
lemma disjoint_boundary : Disjoint s.openArc (L ∪ R) := Set.disjoint_left.mpr (by
  rintro y ⟨t, k, rfl⟩ p; exact p.elim (fun q => s.avoids_sources (Ioo_subset_Ioc_self k) q) fun q => s.avoids_sinks (Ioo_subset_Ico_self k) q)

omit [T2Space M] in
lemma traceSet_cases {y} (p : y ∈ s.traceSet) :
    y ∈ s.openArc ∨ y = s.startPoint ∨ y = s.endPoint := by
  obtain ⟨t,k,rfl⟩ := p; rcases k.1.lt_or_eq with p|p ; swap
  · exact .inr (.inl (congrArg _ p.symm))
  rcases k.2.lt_or_eq with q|q; exact Or.inl ⟨t,⟨p,q⟩,rfl⟩; exact .inr (.inr (congrArg _ q))

omit [T2Space M] in
lemma trace_subset : s.traceSet ⊆ K := image_subset_iff.mpr s.stays

lemma traceSet_closed : IsClosed s.traceSet :=
  (isCompact_Icc.image_of_continuousOn s.continuousOn).isClosed

lemma traceSet_eq : s.traceSet = closure s.openArc := by
  have e : closure (Ioo s.lo s.hi) = Icc s.lo s.hi := closure_Ioo s.lt.ne
  exact le_antisymm (show s.traceSet ⊆ closure s.openArc by
    simpa [traceSet, openArc, e] using (ContinuousOn.image_closure (s := Ioo s.lo s.hi) (f := s.strand) (e.symm ▸ s.continuousOn))) (closure_minimal s.openArc_traceSet s.traceSet_closed)

omit [T2Space M] in
lemma endpoints_ne : s.startPoint ≠ s.endPoint :=
  fun e => s.lt.ne (s.inj (left_mem_Icc.mpr s.lt.le) (right_mem_Icc.mpr s.lt.le) e)

omit [T2Space M] in
lemma openArc_mem_nhds (u : ℝ) (p : u ∈ Ioo s.lo s.hi) : s.openArc ∈ 𝓝[K] (s.strand u) :=
  s.openSubarc_mem_nhds le_rfl le_rfl p

def restrict {u v} (p : s.lo ≤ u) (q : v ≤ s.hi) (i : u < v) : Arc K L R where
  strand := s.strand
  lo := u
  hi := v
  lt := i
  continuousOn := s.continuousOn.mono (Icc_subset_Icc p q)
  stays := s.stays.mono_left (Icc_subset_Icc p q)
  inj := s.inj.mono (Icc_subset_Icc p q)
  openSubarc_mem_nhds a b m := s.openSubarc_mem_nhds (le_trans p a) (le_trans b q) m
  avoids_sinks t := s.avoids_sinks (Ico_subset_Ico p q t)
  avoids_sources t := s.avoids_sources (Ioc_subset_Ioc p q t)

end Arc

/-- A family of arcs realizing a compact oriented one-manifold. -/
structure ArcCover (M : Type) [TopologicalSpace M] where
  K : Set M
  sources : Set M
  sinks : Set M
  compact : IsCompact K
  sources_subset : sources ⊆ K
  sinks_subset : sinks ⊆ K
  arcs : Set (Arc K sources sinks)
  truncate {s : Arc K sources sinks} : s ∈ arcs→∀ {u v}, ∀(i : s.lo ≤ u) (j : v ≤ s.hi) (k : u < v), s.restrict i j k ∈ arcs
  covers (x) : x ∈ K → ∃ a ∈ arcs, a.covers ∈ 𝓝[K] x
  overlap_of_same_start {a b : Arc K sources sinks} : a ∈ arcs→ b ∈ arcs → a.startPoint = b.startPoint → (a.openArc∩ b.openArc).Nonempty
  overlap_of_same_end {a b : Arc K sources sinks} : a ∈ arcs→ b ∈ arcs → a.endPoint = b.endPoint → (a.openArc∩b.openArc).Nonempty

variable [T2Space M]
namespace ArcCover

variable (ρ : ArcCover M) (V : Finset M)
-- Propagation without topology of labels.
variable {P W A : Set M}

omit [T2Space M] in
theorem subset_of_preconnected (x : M) (hx : x ∈ A) (hp : x ∈ P) (a : IsPreconnected A)
    (i : ∀ y ∈ A, y ∈ P→ P ∈ 𝓝[A] y) (h : ∀ y ∈ A, y ∉ P→ Pᶜ∈𝓝[A] y) : A ⊆ P := by
  let f (t : Set M) := interior (Aᶜ ∪ t)
  have v (t : Set M) {x} (e : t∈𝓝[A] x) : x ∈ f t := mem_interior_iff_mem_nhds.mpr (by
    obtain ⟨z, p, j⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp e
    exact mem_of_superset p fun u k=> by by_cases q : u∈A; exact .inr (j ⟨k,q⟩); exact .inl q)
  have c : A⊆ f P∪ f Pᶜ := fun x p => by by_cases y : x∈P; exact .inl (v _ (i x p y)); exact .inr (v _ (h x p y))
  intro y hy; by_contra g
  obtain ⟨x, p, j, k⟩ :=
    a (f P) (f Pᶜ) isOpen_interior isOpen_interior c ⟨x, hx, v P (i x hx hp)⟩ ⟨y, hy,
        v _ (h y hy g)⟩
  have t (Z : Set M) (h : x ∈ f Z) : x ∈ Z :=
    (show x ∈ Aᶜ ∪ Z from interior_subset h).resolve_left (fun i => i p)
  exact t _ k (t _ j)

structure Edge where
  arc : Arc ρ.K ρ.sources ρ.sinks
  isEdge : arc ∈ ρ.arcs
  first : arc.startPoint ∈ V
  last : arc.endPoint ∈ V
  avoids : Disjoint arc.openArc (V : Set M)

namespace Edge
variable {ρ V} (g d : Edge ρ V)
open Arc

private lemma openArc_subset_of_overlap (p : (g.arc.openArc∩d.arc.openArc).Nonempty) :
    g.arc.openArc ⊆ d.arc.openArc := by
  let A := g.arc.openArc
  have k : A ⊆ ρ.K := g.arc.openArc_traceSet.trans g.arc.trace_subset
  obtain ⟨x, h, i⟩ := p
  have e (x : M) (p : x ∈ A) (h : x ∈ d.arc.traceSet) : x ∈ d.arc.openArc := by
    refine (d.arc.traceSet_cases h).resolve_right ?_
    rintro (t|t); exact Set.disjoint_left.mp g.avoids p ((t ▸ d.first) : x∈ V); exact Set.disjoint_left.mp g.avoids p ((t ▸ d.last) : x∈ V)
  apply subset_of_preconnected x h i (isPreconnected_Ioo.image g.arc.strand
      (g.arc.continuousOn.mono Ioo_subset_Icc_self))
  · rintro x p ⟨y, s, rfl⟩; exact Eventually.filter_mono (nhdsWithin_mono _ k) (d.arc.openArc_mem_nhds y s)
  exact fun x p w => mem_of_superset (mem_nhdsWithin_of_mem_nhds
      (d.arc.traceSet_closed.isOpen_compl.mem_nhds (mt (e x p) w)))
    (compl_subset_compl.mpr d.arc.openArc_traceSet)

lemma traceSet_eq_of_overlap (p : (g.arc.openArc∩ d.arc.openArc).Nonempty) :
    g.arc.traceSet = d.arc.traceSet := by
  rw [traceSet_eq, traceSet_eq]; exact congrArg _ (le_antisymm (g.openArc_subset_of_overlap d p) (d.openArc_subset_of_overlap g (inter_comm _ _ ▸ p)))

lemma end_eq_of_start_eq (p : g.arc.startPoint = d.arc.startPoint) :
    g.arc.endPoint = d.arc.endPoint := by
  have h := g.traceSet_eq_of_overlap d (ρ.overlap_of_same_start g.isEdge d.isEdge p)
  refine ((d.arc.traceSet_cases (h ▸ g.arc.end_mem_traceSet)).resolve_left
      (fun q => Set.disjoint_left.mp d.avoids q g.last)).resolve_left
    (p ▸ g.arc.endpoints_ne.symm)

lemma start_eq_of_end_eq (p : g.arc.endPoint = d.arc.endPoint) :
    g.arc.startPoint = d.arc.startPoint := by
  have h := g.traceSet_eq_of_overlap d (ρ.overlap_of_same_end g.isEdge d.isEdge p)
  refine ((d.arc.traceSet_cases (h ▸ g.arc.start_mem_traceSet)).resolve_left (fun q=> Set.disjoint_left.mp d.avoids q g.first)).resolve_right
    (p ▸ g.arc.endpoints_ne)

end Edge

structure Mesh : Prop where
  sub : ↑V ⊆ ρ.K
  choose {x} : x ∈ ρ.K → ∃ a ∈ ρ.arcs, x ∈ a.covers ∧ a.startPoint ∈ V ∧ a.endPoint ∈ V

namespace Mesh
variable {ρ V} (T : Mesh ρ V)
include T
open Arc

omit [T2Space M] in
lemma left_sub : ρ.sources ⊆ (V : Set M) := by
  intro x p; obtain ⟨a, _, i, r, s⟩ := T.choose (ρ.sources_subset p);
  rcases i with i|⟨_,j⟩|⟨_,j⟩
  · exact (Set.disjoint_left.mp a.disjoint_boundary i (Or.inl p)).elim
  · exact (mem_singleton_iff.mp j) ▸ r
  · exact (mem_singleton_iff.mp j) ▸ s

omit [T2Space M] in
lemma right_sub : ρ.sinks ⊆ (V : Set M) := by
  intro x p; obtain ⟨a, _, i, r, s⟩ := T.choose (ρ.sinks_subset p);
  rcases i with i|⟨_,j⟩|⟨_,j⟩
  · exact (Set.disjoint_left.mp a.disjoint_boundary i (Or.inr p)).elim
  · exact (mem_singleton_iff.mp j) ▸ r
  · exact (mem_singleton_iff.mp j) ▸ s

omit T [T2Space M] in
lemma finite (a : Arc ρ.K ρ.sources ρ.sinks) (V : Finset M) {K : Set ℝ} (i : K ⊆ Icc a.lo a.hi) :
    (K ∩ a.strand ⁻¹' (V : Set M)).Finite :=
  Finite.of_finite_image (V.finite_toSet.subset (image_subset_iff.mpr inter_subset_right))
    (a.inj.mono (inter_subset_left.trans i))

omit [T2Space M] in
lemma source (x : M) (p : x∈↑V \ ρ.sinks) : ∃ e : Edge ρ V, e.arc.startPoint = x := by
  obtain ⟨a, k, i, r, s⟩ := T.choose (T.sub p.1)
  have v : ∃ y ∈ Ico a.lo a.hi, a.strand y = x := by
    rcases i with ⟨y,z,i⟩|⟨_,v⟩|v
    · exact ⟨y, Ioo_subset_Ico_self z, i⟩
    · exact ⟨a.lo, left_mem_Ico.mpr a.lt, (show x = a.startPoint from v).symm⟩
    exact (p.2 v.1).elim
  obtain ⟨y, u, rfl⟩ := v
  let K := Ioc y a.hi ∩ a.strand ⁻¹' (V : Set M)
  have b : K.Nonempty := ⟨a.hi, right_mem_Ioc.mpr u.2, s⟩
  have i := finite a V (Ioc_subset_Icc_self.trans (Icc_subset_Icc u.1 le_rfl)); obtain ⟨z, w, q⟩ := Set.exists_min_image _ id i b
  exact ⟨⟨a.restrict u.1 w.1.2 w.1.1, ρ.truncate k .., p.1, w.2, Set.disjoint_left.mpr (by
    rintro _ ⟨t, h, rfl⟩ n; exact h.2.not_ge (q t (show t ∈ K from ⟨⟨h.1, h.2.le.trans w.1.2⟩, n⟩)))⟩, rfl⟩

omit [T2Space M] in
lemma sink (x : M) (p : x∈↑V \ ρ.sources) : ∃ e : Edge ρ V, e.arc.endPoint = x := by
  obtain ⟨a, k, i, r, s⟩ := T.choose (T.sub p.1)
  have v : ∃ y ∈ Ioc a.lo a.hi, a.strand y = x := by
    rcases i with ⟨y,z,i⟩|v|⟨_,v⟩
    · exact ⟨y, Ioo_subset_Ioc_self z, i⟩
    · exact (p.2 v.1).elim
    exact ⟨a.hi, right_mem_Ioc.mpr a.lt, (show x = a.endPoint from v).symm⟩
  obtain ⟨y, u, rfl⟩ := v
  let K := Ico a.lo y ∩ a.strand ⁻¹' (V : Set M)
  have b : K.Nonempty := ⟨a.lo, left_mem_Ico.mpr u.1, r⟩
  have i := finite a V (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl u.2)); obtain ⟨z, w, q⟩ := Set.exists_max_image _ id i b
  exact ⟨⟨a.restrict w.1.1 u.2 w.1.2, ρ.truncate k .., w.2, p.1, Set.disjoint_left.mpr (by
    rintro _ ⟨t, h, rfl⟩ n; exact h.1.not_ge (q t (show t ∈ K from ⟨⟨w.1.1.trans h.1.le, h.2⟩, n⟩)))⟩, rfl⟩

end Mesh

omit [T2Space M] in
lemma has_mesh : ∃ V, Mesh ρ V := by
  classical
  choose a i h using ρ.covers
  obtain ⟨U, u⟩ := ρ.compact.elim_nhdsWithin_subcover' _ h
  let f (x : ρ.K) := (a x x.prop)
  let A := U.image f
  refine ⟨(A.image Arc.startPoint) ∪ (A.image Arc.endPoint), ?_⟩
  constructor
  · intro y p; rcases Finset.mem_union.mp p with i|i <;> obtain ⟨z,p,rfl⟩ := Finset.mem_image.mp i
    · exact z.trace_subset z.start_mem_traceSet
    exact z.trace_subset z.end_mem_traceSet
  intro x p; obtain ⟨j, c, t⟩ := mem_iUnion₂.mp (u p); exact ⟨f j, i j j.prop, t, Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ c))),
    Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ c)))⟩

open Classical in
lemma carries {N : Type} [AddCommGroup N] (T : Mesh ρ V)
    (w : M → N) (same : ∀ A ⊆ ρ.K, IsPreconnected A → ∀ x ∈ A, ∀ y ∈ A, w x = w y) :
    ∑ x ∈ V \ (V.finite_toSet.subset T.right_sub).toFinset, w x = ∑ x ∈
      V \ (V.finite_toSet.subset T.left_sub).toFinset, w x := by
  let L := (V.finite_toSet.subset T.left_sub).toFinset
  let R := (V.finite_toSet.subset T.right_sub).toFinset
  let U := V\R; let W := V\L
  have i {x} : x∈U ↔ x∈ ↑V \ ρ.sinks := by simp [U,R, Finset.mem_sdiff]
  have j {x} : x∈W ↔ x∈↑V \ ρ.sources := by simp [W,L,Finset.mem_sdiff]
  let e (x : M) (p : x ∈ U) := (T.source x (i.mp p)).choose
  have h (x : M) (p : x ∈ U) : (e x p).arc.startPoint = x := (T.source x (i.mp p)).choose_spec
  apply Finset.sum_bij (fun x k => (e x k).arc.endPoint)
  · intro x p; exact j.mpr ⟨(e x p).last, (e x p).arc.avoids_sources (right_mem_Ioc.mpr (e x p).arc.lt)⟩
  · intro x p y q g; exact (h x p).symm.trans (((e x p).start_eq_of_end_eq (e y q) g).trans (h y q))
  · intro y t; obtain ⟨E, rfl⟩ := T.sink y (j.mp t); let x := E.arc.startPoint
    let v : x∈U := i.mpr ⟨E.first,E.arc.avoids_sinks (left_mem_Ico.mpr E.arc.lt)⟩
    exact ⟨x, v, E.end_eq_of_start_eq (e x v) (h x v).symm |>.symm⟩
  intro x p; let g := (e x p).arc; exact same g.traceSet g.trace_subset (isPreconnected_Icc.image _ g.continuousOn) x (h x p ▸ g.start_mem_traceSet) _ g.end_mem_traceSet

omit [T2Space M] in
lemma sources_finite : ρ.sources.Finite :=
  ρ.has_mesh.choose.finite_toSet.subset ρ.has_mesh.choose_spec.left_sub

omit [T2Space M] in
lemma sinks_finite : ρ.sinks.Finite :=
  ρ.has_mesh.choose.finite_toSet.subset ρ.has_mesh.choose_spec.right_sub

/-- Conservation of colors on the meridian at each end. -/
lemma source_sum_eq_sink_sum {N : Type} [AddCommGroup N] (w : M→ N)
    (same : ∀ A ⊆ ρ.K, IsPreconnected A→∀ x ∈ A, ∀ y ∈ A, w x = w y) :
    ∑ x ∈ ρ.sources_finite.toFinset, w x = ∑ x ∈ ρ.sinks_finite.toFinset, w x := by
  classical
  obtain ⟨V, p⟩ := ρ.has_mesh
  have i : ρ.sources_finite.toFinset ⊆ V := fun x t => p.left_sub (by simpa using t)
  have j : ρ.sinks_finite.toFinset ⊆ V := fun x t => p.right_sub (by simpa using t)
  apply add_left_cancel (a:=∑ x ∈ V \ ρ.sinks_finite.toFinset, w x)
  rw [Finset.sum_sdiff j, ρ.carries V p w same, Finset.sum_sdiff i]

end ArcCover

end

end OAI.Topology.OrientedCurve
