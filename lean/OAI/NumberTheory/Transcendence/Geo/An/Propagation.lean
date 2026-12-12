module

public import OAI.NumberTheory.Transcendence.Geo.An.GeometrySpec
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity

/-!
# Propagation of connectedness

Smooth proper families: connectedness of analytic fibers is locally constant
on the base. No assumptions on the base (even manifold assumptions).
-/

open Filter Topology

namespace OAI.NumberTheory.Transcendence.Analytic

section Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f : X → Y} (hp : IsProperMap f) (ho : IsOpenMap f)
  (hs : IsSeparatedMap f)

include hp

lemma stays {s : Set X} (h : IsOpen s) {y : Y} (hy : f ⁻¹' {y} ⊆ s) :
    ∀ᶠ z in 𝓝 y, f ⁻¹' {z} ⊆ s := by
  filter_upwards [(hp.isClosedMap _ h.isClosed_compl).isOpen_compl.mem_nhds
    (show y ∉ f '' sᶜ from fun ⟨_,hx,e⟩ => hx (hy e))] with z hz x hx
  exact by_contradiction fun hx' => hz ⟨x,hx',hx⟩

include ho

lemma open_finite {ι : Type*} [Finite ι] {y : Y} (hy : IsPreconnected (f ⁻¹' {y}))
    (U : ι → Set X) (hu : ∀ i, IsOpen (U i))
    (hc : ∀ i z, IsPreconnected (f ⁻¹' {z} ∩ U i))
    (hne : ∀ i, (f ⁻¹' {y} ∩ U i).Nonempty)
    (hcov : f ⁻¹' {y} ⊆ ⋃ i, U i) :
    ∀ᶠ z in 𝓝 y, IsPreconnected (f ⁻¹' {z}) := by
  let V (i : ι) : Set ↥(f ⁻¹' {y}) := Subtype.val ⁻¹' U i
  have hpc : IsPreconnected (⋃ i, V i) := by
    have := isPreconnected_iff_preconnectedSpace.mp hy
    unfold V
    rw [← Set.preimage_iUnion, Set.eq_univ_of_forall (s := (Subtype.val : ↥(f ⁻¹' {y}) → X) ⁻¹' ⋃ i, U i)
       (fun x => hcov x.property)]
    exact isPreconnected_univ
  have hn (i) : (V i).Nonempty := by
    obtain ⟨x,hx,hu'⟩ := hne i
    exact ⟨⟨_,hx⟩,hu'⟩
  have ev : ∀ᶠ z in 𝓝 y, ∀ i j, (V i ∩ V j).Nonempty → z ∈ f '' (U i ∩ U j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    rw [eventually_all]
    rintro ⟨x,hx,hx'⟩
    exact (ho _ ((hu i).inter (hu j))).mem_nhds ⟨x,⟨hx,hx'⟩,x.property⟩
  filter_upwards [ev, stays hp (isOpen_iUnion hu) hcov] with z hz hz'
  rw [← Set.inter_eq_self_of_subset_left hz', Set.inter_iUnion]
  refine IsPreconnected.iUnion_of_reflTransGen (fun i => hc i z) (fun i j => ?_)
  refine Relation.ReflTransGen.mono ?_ i j (hpc.transGen_of_iUnion
    (fun i => (hu i).preimage continuous_subtype_val) i j (hn i) (hn j)).to_reflTransGen
  intro a b hab
  obtain ⟨x,⟨ha,hb⟩,hx⟩ := hz a b hab
  exact ⟨x,⟨hx,ha⟩,hx,hb⟩

public lemma isOpen_preconnected_fibers
    (h : ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ y, IsPreconnected (f ⁻¹' {y} ∩ U)) :
    IsOpen {y | IsPreconnected (f ⁻¹' {y})} := by
  choose U hu hx hc using h
  refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
  obtain ⟨t,ht⟩ := (hp.isCompact_preimage isCompact_singleton).elim_finite_subcover
    (fun x : f ⁻¹' {y} => U x) (fun x => hu _) (fun x hxy => Set.mem_iUnion.mpr ⟨⟨x,hxy⟩,hx _⟩)
  refine open_finite hp ho hy (fun x : t => U x.val) (fun _ => hu _) (fun _ => hc _)
    (fun x => ⟨_,x.val.property,hx _⟩) ?_
  simpa [Set.iUnion_subtype] using ht

include hs

public lemma isClosed_preconnected_fibers :
    IsClosed {y | IsPreconnected (f ⁻¹' {y})} := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_mem_nhds.mpr fun y (hy : ¬ IsPreconnected (f ⁻¹' {y})) => ?_
  let T := f ⁻¹' {y}
  rw [isPreconnected_closed_iff] at hy
  push Not at hy
  obtain ⟨A,B,ha,hb,hcov,⟨a,hay,hA⟩,⟨b,hby,hB⟩,hdis⟩ := hy
  let W := {p : X × X | p.1 ≠ p.2}
  have hsep : (T ∩ A) ×ˢ (T ∩ B) ⊆ interior W := by
    rintro ⟨x,z⟩ ⟨⟨hx,hxa⟩,⟨hz,hzb⟩⟩
    change f x = y at hx
    change f z = y at hz
    have hne : x ≠ z := by
      rintro rfl
      exact (Set.not_nonempty_iff_eq_empty.mpr hdis) ⟨x,hx,hxa,hzb⟩
    obtain ⟨U,V,hu,hv,hxu,hzv,hd⟩ := hs x z (hx.trans hz.symm) hne
    refine interior_maximal ?_ (hu.prod hv) ⟨hxu,hzv⟩
    rintro ⟨p,q⟩ ⟨hpu,hqv⟩ (e : p = q)
    subst q
    exact Set.disjoint_left.mp hd hpu hqv
  have ht : IsCompact T := hp.isCompact_preimage isCompact_singleton
  obtain ⟨U,V,hu,hv,hau,hbv,hd⟩ := generalized_tube_lemma
    (ht.inter_right ha) (ht.inter_right hb) isOpen_interior hsep
  have hc : T ⊆ U ∪ V := fun _ hx => (hcov hx).imp (fun h => hau ⟨hx,h⟩) (fun h => hbv ⟨hx,h⟩)
  filter_upwards [stays hp (hu.union hv) hc,
    (ho _ hu).eventually_mem ⟨a,hau ⟨hay,hA⟩,hay⟩,
    (ho _ hv).eventually_mem ⟨b,hbv ⟨hby,hB⟩,hby⟩]
  rintro z hz ⟨p,hp',hpz⟩ ⟨q,hq,hqz⟩ (h : IsPreconnected _)
  obtain ⟨x,-,hxu,hxv⟩ := h U V hu hv hz ⟨p,hpz,hp'⟩ ⟨q,hqz,hq⟩
  exact interior_subset (hd (a := (x,x)) ⟨hxu,hxv⟩) rfl

public lemma isClopen_connected_fibers
    (h : ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ y, IsPreconnected (f ⁻¹' {y} ∩ U)) :
    IsClopen {y | ConnectedSpace ↥(f ⁻¹' {y})} := by
  have h1 : IsClopen {y | IsPreconnected (f ⁻¹' {y})} :=
    ⟨isClosed_preconnected_fibers hp ho hs,isOpen_preconnected_fibers hp ho h⟩
  have h2 : IsClopen (Set.range f) := ⟨hp.isClosedMap.isClosed_range,ho.isOpen_range⟩
  convert! h2.inter h1 using 1
  ext y
  exact isConnected_iff_connectedSpace.symm

end Topology

open AlgebraicGeometry
open CategoryTheory hiding IsPreconnected IsConnected

public theorem _root_.AlgebraicGeometry.Scheme.Hom.isClopen_connected_an
    {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] [IsProper f] :
    IsClopen {y | ConnectedSpace (f.An y)} := by
  refine isClopen_connected_fibers f.isProperMap_pt f.isOpenMap_pt f.isSeparatedMap_pt (fun x => ?_)
  obtain ⟨e,hx,he⟩ := Scheme.Hom.SmoothAt.exists_ptChart (x := x) (f.smoothAt _)
  obtain ⟨U,V,hu,hv,hxu,hxv,hsub⟩ := isOpen_prod_iff.mp e.open_target
    (e x).1 (e x).2 (e.map_source hx)
  obtain ⟨r,hr,hrv⟩ := Metric.isOpen_iff.mp hv _ hxv
  let B := Metric.ball (e x).2 r
  have hb : U ×ˢ B ⊆ e.target := (Set.prod_mono_right hrv).trans hsub
  have hi (p) (hp : p ∈ U ×ˢ B) : f.pt (e.symm p) = p.1 := by rw [← he, e.right_inv (hb hp)]
  refine ⟨e.symm '' (U ×ˢ B), e.symm.isOpen_image_of_subset_source
    (hu.prod Metric.isOpen_ball) hb, ⟨e x,⟨hxu,Metric.mem_ball_self hr⟩,e.left_inv hx⟩,fun y => ?_⟩
  have hy : IsPreconnected (({y} ∩ U) ×ˢ B) :=
    (Set.subsingleton_singleton.anti Set.inter_subset_left).isPreconnected.prod (convex_ball _ _).isPreconnected
  convert! hy.image e.symm (e.symm.continuousOn.mono (fun _ hp => hb ⟨hp.1.2,hp.2⟩)) using 1
  ext
  constructor
  · rintro ⟨hz,p,hp,rfl⟩
    exact ⟨p, ⟨⟨(hi p hp).symm.trans hz,hp.1⟩,hp.2⟩, rfl⟩
  · rintro ⟨p,⟨⟨hy',hu'⟩,hb'⟩,rfl⟩
    exact ⟨(hi p ⟨hu',hb'⟩).trans hy', p, ⟨hu',hb'⟩, rfl⟩

public theorem PropagateConnected.assemblyStep : PropagateConnected where
  iff f _ _ _ _ _ s hs x y := by
    have h := f.isClopen_connected_an.preimage hs
    exact ⟨fun hx => isPreconnected_univ.subset_isClopen h ⟨x,trivial,hx⟩ (Set.mem_univ y),
      fun hy => isPreconnected_univ.subset_isClopen h ⟨y,trivial,hy⟩ (Set.mem_univ x)⟩

public theorem GeometricConn.assemblyStep : GeometricConn where
  connected X π _ s h := (π.geometricallyConnected_iff_an s X.π).mpr h

end OAI.NumberTheory.Transcendence.Analytic
