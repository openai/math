module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import OAI.NumberTheory.Transcendence.Geo.An.Eval
public import OAI.NumberTheory.Transcendence.Geo.An.ConnectivitySpec
public import OAI.NumberTheory.Transcendence.Geo.An.GeomTest
import OAI.NumberTheory.Transcendence.Geo.An.SolDense
import OAI.NumberTheory.Transcendence.Geo.Point.ACRange
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Connectedness and density of analytification

For a locally finite type scheme over a subfield of ℂ:

* Locally constructible sets: Zariski closure and analytic closure agree.
* Over algebraically closed fields, rational points are analytically dense;
  and clopens agree between scheme and analytification, hence so does
  connectedness.

Consequently geometric connectedness of morphisms can be tested on analytic
fibers.

The key affine integral cases are in SolDense.
-/

open CategoryTheory hiding IsConnected IsPreconnected
open CategoryTheory.Limits Topology TopologicalSpace OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y S : Scheme.{0}} {k R : Type} [Field k] [CommRing R]

open Filter in
lemma gen_of_closure {A : Type*} [TopologicalSpace A] [NoetherianSpace A] [QuasiSober A]
    {W : Set A} {x : A} (hx : x ∈ closure W) :
    ∃ p : A, x ∈ closure ({p} : Set A) ∧
      closure ({p} : Set A) ⊆ closure (closure ({p} : Set A) ∩ W) := by
  obtain ⟨l,hw,hl⟩ := mem_closure_iff_ultrafilter.mp hx
  obtain ⟨Z,hz,hmin⟩ := wellFounded_lt.has_min {Z : Closeds A | (Z : Set A) ∈ l}
    ⟨⊤, univ_mem (f := (l : Filter A))⟩
  change (Z : Set A) ∈ (l : Filter A) at hz
  have sub {s} (hs : IsClosed s) (hsl : s ∈ l) : (Z : Set A) ⊆ s := by
    by_contra hh
    exact hmin ⟨_,Z.isClosed.inter hs⟩ (inter_mem hz hsl)
      ⟨Set.inter_subset_left,fun h => hh (Set.Subset.trans h Set.inter_subset_right)⟩
  have xz := Z.isClosed.mem_of_tendsto (tendsto_id'.mpr hl) hz
  have hir : IsIrreducible (Z : Set A) := by
    refine ⟨⟨_,xz⟩, isPreirreducible_iff_isClosed_union_isClosed.mpr fun u v hu hv h =>
      (Ultrafilter.union_mem_iff.mp (?_ : u ∪ v ∈ l)).imp (sub hu) (sub hv)⟩
    exact mem_of_superset hz h
  refine ⟨hir.genericPoint,?_⟩
  rw [show closure ({hir.genericPoint} : Set A) = _ from hir.isGenericPoint_genericPoint_closure,
    Z.isClosed.closure_eq]
  exact ⟨xz,sub isClosed_closure (mem_of_superset (inter_mem hz hw) subset_closure)⟩

lemma piece (π : X ⟶ Sp k) [LocallyOfFiniteType π]
    {W : Set X} {x : X} (hx : x ∈ closure W) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (f : Sp R ⟶ X),
      LocallyOfFiniteType f ∧ x ∈ Set.range f ∧ Dense (f ⁻¹' W) := by
  obtain ⟨R,_,g,_,y,rfl⟩ : ∃ (R : Type) (_ : CommRing R) (g : Sp R ⟶ X)
      (_ : IsOpenImmersion g), x ∈ Set.range g :=
    ⟨_,_, X.affineCover.f (X.affineCover.idx x),
      inferInstanceAs (IsOpenImmersion (X.affineCover.f _)), X.affineCover.covers _⟩
  have := LocallyOfFiniteType.isLocallyNoetherian (g ≫ π)
  have : IsNoetherian (Sp R) := .mk
  have hy : y ∈ closure (g ⁻¹' W) :=
    g.isOpenEmbedding.isOpenMap.preimage_closure_subset_closure_preimage hx
  obtain ⟨p,hp,hd⟩ := gen_of_closure hy
  let q : PrimeSpectrum R := p
  let j := Sp.map (Ideal.Quotient.mk q.asIdeal)
  have : IsClosedImmersion j :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have er : Set.range j = closure ({p} : Set (Sp R)) := by
    change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk q.asIdeal)) =
      closure ({q} : Set (PrimeSpectrum R))
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, PrimeSpectrum.closure_singleton]
    simp
  rw [← er] at hp hd
  obtain ⟨z,rfl⟩ := hp
  refine ⟨_,_,inferInstance,j ≫ g,inferInstance,⟨z,rfl⟩,fun z' => ?_⟩
  change z' ∈ closure (j ⁻¹' (g ⁻¹' W))
  rw [j.isClosedEmbedding.isInducing.closure_eq_preimage_closure_image,
    Set.image_preimage_eq_range_inter]
  exact hd ⟨z',rfl⟩

public lemma mem_range_an (f : X ⟶ Y) [LocallyOfFiniteType f]
    {π : Y ⟶ S} {π' : X ⟶ S} (w : f ≫ π = π') {s : S.pt ℂ} (y : π.An s) :
    y ∈ Set.range (f.an w) ↔ y.val.support ∈ Set.range f := by
  constructor
  · rintro ⟨x,rfl⟩
    rw [support_an]
    exact ⟨_,rfl⟩
  · intro h
    obtain ⟨x,e⟩ := (f.ac_mem_range y.val).mpr h
    refine ⟨⟨x,?_⟩,Subtype.ext e⟩
    rw [← w, Scheme.pt.pt_comp, e, y.property]

lemma pi_repr (π : Sp R ⟶ Sp k) [LocallyOfFiniteType π] :
    ∃ (_ : Algebra k R) (_ : Algebra.FiniteType k R),
      π = Sp.map (algebraMap k R) := by
  obtain ⟨g,rfl⟩ := Spec.map_surjective π
  let : Algebra k R := g.hom.toAlgebra
  exact ⟨this, RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := g)).mp ‹_›), rfl⟩

lemma affine_open [IsDomain R] (π : Sp R ⟶ Sp k) [LocallyOfFiniteType π]
    (s : (Sp k).pt ℂ) {U : Set (Sp R)} (hu : IsOpen U) (hne : U.Nonempty) :
    Dense {x : π.An s | x.val.support ∈ U} := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨_,⟨a,rfl⟩,hpa,hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (a := (p : PrimeSpectrum R)) hp hu
  have ha : a ≠ 0 := by
    rintro rfl
    exact hpa (Ideal.zero_mem _)
  obtain ⟨_,_,rfl⟩ := pi_repr π
  obtain ⟨σ,rfl⟩ : ∃ σ, Sp.pt σ = s := ⟨_,Sp.pt_toRingHom s⟩
  let e := Sol.ptHomeo σ R
  refine (e.surjective.denseRange.dense_image e.continuous
    (Sol.dense_nonvanishing σ ha)).mono ?_
  rintro _ ⟨z,hz,rfl⟩
  apply hsub
  show (Sol.ptHomeo σ R z).val.support ∈ PrimeSpectrum.basicOpen a
  rw [Sp.complex_support_mem, Sol.ptHomeo_apply_val, Sol.toRingHom_pt]
  exact hz

variable (π : X ⟶ Sp k) [LocallyOfFiniteType π] (s : (Sp k).pt ℂ)

lemma closure_support_aux {U : Set X}
    (h : ∀ {R : Type} [CommRing R] [IsDomain R] (f : Sp R ⟶ X),
      Dense (f ⁻¹' U) → ∃ V, IsOpen V ∧ V.Nonempty ∧ V ⊆ f ⁻¹' U) :
    closure {x : π.An s | x.val.support ∈ U} = {x | x.val.support ∈ closure U} := by
  refine Set.Subset.antisymm (closure_minimal (fun x hx => subset_closure hx)
    (isClosed_closure.preimage (π.anSupport s).continuous)) ?_
  intro x hx
  obtain ⟨R,_,_,f,_,hx',hd⟩ := piece π (show x.val.support ∈ closure U from hx)
  obtain ⟨y,rfl⟩ := (f.mem_range_an rfl x).mpr hx'
  obtain ⟨V,hv,hne,hsub⟩ := h f hd
  refine closure_mono ?_ (mem_closure_image (f.continuous_an rfl).continuousAt
    (affine_open (f ≫ π) s hv hne y))
  rintro _ ⟨z,hz,rfl⟩
  exact hsub hz

lemma lc_open {A : Type*} [TopologicalSpace A] {U : Set A}
    (h : IsLocallyClosed U) (hd : Dense U) : IsOpen U := by
  obtain ⟨V,Z,hv,hz,rfl⟩ := h
  have he : Z = Set.univ := hz.closure_eq.symm.trans
    (hd.mono Set.inter_subset_right).closure_eq
  rwa [he,Set.inter_univ]


public lemma closure_anSupport_locallyClosed {U : Set X} (hu : IsLocallyClosed U) :
    closure {x : π.An s | x.val.support ∈ U} = {x | x.val.support ∈ closure U} := by
  refine closure_support_aux π s ?_
  intro R _ _ f hd
  have ho := lc_open (hu.preimage f.continuous) hd
  exact ⟨_,ho,hd.nonempty,Set.Subset.rfl⟩

public lemma _root_.Topology.IsLocallyConstructible.exists_locallyClosed_cell
    {A : Type*} [TopologicalSpace A] {U : Set A} (h : IsLocallyConstructible U) (x : A) :
    ∃ V, IsLocallyClosed V ∧ x ∈ V ∧ ∀ y ∈ V, (y ∈ U ↔ x ∈ U) := by
  obtain ⟨W,hx,ho,hw⟩ := h x
  obtain ⟨V,hv,hx',hh⟩ := hw.exists_locallyClosed_cell ⟨x,mem_of_mem_nhds hx⟩
  have he := ho.isOpenEmbedding_subtypeVal
  refine ⟨_,hv.image he.isInducing he.isOpen_range.isLocallyClosed,⟨_,hx',rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hh y hy

public lemma closure_anSupport_locallyConstructible {U : Set X} (hu : IsLocallyConstructible U) :
    closure {x : π.An s | x.val.support ∈ U} = {x | x.val.support ∈ closure U} := by
  refine closure_support_aux π s ?_
  intro R _ _ f hd
  obtain ⟨V,hv,hx,h⟩ := hu.exists_locallyClosed_cell (f (genericPoint (Sp R)))
  change genericPoint (Sp R) ∈ f ⁻¹' V at hx
  have hvd : Dense (f ⁻¹' V) := fun y =>
    closure_mono (Set.singleton_subset_iff.mpr hx) (genericPoint_specializes y).mem_closure
  have ho := lc_open (hv.preimage f.continuous) hvd
  obtain ⟨z,hz,hz'⟩ := dense_iff_inter_open.mp hd _ ho hvd.nonempty
  exact ⟨_,ho,hvd.nonempty,fun y hy => (h _ hy).mpr ((h _ hz).mp hz')⟩

public lemma dense_anSupport_open {U : Set X} (hu : IsOpen U) (hd : Dense U) :
    Dense {x : π.An s | x.val.support ∈ U} := by
  rw [dense_iff_closure_eq, π.closure_anSupport_locallyClosed s hu.isLocallyClosed, hd.closure_eq]
  rfl

public lemma closure_range_an (f : Y ⟶ X) [LocallyOfFiniteType f] [QuasiCompact f]
    {π : X ⟶ Sp k} [LocallyOfFiniteType π]
    {π' : Y ⟶ Sp k} (w : f ≫ π = π') :
    closure (Set.range (f.an w)) = {x : π.An s | x.val.support ∈ closure (Set.range f)} := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr ‹_›
  rw [← π.closure_anSupport_locallyConstructible s
      (by rw [← Set.image_univ]; exact f.isLocallyConstructible_image .univ)]
  exact congrArg closure (Set.ext (f.mem_range_an w))

public lemma denseRange_an
    (f : Y ⟶ X) [LocallyOfFiniteType f] [QuasiCompact f] (hd : DenseRange f)
    {ρ : X ⟶ Sp k} [LocallyOfFiniteType ρ]
    {π' : Y ⟶ Sp k} (w : f ≫ ρ = π') :
    DenseRange (f.an (s := s) w) := by
  rw [denseRange_iff_closure_range, f.closure_range_an, hd.closure_range]
  rfl

section Rat

variable [IsAlgClosed k]

lemma affine_rat [IsDomain R] (ρ : Sp R ⟶ Sp k) [LocallyOfFiniteType ρ] :
    Dense {x : ρ.An s | ∃ y : ρ.fiberPt (Sp.pt (.id k)), y.val.map s.toRingHom = x.val} := by
  obtain ⟨_,_,rfl⟩ := pi_repr ρ
  obtain ⟨σ,rfl⟩ : ∃ σ, Sp.pt σ = s := ⟨_,Sp.pt_toRingHom s⟩
  let e := Sol.ptHomeo σ R
  refine (e.surjective.denseRange.dense_image e.continuous
    (Sol.dense_base_sol σ)).mono ?_
  rintro _ ⟨z,⟨y,h⟩,rfl⟩
  refine ⟨⟨y.pt,y.pt_over⟩,?_⟩
  rw [Sp.toRingHom_pt, Sol.ptHomeo_apply_val]
  change y.pt.map _ = _
  unfold Sol.pt
  rw [Sp.pt_map]
  exact congrArg Sp.pt (RingHom.ext (fun r => (h r).symm))

public lemma dense_rat_an :
    Dense {x : π.An s | ∃ y : π.fiberPt (Sp.pt (.id k)), y.val.map s.toRingHom = x.val} := by
  intro x
  obtain ⟨R,_,_,f,_,hx,-⟩ := piece π
    (subset_closure (Set.mem_univ x.val.support))
  obtain ⟨y,rfl⟩ := (f.mem_range_an rfl x).mpr hx
  refine closure_mono ?_ (mem_closure_image (f.continuous_an rfl).continuousAt
    (affine_rat s (f ≫ π) y))
  rintro _ ⟨z,⟨a,ha⟩,rfl⟩
  refine ⟨⟨f.pt a.val, by simpa using a.property⟩,?_⟩
  change (f.pt a.val).map _ = f.pt z.val
  rw [← Scheme.pt.pt_map,ha]

end Rat

section Bridge

variable (aff : ∀ (R : Type) [CommRing R] [IsDomain R]
    (ρ : Sp R ⟶ Sp k) [LocallyOfFiniteType ρ], PreconnectedSpace (ρ.An s))

include aff

lemma clopen_subset {U : Set (π.An s)} (hu : IsClopen U) :
    π.anSupport s ⁻¹' closure (π.anSupport s '' U) ⊆ U := by
  intro x hx
  obtain ⟨R,_,_,f,_,hx',hd⟩ := piece π (show x.val.support ∈ closure (π.anSupport s '' U) from hx)
  obtain ⟨p,z,hz,he⟩ := hd.nonempty
  have := aff R (f ≫ π)
  have hr : z ∈ Set.range (f.an (π' := π) rfl) := (f.mem_range_an rfl _).mpr ⟨p,he.symm⟩
  exact (isPreconnected_range (f.continuous_an rfl)).subset_isClopen hu
    ⟨z,hr,hz⟩ ((f.mem_range_an rfl _).mpr hx')

omit aff in
public lemma denseRange_anSupport : DenseRange (π.anSupport s) :=
  π.denseRange_geom s

lemma clopen_lift {U : Set (π.An s)} (hu : IsClopen U) :
    ∃ V, IsClopen V ∧ π.anSupport s ⁻¹' V = U := by
  refine ⟨_, ⟨isClosed_closure,?_⟩, Set.Subset.antisymm (π.clopen_subset s aff hu)
    (fun x hx => subset_closure (Set.mem_image_of_mem _ hx))⟩
  let V := closure (π.anSupport s '' U)
  let W := closure (π.anSupport s '' Uᶜ)
  have eu : V ∪ W = Set.univ := by
    unfold V W
    rw [← closure_union, ← Set.image_union, Set.union_compl_self, Set.image_univ,
      (π.denseRange_anSupport s).closure_range]
  have ed : ¬ (V ∩ W).Nonempty := by
    intro he
    obtain ⟨p,hv,hw⟩ := π.exists_geom_of_locallyClosed s he
      (isClosed_closure.inter isClosed_closure).isLocallyClosed
    exact π.clopen_subset s aff hu.compl (a := p) hw (π.clopen_subset s aff hu hv)
  have e : V = Wᶜ :=
    Set.Subset.antisymm (fun x hv hw => ed ⟨x,hv,hw⟩)
      (fun x hw => (show x ∈ V ∨ x ∈ W from (Set.ext_iff.mp eu x).mpr trivial).resolve_right hw)
  rw [show closure (π.anSupport s '' U) = _ from e]
  exact isClosed_closure.isOpen_compl

lemma bridge_preconn :
    PreconnectedSpace (π.An s) ↔ PreconnectedSpace X := by
  refine ⟨fun _ => (π.denseRange_anSupport s).preconnectedSpace
    (π.anSupport s).continuous,fun hx => preconnectedSpace_iff_clopen.mpr fun U hu => ?_⟩
  obtain ⟨V,hv,rfl⟩ := π.clopen_lift s aff hu
  rcases preconnectedSpace_iff_clopen.mp hx V hv with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

lemma bridge_conn :
    ConnectedSpace (π.An s) ↔ ConnectedSpace X := by
  have iff (A : Type) [TopologicalSpace A] :
      ConnectedSpace A ↔ PreconnectedSpace A ∧ Nonempty A :=
    ⟨fun _ => ⟨inferInstance,inferInstance⟩,fun ⟨_,h⟩ => .mk h⟩
  rw [iff, iff X,
    π.bridge_preconn s aff, (π.denseRange_anSupport s).nonempty_iff]

end Bridge

lemma affine_C [IsDomain R] (f : Sp R ⟶ Sp ℂ) [LocallyOfFiniteType f] :
    PreconnectedSpace (f.An (Sp.pt (.id ℂ))) := by
  obtain ⟨_,_,rfl⟩ := pi_repr f
  have := Sol.preconnected_sol (A := R)
  let e := Sol.ptHomeo (RingHom.id ℂ) R
  exact e.surjective.denseRange.preconnectedSpace e.continuous

public lemma connected_an_fiber (f : X ⟶ S) [LocallyOfFiniteType f] (b : S.pt ℂ) :
    ConnectedSpace (f.An b) ↔ ConnectedSpace ↥(pullback f b.hom) := by
  have hb : b.hom.pt (Sp.pt (.id ℂ)) = b := by
    apply Scheme.pt.ext
    change Sp.map _ ≫ _ = _
    rw [Sp.map_id, Category.id_comp]
  let e := (IsPullback.of_hasPullback f b.hom).anHomeomorph hb
  rw [← e.connectedSpace_iff]
  exact bridge_conn _ _ fun _ _ _ g _ => affine_C g

public lemma connected_an (f : X ⟶ S) [LocallyOfFiniteType f] [GeometricallyConnected f]
    (b : S.pt ℂ) : ConnectedSpace (f.An b) :=
  (f.connected_an_fiber b).mpr
    (GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback f b.hom))

public lemma geometricallyConnected_iff_an (f : Y ⟶ X)
    [LocallyOfFiniteType f] [QuasiCompact f] :
    GeometricallyConnected f ↔ ∀ p : π.An s, ConnectedSpace (f.An p.val) :=
  ⟨fun _ p => f.connected_an p.val, fun h =>
    geometricallyConnected_test π s f fun p => (f.connected_an_fiber p.val).mp (h p)⟩

variable [IsAlgClosed k]

lemma affine_conn [IsDomain R] (f : Sp R ⟶ Sp k) [LocallyOfFiniteType f] :
    PreconnectedSpace (f.An s) := by
  have := f.geometricallyConnected_iff_of_algClosed.mpr (by infer_instance)
  have := f.connected_an s
  exact inferInstance

public lemma preconnected_an_iff :
    PreconnectedSpace (π.An s) ↔ PreconnectedSpace X :=
  π.bridge_preconn s fun _ _ _ f _ => affine_conn s f

public lemma connected_an_iff :
    ConnectedSpace (π.An s) ↔ ConnectedSpace X :=
  π.bridge_conn s fun _ _ _ f _ => affine_conn s f

public lemma clopen_of_an {U : Set (π.An s)} (hu : IsClopen U) :
    ∃ V, IsClopen V ∧ π.anSupport s ⁻¹' V = U :=
  π.clopen_lift s (fun _ _ _ f _ => affine_conn s f) hu

end AlgebraicGeometry.Scheme.Hom

public section

namespace AlgebraicGeometry.SFT

variable {S : Scheme.{0}}

lemma connected_complex_pt (X : SFT S) [GeometricallyConnected X.π] (b : S.pt ℂ) :
    ConnectedSpace (X.pt b) := X.π.connected_an b

variable {k : Type} [Field k] (X : SchFT k) (s : (Sp k).pt ℂ)

lemma dense_complex_pt_open {U : Set X.X} (hu : IsOpen U) (hd : Dense U) :
    Dense {x : X.pt s | x.val.support ∈ U} :=
  X.π.dense_anSupport_open s hu hd

lemma Hom.denseRange_complex_pt {Y Z : SchFT k} (f : Y ⟶ Z) (hd : DenseRange f.hom) :
    DenseRange (f.pt : Y.pt s → Z.pt s) :=
  f.hom.denseRange_an s hd f.over

variable [IsAlgClosed k]

lemma preconnected_complex_pt_iff :
    PreconnectedSpace (X.pt s) ↔ PreconnectedSpace X.X := X.π.preconnected_an_iff s

lemma connected_complex_pt_iff :
    ConnectedSpace (X.pt s) ↔ ConnectedSpace X.X := X.π.connected_an_iff s

lemma denseRange_ratMap : DenseRange (X.ratMap s) := by
  apply (X.π.dense_rat_an s).mono
  rintro _ ⟨y,hy⟩
  exact ⟨y,Subtype.ext hy⟩

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.Analytic

theorem Connectivity.assemblyStep : Connectivity where
  connected X _ s := X.connected_complex_pt s
  preconn_iff X s := X.preconnected_complex_pt_iff s
  conn_iff X s := X.connected_complex_pt_iff s
  dense_rat X s := X.denseRange_ratMap s

end OAI.NumberTheory.Transcendence.Analytic
