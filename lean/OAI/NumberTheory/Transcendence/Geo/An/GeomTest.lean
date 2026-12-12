module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
import Mathlib.AlgebraicGeometry.Noetherian
import OAI.NumberTheory.Transcendence.Geo.Limit.Spectral

/-!
# Testing geometric connectedness

For a finite type family over a locally finite type scheme over a field, geometric
connectedness is detected on fibers valued in a single algebraically closed field.

Over a finite-type test base, connectedness of such fibers implies connectedness
of all topological fibers by constructibility. Then use approximation.
-/

open CategoryTheory hiding IsConnected
open CategoryTheory.Limits OAI.NumberTheory.Transcendence.Spread
open Topology

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {k K : Type u} [Field k] [Field K] [IsAlgClosed K]
  {X Y S T : Scheme.{u}}

public lemma _root_.Topology.IsConstructible.exists_locallyClosed_cell
    {A : Type*} [TopologicalSpace A] {s : Set A} (hs : IsConstructible s) (x : A) :
    ∃ V, IsLocallyClosed V ∧ x ∈ V ∧ ∀ y ∈ V, (y ∈ s ↔ x ∈ s) := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    by_cases h : x ∈ U
    · exact ⟨U,hU.isLocallyClosed,h,fun _ hy => iff_of_true hy h⟩
    · exact ⟨Uᶜ,hU.isClosed_compl.isLocallyClosed,h,fun _ hy => iff_of_false hy h⟩
  | union s _ t _ hs ht =>
    obtain ⟨U,hu,hx,h⟩ := hs
    obtain ⟨V,hv,hx',h'⟩ := ht
    exact ⟨_,hu.inter hv,⟨hx,hx'⟩,fun y hy => or_congr (h y hy.1) (h' y hy.2)⟩
  | compl s _ hs =>
    obtain ⟨U,hu,hx,h⟩ := hs
    exact ⟨_,hu,hx,fun y hy => not_congr (h y hy)⟩

public lemma exists_geom_of_constructible (π : X ⟶ Sp k) [LocallyOfFiniteType π]
    (i : (Sp k).pt K) {U : Set X} (hc : IsConstructible U) (hne : U.Nonempty) :
    ∃ p : π.fiberPt i, p.val.support ∈ U := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨_,hV,hxV,h⟩ := hc.exists_locallyClosed_cell x
  obtain ⟨p,hp⟩ := π.exists_geom_of_locallyClosed i ⟨_,hxV⟩ hV
  exact ⟨p,(h _ hp).mpr hx⟩

open TopologicalSpace

lemma fibers_test (f : X ⟶ T) [LocallyOfFiniteType f] [QuasiCompact f] [CompactSpace T]
    (π : T ⟶ Sp k) [LocallyOfFiniteType π] (i : (Sp k).pt K)
    (h : ∀ p : π.fiberPt i, IsConnected (f ⁻¹' {p.val.support})) (t : T) :
    IsConnected (f ⁻¹' {t}) := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian T := .mk
  have : IsNoetherian X := .mk
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr ‹_›
  constructor
  · by_contra hne
    obtain ⟨p,hp⟩ := π.exists_geom_of_constructible i (f.isConstructible_image .univ).compl
      ⟨t,fun ⟨x,_,he⟩ => hne ⟨x,he⟩⟩
    obtain ⟨x,hx⟩ := (h p).nonempty
    exact hp ⟨x,trivial,hx⟩
  intro U V hu hv hc hne hne'
  have hu' := (NoetherianSpace.isCompact _).isConstructible hu
  have hv' := (NoetherianSpace.isCompact _).isConstructible hv
  have hb := (((f.isConstructible_image hu').inter (f.isConstructible_image hv')).sdiff
    (f.isConstructible_image (hu'.union hv').compl)).sdiff
    (f.isConstructible_image (hu'.inter hv'))
  obtain ⟨x,hx,hxu⟩ := hne
  obtain ⟨y,hy,hyv⟩ := hne'
  by_contra hz
  obtain ⟨p,⟨⟨⟨x',hxu',hx'⟩,⟨y',hyv',hy'⟩⟩,hcov⟩,hdis⟩ :=
    π.exists_geom_of_constructible i hb
      ⟨t,⟨⟨⟨x,hxu,hx⟩,⟨y,hyv,hy⟩⟩,fun ⟨z,hz',he⟩ => hz' (hc he)⟩,
       fun ⟨z,hz',he⟩ => hz ⟨z,he,hz'⟩⟩
  obtain ⟨z,hz',hh⟩ := (h p).isPreconnected U V hu hv
    (fun z he => by_contradiction fun hz'' => hcov ⟨z,hz'',he⟩)
    ⟨x',hx',hxu'⟩ ⟨y',hy',hyv'⟩
  exact hdis ⟨z,hh,hz'⟩

open Filter
variable {I : Type u} [Preorder I] [OrderTop I] [Stages I]

lemma connTower {A B : Tower I} [A.Good] [NoetherianSpace (A.obj ⊤)]
    {f : ∀ j, A.obj j ⟶ B.obj j} (hf : A.Cartesian B f)
    (h : ∃ᶠ j in stages I, ∀ t : B.obj j, IsConnected (f j ⁻¹' {t}))
    (t : B.obj ⊤) : IsConnected (f ⊤ ⁻¹' {t}) := by
  have h' : ∃ᶠ j in stages I, IsConnected (A.map (show j ≤ ⊤ from le_top) '' (f ⊤ ⁻¹' {t})) := by
    refine h.mono fun j hj => ?_
    rw [image_preimage_eq_of_isPullback (hf le_top).flip,Set.image_singleton]
    exact hj _
  constructor
  · obtain ⟨j,hj⟩ := h'.exists
    exact Set.image_nonempty.mp hj.nonempty
  intro U V hu hv
  obtain ⟨j,hj,⟨U',-,eu⟩,⟨V',-,ev⟩⟩ :=
    (h'.and_eventually ((A.descends_open ⟨U,hu⟩ (NoetherianSpace.isCompact _)).and
      (A.descends_open ⟨V,hv⟩ (NoetherianSpace.isCompact _)))).exists
  obtain rfl : (A.map le_top ⁻¹' (U' : Set (A.obj j))) = U := congrArg Opens.carrier eu
  obtain rfl : (A.map le_top ⁻¹' (V' : Set (A.obj j))) = V := congrArg Opens.carrier ev
  rintro hcov ⟨x,hx,hxu⟩ ⟨y,hy,hyv⟩
  obtain ⟨-,⟨z,hz,rfl⟩,he⟩ := hj.isPreconnected _ _ U'.isOpen V'.isOpen
    (Set.image_subset_iff.mpr hcov) ⟨_,⟨x,hx,rfl⟩,hxu⟩ ⟨_,⟨y,hy,rfl⟩,hyv⟩
  exact ⟨z,hz,he⟩

variable (π : S ⟶ Sp k) [LocallyOfFiniteType π] (i : (Sp k).pt K)
    (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f]
    (h : ∀ p : π.fiberPt i, ConnectedSpace ↥(pullback f p.val.hom))

include h

set_option backward.isDefEq.respectTransparency false in
lemma base_fibers_test [CompactSpace T] (g : T ⟶ S) [LocallyOfFiniteType g] (t : T) :
    IsConnected (pullback.snd f g ⁻¹' {t}) := by
  refine fibers_test _ (g ≫ π) i (fun p => ?_) t
  have hp : π.pt (g.pt p.val) = i := by simpa using p.property
  have sq := (IsPullback.of_hasPullback (pullback.snd f g) p.val.hom).paste_horiz
    (.of_hasPullback f g)
  have : ConnectedSpace ↥(pullback (pullback.snd f g) p.val.hom) :=
    sq.isoPullback.hom.homeomorph.connectedSpace_iff.mpr (h ⟨_,hp⟩)
  have hr : Set.range p.val.hom = {p.val.support} := by
    unfold Scheme.pt.support
    rw [← Set.image_univ, ← Set.image_singleton]
    congr
    exact (Set.eq_univ_of_forall (fun _ => Subsingleton.elim ..)).symm
  rw [← hr, ← Pullback.range_fst]
  exact isConnected_range (continuous _)


lemma approx_fibers_test (B : Tower I) [B.Good] [IsLocallyNoetherian (B.obj ⊤)]
    (g : ∀ j, B.obj j ⟶ S) (hg : B.Natural (Tower.const I S) g)
    (hlt : ∃ᶠ j in stages I, LocallyOfFiniteType (g j)) (t : B.obj ⊤) :
    IsConnected (pullback.snd f (g ⊤) ⁻¹' {t}) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  let A := Tower.pb (Tower.cartesian_const f).natural hg
  let f' : ∀ j, A.obj j ⟶ B.obj j := fun j => pullback.snd f (g j)
  have hf : A.Cartesian B f' := Tower.Cartesian.pb_snd hg (Tower.cartesian_const f)
  have : A.Good := hf.good_of_qcqs
    (fun j => inferInstanceAs (QuasiCompact (pullback.snd f (g j))))
    (fun j => inferInstanceAs (QuasiSeparated (pullback.snd f (g j))))
  have : IsLocallyNoetherian (A.obj ⊤) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f (g ⊤))
  have : IsNoetherian (A.obj ⊤) := .mk
  refine connTower hf ?_ t
  refine hlt.mono fun j hj => ?_
  exact base_fibers_test π i f h (g j)

set_option backward.isDefEq.respectTransparency false in
lemma approx_point {R L : Type u} [CommRing R] [Field L] [Algebra R L]
    (a : Sp R ⟶ S) [LocallyOfFiniteType a] :
    ConnectedSpace ↥(pullback f (Sp.map (algebraMap R L) ≫ a)) := by
  classical
  let A := RingTower.fg R L
  let B := A.spec
  have : IsLocallyNoetherian (B.obj ⊤) := inferInstanceAs (IsLocallyNoetherian (Sp L))
  let b : R →+* A.obj ⊥ := algebraMap R (Algebra.adjoin R ((⊥ : Finset L) : Set L))
  let c := fun j => ((A.map (show ⊥ ≤ j from bot_le)).hom).comp b
  let g : ∀ j, B.obj j ⟶ S := fun j => Sp.map (c j) ≫ a
  have ge (j) : g j = B.map bot_le ≫ Sp.map b ≫ a := by
    rw [← Category.assoc, show g j = Sp.map (c j) ≫ a from rfl]
    unfold c
    rw [Sp.map_comp]
    rfl
  change ConnectedSpace ↥(pullback f (g ⊤))
  let t : B.obj ⊤ := IsLocalRing.closedPoint L
  rw [connectedSpace_iff_univ, ← Set.preimage_univ (f := pullback.snd f (g ⊤)),
      ← show {t} = Set.univ from Set.eq_univ_of_forall fun y =>
        show (y : Sp L) = t from Subsingleton.elim (α := ↥(Sp L)) ..]
  refine approx_fibers_test π i f h B g ?_ ?_ t
  · intro j j' e
    change _ = g j' ≫ 𝟙 S
    rw [ge, ge j', ← Category.assoc, B.map_comp, Category.comp_id]
  · intro hn
    obtain ⟨j,hj,hno⟩ := hn.exists_stage
    lift j to Finset L using hj
    apply hno
    have : LocallyOfFiniteType (Sp.map (c j)) :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
        (RingHom.finiteType_algebraMap.mpr (RingTower.finiteType_fg R L j))
    exact inferInstanceAs (LocallyOfFiniteType (Sp.map (c j) ≫ a))

public theorem geometricallyConnected_test : GeometricallyConnected f := by
  constructor
  intro L _ y Z a b sq
  refine sq.isoPullback.hom.homeomorph.connectedSpace_iff.mpr ?_
  let x : S.pt L := ⟨y⟩
  obtain ⟨R,_,g,_,z,e⟩ : ∃ (R : Type u) (_ : CommRing R) (g : Sp R ⟶ S) (_ : IsOpenImmersion g)
      (z : (Sp R).pt L), g.pt z = x :=
    ⟨_,_, S.affineCover.f (S.affineCover.idx x.support), inferInstanceAs
      (IsOpenImmersion (S.affineCover.f (S.affineCover.idx x.support))), _,
      x.pt_lift _ (S.affineCover.covers _)⟩
  let := z.toRingHom.toAlgebra
  rw [← Sp.pt_toRingHom z] at e
  have he : Sp.map (algebraMap R L) ≫ g = y := congrArg Scheme.pt.hom e
  rw [← he]
  exact approx_point π i f h g

omit h

public theorem geometricallyConnected_iff_of_algClosed (g : X ⟶ Sp K)
    [LocallyOfFiniteType g] [QuasiCompact g] :
    GeometricallyConnected g ↔ ConnectedSpace X := by
  refine ⟨fun _ => GeometricallyConnected.connectedSpace_of_subsingleton g,
    fun hc => geometricallyConnected_test (𝟙 _) (⟨𝟙 _⟩ : (Sp K).pt K) g (fun p => ?_)⟩
  have e := p.property
  rw [Scheme.pt.pt_id] at e
  rw [show p.val.hom = 𝟙 _ from congrArg Scheme.pt.hom e]
  exact (pullback.fst g (𝟙 _)).homeomorph.connectedSpace_iff.mpr hc

end AlgebraicGeometry.Scheme.Hom
