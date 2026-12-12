module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Setup
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.SmoothCover
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.LineModel
import OAI.NumberTheory.Transcendence.MumfordTate.Refine.RefineDegree
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
import OAI.NumberTheory.Transcendence.Geo.Deligne.BaseChange

/-! # Finding excellent setups

Simultaneously spread the line bundles of all irreducible boundary
components. Then compatible affine covers can be found with principal
boundary components.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.IntegralSearch
open Cube

lemma gen_flat : Flat gen :=
  Flat.SpecMap_iff.mpr (show (algebraMap ℤ ℚ).Flat from
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat ℚ (nonZeroDivisors ℤ)))

lemma gen_mono : Mono gen where
  right_cancellation {X} f g _ := by
    apply (ΓSpec.adjunction.homEquiv X (Opposite.op (.of ℚ))).symm.injective
    apply Quiver.Hom.unop_inj
    apply CommRingCat.hom_ext
    exact Subsingleton.elim (α := ℚ →+* Γ(X, ⊤)) _ _

namespace Labels

variable {U B U' B' : SchFT ℚ} {j : U ⟶ B} (l : Labels j)
    {j' : U' ⟶ B'} {t : B' ⟶ B} {v : U' ⟶ U} [IsOpenImmersion t.hom]

def pull (sq : IsPullback j'.hom v.hom t.hom j.hom) : Labels j' where
  n := l.n
  D i := (l.D i).comap t.hom
  snc := by rw [← t.over]; exact l.snc.precomp t.hom
  range x := by
    rw [SnPair.range_pullback sq.flip, Set.mem_preimage, l.range]
    simp only [Scheme.IdealSheafData.support_comap]
    rfl

def Spans {X : Scheme.{0}} (D : X.IdealSheafData) (L : X.Line) : Prop :=
  ∃ s, L.Reg s ∧ ∀ x, D.stalk x = Ideal.span {s x}

variable {X Y : Scheme.{0}} {D : X.IdealSheafData} {L : X.Line}

lemma Spans.pull (h : Spans D L) (f : Y ⟶ X) : Spans (D.comap f) (f.lineMap L) := by
  obtain ⟨s,hs,h⟩ := h
  refine ⟨_,hs.pull f,fun x => ?_⟩
  rw [Scheme.IdealSheafData.stalk_comap, h, Ideal.map_span, Set.image_singleton]
  rfl

lemma Spans.principal (h : Spans D L) (fr : L.Framed Set.univ) :
    ∃ z : X.Raw, (∀ x, X.RegAt x z) ∧ ∀ x, D.stalk x = Ideal.span {z x} := by
  obtain ⟨s,hs,h⟩ := h
  obtain ⟨u,hu⟩ := fr
  have hr := (hs.regOn _).mul hu.inv
  rw [mul_inv_cancel] at hr
  refine ⟨(show X.Raw from s * (u⁻¹).val), fun x => (hr (Set.mem_univ x)).scheme,
    fun x => (h x).trans ?_⟩
  exact (Ideal.span_singleton_mul_right_unit
    ((u⁻¹).isUnit.map (Pi.evalRingHom _ x)) _).symm

def Irred : Prop :=
  ∀ i, IsPreirreducible ((l.D i).support : Set B.X)

lemma split_pull (sq : IsPullback j'.hom v.hom t.hom j.hom) (h : l.Irred)
    (L : Fin l.n → B.X.Line) (span : ∀ i, Spans (l.D i) (L i))
    (fr : ∀ i, (L i).Framed (Set.range t.hom)) : (l.pull sq).Split := by
  refine ⟨?_,fun i => ((span i).pull t.hom).principal
    (((fr i).pull t.hom).mono (fun x _ => Set.mem_range_self x))⟩
  intro i
  change IsPreirreducible (↑((l.D i).comap t.hom).support : Set B'.X)
  rw [Scheme.IdealSheafData.support_comap]
  exact (h i).preimage t.hom.isOpenEmbedding

lemma exists_spans (i) : ∃ L, Spans (l.D i) L :=
  (l.snc.isCartier i).exists_line

lemma exists_irred {X : SNC ℚ} (h : X.Nice) :
    ∃ k : Labels X.j, k.Irred := by
  let := Fintype.ofFinite X.Label
  let e := (Fintype.equivFin X.Label).symm
  exact ⟨⟨_, fun i => X.D (e i), X.snc.restrict e.injective,
    fun x => (X.range x).trans e.surjective.forall⟩,
    fun i => (h.irreducible (e i)).isPreirreducible⟩

end Labels

lemma gen_aff {X : SchFT ℚ} {Y : SchFT ℤ} (c : SFT.Cart gen X Y) :
    IsAffineHom c.hom :=
  MorphismProperty.of_isPullback (P := @IsAffineHom) c.pb.flip inferInstance

namespace Frame

variable {J : Type} [SmallCategory J] {ι : Type}
    (F : Frame J) (A : Aligned ι F.M)
    (hA : ∀ j (a : Cube _), a.unop.Nonempty → IsAffineOpen (A.on j a))

include hA in
lemma model_aff (j : J) {a : Cube ι} (ha : a.unop.Nonempty) :
    IsAffine (A.rect.obj (j,a)).X := by
  change IsAffine (A.piece j a).src.X
  rw [Aligned.piece, ite_eq_left ha]
  exact hA j a ha

include hA in
lemma bar_aff (j : J) {a : Cube ι} (ha : a.unop.Nonempty) :
    IsAffine ((A.base F.m).rect.obj (j,a)).X :=
  let c := (A.rectBase F.m).app (j,a)
  have := F.model_aff A hA j ha
  have := gen_aff c
  isAffine_of_isAffineHom c.hom

lemma map_pb (i : J × Cube ι) :
    IsPullback (((A.base F.m).rectMap F.j).app i).hom
      (((A.base F.m).pre F.j).inc i).hom ((A.base F.m).inc i).hom (F.j.app i.1).hom :=
  (A.base F.m).pullCmp_pb (Functor.whiskerRight F.j _) i

def rect : Frame (J × Cube ι) where
  U := ((A.base F.m).pre F.j).rect
  B := (A.base F.m).rect
  M := A.rect
  j := (A.base F.m).rectMap F.j
  m := A.rectBase F.m
  affine := by
    rintro ⟨j,a⟩
    rcases a.unop.eq_empty_or_nonempty with h | ha
    · have : a = empty := congrArg Opposite.op h
      subst a
      exact F.affine j
    · have hb := F.bar_aff A hA j ha
      have : IsAffineHom (((A.base F.m).rectMap F.j).app (j,a)).hom :=
        MorphismProperty.of_isPullback (P := @IsAffineHom)
          (F.map_pb A _).flip (IsAffineHom.of_comp _ (F.B.obj j).π)
      exact isAffine_of_isAffineHom (((A.base F.m).rectMap F.j).app (j,a)).hom
  openImm i := IsOpenImmersion.of_isPullback (F.map_pb A i).flip (F.openImm i.1)
  sn i := ⟨(F.sn i.1).some.pull (F.map_pb A i)⟩

lemma center_rect : (F.rect A hA).center = F := rfl

lemma cech_rect (h : F.projective) : (F.rect A hA).Cech :=
  ⟨h,A.covers_rect,(A.base F.m).covers_rect,((A.base F.m).pre F.j).covers_rect,
    (A.base F.m).rectMap_pb F.j⟩

lemma rect_dense (d : ∀ j, IsSchemeTheoreticallyDominant (F.m.app j).hom) (i) :
    IsSchemeTheoreticallyDominant ((F.rect A hA).m.app i).hom := by
  change IsSchemeTheoreticallyDominant ((A.rectBase F.m).app i).hom
  have sq : IsPullback ((A.base F.m).inc i).hom ((A.rectBase F.m).app i).hom
      (F.m.app i.1).hom (A.inc i).hom :=
    (A.pullCmp_pb F.m.toNat i).flip
  have := gen_aff (F.m.app i.1)
  exact IsSchemeTheoreticallyDominant.of_isPullback sq

lemma inc_mem (j : J) (a : Cube ι) (x)
    (hx : x ∈ Set.range ((A.base F.m).inc (j,a)).hom) :
    (F.m.app j).hom x ∈ A.on j a := by
  apply (A.mem_on ..).mpr
  exact ((A.base F.m).mem_piece ..).mp hx

variable [FinCategory J]

lemma exists_good
    (h : F.projective) (d : ∀ j, IsSchemeTheoreticallyDominant (F.m.app j).hom)
    (l : ∀ j, Labels (F.j.app j)) (irr : ∀ j, (l j).Irred)
    (L : ∀ j, Fin (l j).n → (F.B.obj j).X.Line)
    (span : ∀ j i, Labels.Spans ((l j).D i) (L j i))
    (extend : ∀ j i, SFT.LineExtends (F.m.app j).hom (L j i)) :
    ∃ (n : ℕ) (G : Frame (J × Cube (Fin n))), G.center = F ∧ G.Cech ∧ G.Good := by
  choose N hN using extend
  obtain ⟨n,A,hA⟩ := Aligned.exists_framed F.M h.1 N
  have aff := fun j a ha => (hA j a ha).1
  refine ⟨n,F.rect A aff,rfl,F.cech_rect A aff h,fun j a ha =>
    ⟨F.model_aff A aff j ha, F.bar_aff A aff j ha, F.rect_dense A aff d _,
      _, (l j).split_pull (F.map_pb A (j,a)) (irr j) (L j) (span j) (fun i => ?_)⟩⟩
  exact ((((hA j a ha).2 i).pull _).transfer (hN j i)).mono (F.inc_mem A j a)

attribute [local instance] gen_flat gen_mono in
lemma exists_good_sn (X : J ⥤ SNC ℚ)
    (h : ∀ j, (X.obj j).Nice ∧ IsAffine (X.obj j).U.X) :
    ∃ (n : ℕ) (G : Frame (J × Cube (Fin n))),
      G.center.U = X ⋙ SnPair.openF _ ∧ G.Cech ∧ G.Good := by
  choose l irr using fun j => Labels.exists_irred (h j).1
  choose L span using fun j => (l j).exists_spans
  obtain ⟨M,m,p,d,e⟩ := SFT.exists_projective_line_model
    (X ⋙ SnPair.barF _) (fun j => (X.obj j).projective) L gen
  let F : Frame J := {
    U := X ⋙ SnPair.openF _
    B := X ⋙ SnPair.barF _
    M := M
    j := ⟨fun j => (X.obj j).j,fun _ _ g => (X.map g).comm⟩
    m := m
    affine j := (h j).2
    openImm j := (X.obj j).openImm
    sn j := ⟨l j⟩
  }
  obtain ⟨n,G,c,hG⟩ := F.exists_good ⟨p,fun j => (X.obj j).projective⟩
    d l irr L span e
  exact ⟨n,G,congrArg U c,hG⟩

end Frame

open Filter

lemma bounded_rdim (X : SchFT ℚ) [Smooth X.π] : ∀ᶠ L in atTop, ∀ x, X.π.rdim x < L := by
  obtain ⟨d,h⟩ := (isCompact_range X.π.isLocallyConstant_rdim.continuous).bddAbove
  exact (eventually_gt_atTop d).mono fun _ hL x => lt_of_le_of_lt (h (Set.mem_range_self x)) hL

lemma Frame.room_eventually {I : Type} [SmallCategory I] [Finite I] (F : Frame I) :
    ∀ᶠ L in atTop, F.Room L :=
  (eventually_ge_atTop 1).and ((eventually_all.mpr fun i => bounded_rdim (F.B.obj i)).and
    (eventually_all.mpr fun i => bounded_rdim (F.U.obj i)))

open Refine

theorem Geometry.assemblyStep [Resolution] [SnPair.ProjectiveInputs]
    [SmoothAffineResolution] : Geometry where
  excellent X i r := by
    obtain ⟨Y,f,ha,hs,h⟩ := SmoothAffineResolution.resolve X i
    obtain ⟨Z,⟨e⟩,hz⟩ := exists_compactification_support Y (fun j => ⟨hs j,ha j⟩)
    obtain ⟨n,F,c,cech,good⟩ := Frame.exists_good_sn Z hz
    obtain ⟨L,le,room⟩ := ((eventually_ge_atTop r).and F.room_eventually).exists
    let t : Y.suppCell.map F.center.U ≅ Y :=
      Y.suppCell.mapNatIso (eqToIso c ≪≫ e) ≪≫ Y.suppIso
    have k := (BettiIsoThrough.ofIso i t.hom).comp h
    exact ⟨⟨_,n,L,Y.suppCell,F,cech,room,t.hom ≫ f, k _ _ _ le_rfl, k _ _ _ le_rfl⟩,
      le, good⟩

end OAI.NumberTheory.Transcendence.IntegralSearch
