module

public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
import OAI.NumberTheory.Transcendence.Deep.PBC.SpecialVanishing
import OAI.NumberTheory.Transcendence.MixedTate.Andre.Edge
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Acyclic
import OAI.NumberTheory.Transcendence.Deep.Et.Zar
public import Mathlib.RingTheory.RegularLocalRing.Defs
import OAI.NumberTheory.Transcendence.Deep.Et.LocRegular
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-!
# Leray in degree 1 and extension

For j:U → X with connected strict-local tubes, H¹ pull is injective,
and extension is detected on strict-local tubes.

`ExtAt` is vanishing on the strict-local tube.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Et

open CategoryTheory Limits AlgebraicGeometry
open Function (Bijective Injective)
open EtSite (map cart)

universe u
variable {A : Type u} [AddCommGroup A]
variable {X Y U V T : Scheme.{0}}

def ConnectedTubes (j : U ⟶ X) : Prop :=
  ∀ x : X.GeomPt, ConnectedSpace (pullback j x.locMap : Scheme)

section Leray

attribute [local irreducible] pull CxSh.Arrow.rg CxSh.Hom.rg

variable {j : U ⟶ X} [EtLocalBC.{u}] [QuasiCompact j] [QuasiSeparated j]

private lemma tube_zero (x : X.GeomPt) (i : ℤ) (a : cohom A U i) :
    ((map j).toStalk (coeff A U) x).H i a = 0 ↔
    (pull A (pullback.fst j x.locMap)).H i a = 0 := by
  let y := x.locPt
  have sq := IsPullback.of_hasPullback j x.locMap
  let r := coeffArrow A (pullback.fst j x.locMap)
  have bc := (EtLocalBC.bc sq (coeff_isGE A U).boundedBelow).arrow r rfl
    (coeffArrow_isPull _ _)
  have hz := (map (pullback.snd j x.locMap)).toStalk_qiso (coeff A _) x.strict_loc.etCenter
  suffices ((map j).toStalk (coeff A U) (map x.locMap y)).H i a = 0 ↔
      (pull A (pullback.fst j x.locMap)).H i a = 0 by
    rwa [show map x.locMap y = x from x.push_locPt] at this
  rw [← (map_eq_zero_iff _ (bc y i).1),
    ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, r.toStalk,
    Cx.Hom.comp_H, AddMonoidHom.comp_apply, map_eq_zero_iff _ (hz i).1]
  rw [pull]

private lemma low_conn (h : ConnectedTubes j) (x : X.GeomPt) (i : ℤ) (hi : i < 1) :
    Bijective (((derivedUnit A j).app x).H i) := by
  let y := x.locPt
  have sq := IsPullback.of_hasPullback j x.locMap
  let r := coeffArrow A (pullback.fst j x.locMap)
  have bc := (EtLocalBC.bc sq (coeff_isGE A U).boundedBelow).arrow r rfl
    (coeffArrow_isPull _ _)
  suffices Bijective (((derivedUnit A j).app (map x.locMap y)).H i) by
    rwa [show map x.locMap y = x from x.push_locPt] at this
  apply ((bc y i).of_comp_iff' _).mp
  rw [← AddMonoidHom.coe_comp, ← Cx.Hom.comp_H, derivedUnit_naturality_app A sq,
    derivedUnit_app, Cx.Hom.comp_H, AddMonoidHom.coe_comp]
  refine ((map _).toStalk_qiso _ x.strict_loc.etCenter i).comp ?_
  have := h x
  by_cases e : i = 0
  · subst i; exact bijective_augMap_H_zero ..
  have := (coeff_isGE A (pullback j x.locMap)).Rsections.H i (by omega)
  exact Cx.bijective_of_subsingletons _ (Cx.single.isGE.H _ (by omega)) this

omit [EtLocalBC] [QuasiCompact j] [QuasiSeparated j] in
private lemma leray_pull (i : ℤ) (a : cohom A X i) :
    ((map j).leray (coeff A U)).H i ((pull A j).H i a) =
      (derivedUnit A j).rg.H i a := by
  rw [pull]
  exact (map j).leray_Radjoint_H (coeff_isGE A U).boundedBelow (coeffArrow A j) rfl i a

theorem ConnectedTubes.injective (h : ConnectedTubes j) :
    Injective ((pull A j).H 1) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  refine (derivedUnit A j).zero_of_edge_zero (low_conn h) a ?_ ?_
  · rw [← leray_pull, ha, map_zero]
  · intro x
    exact (Cx.single.isLE.H (X := Cx.single 0 A) 1 (by decide)).elim ..

omit [EtLocalBC] [QuasiCompact j] [QuasiSeparated j] in
private lemma leray_edge (x : X.GeomPt) (i : ℤ) (a : cohom A U i) :
    ((map j).Rpush (coeff A U)).edge i (((map j).leray (coeff A U)).H i a) x () =
      ((map j).toStalk (coeff A U) x).H i a := by
  let P := (map j).Rpush (coeff A U)
  change ((((P.stalkRetraction x).comp (P.god.globalEval x)) :
    P.Rsections ⟶ₖ P.stalk x).H i) _ = _
  have e : (((P.stalkRetraction x).comp (P.god.globalEval x)).comp
      ((map j).leray (coeff A U))) = (map j).toStalk (coeff A U) x := by
    rw [Cx.Hom.comp_assoc, Geom.globalEval_leray, ← Cx.Hom.comp_assoc,
      CxSh.stalkRetraction_augment, Cx.Hom.id_comp]
  symm
  rw [← e, Cx.Hom.comp_H]
  rfl

theorem ConnectedTubes.extend_of_zero (h : ConnectedTubes j) (a : cohom A U 1)
    (ha : ∀ x : X.GeomPt, (pull A (pullback.fst j x.locMap)).H 1 a = 0) :
    ∃ b, (pull A j).H 1 b = a := by
  let L := (map j).leray (coeff A U)
  obtain ⟨b,⟨-,hb⟩,-⟩ := (derivedUnit A j).edge_lift (low_conn h) 0 (L.H 1 a) (by
    intro x
    rw [leray_edge, (tube_zero x _ _).mpr (ha x)]
    exact map_zero _)
  exact ⟨b, ((map j).leray_qiso (coeff_isGE A U).boundedBelow 1).1
    ((leray_pull ..).trans hb)⟩

end Leray

attribute [local irreducible] pull

lemma extPull_twice (f : Y ⟶ X) (g : T ⟶ Y) {i : ℤ} (a : cohom A X i) :
    (pull A g).H i ((pull A f).H i a) = (pull A (g ≫ f)).H i a := by
  rw [pull_comp, Cx.Hom.comp_H]; rfl

/-- Extension test: vanishing on the strict-local tube over a point. -/
def ExtAt (j : U ⟶ X) (a : cohom A U 1) (x : X) : Prop :=
  ∀ p : X.GeomPt, p.center = x →
    (pull A (pullback.fst j p.locMap)).H 1 a = 0

variable {j : U ⟶ X} {k : V ⟶ Y} {a b : cohom A U 1} {x : X}

lemma extAt_zero : ExtAt j (0 : cohom A U 1) x :=
  fun _ _ => map_zero _

lemma ExtAt.add (ha : ExtAt j a x) (hb : ExtAt j b x) :
    ExtAt j (a+b) x := by
  intro p e; rw [map_add, ha p e, hb p e, add_zero]

lemma ExtAt.sub (ha : ExtAt j a x) (hb : ExtAt j b x) :
    ExtAt j (a-b) x := by
  intro p e; rw [map_sub, ha p e, hb p e, sub_self]

lemma ExtAt.neg (ha : ExtAt j a x) : ExtAt j (-a) x := by
  intro p e; rw [map_neg, ha p e, neg_zero]

lemma ExtAt.smul {R : Type*} [Ring R] [Module R A]
    (ha : ExtAt j a x) (r : R) : ExtAt j (r • a) x := by
  intro p e
  rw [(pull_linear A R _).H_smul, ha p e, smul_zero]

lemma ExtAt.post {B : Type*} [AddCommGroup B]
    (ha : ExtAt j a x) (g : A →+ B) : ExtAt j ((post U g).H 1 a) x := by
  intro p e
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← post_pull,
    Cx.Hom.comp_H, AddMonoidHom.comp_apply, ha p e, map_zero]

lemma ExtAt.pull {f : Y ⟶ X} {y : Y} (ha : ExtAt j a (f y))
    {g : V ⟶ U} (w : g ≫ j = k ≫ f) :
    ExtAt k ((pull A g).H 1 a) y := by
  intro p e
  let r := pullback.lift (pullback.fst k p.locMap ≫ g)
    (pullback.snd _ _ ≫ p.mapLoc f) (show _ ≫ j = _ ≫ (p.push f).locMap by
      rw [Category.assoc, Category.assoc, w, OverPoint.mapLoc_locMap, pullback.condition_assoc])
  rw [extPull_twice, ← show r ≫ pullback.fst _ _ = _ from pullback.lift_fst ..,
    ← extPull_twice, ha _ (by rw [OverPoint.center_push, e]), map_zero]

private lemma loc_pull_zero (p : X.GeomPt) (t : p.loc ⟶ T) (c : cohom A T 1) :
    (pull A t).H 1 c = 0 := by
  have h0 := Cx.single.isLE.H (X := Cx.single 0 A) 1 (by decide)
  exact ((augMap_qiso A p.strict_loc 1).2.subsingleton).elim ..

lemma extAt_pull (j : U ⟶ X) (a : cohom A X 1) (x : X) :
    ExtAt j ((pull A j).H 1 a) x := by
  intro p _
  rw [extPull_twice, pullback.condition, ← extPull_twice, loc_pull_zero, map_zero]

lemma extAt_of_extends {f : Y ⟶ X} {g : V ⟶ U} (sq : IsPullback g k j f)
    (hf : ∀ p : X.GeomPt, p.center = x → ∃ t, t ≫ f = p.locMap)
    (b : cohom A Y 1) (h : (pull A k).H 1 b = (pull A g).H 1 a) :
    ExtAt j a x := by
  intro p hp
  obtain ⟨t, ht⟩ := hf p hp
  let r := sq.lift (pullback.fst j p.locMap) (pullback.snd _ _ ≫ t)
    (by rw [Category.assoc, ht, pullback.condition])
  rw [← show r ≫ g = _ from sq.lift_fst ..,
    ← extPull_twice, ← h, extPull_twice, show r ≫ k = _ from sq.lift_snd ..,
    ← extPull_twice, loc_pull_zero, map_zero]

lemma extAt_of_local {k : V ⟶ Sp (X.Os x)} {g : V ⟶ U}
    (sq : IsPullback g k j (X.ptOs x).hom)
    (b : cohom A (Sp (X.Os x)) 1) (h : (pull A k).H 1 b = (pull A g).H 1 a) :
    ExtAt j a x :=
  extAt_of_extends sq
    (by rintro p rfl; exact ⟨Sp.map p.ofOs, congrArg Scheme.pt.hom p.ptOs_ofOs⟩)
    b h

section
variable [EtLocalBC.{u}]

theorem isOpen_extAt (j : U ⟶ X) [QuasiCompact j] [QuasiSeparated j] (a : cohom A U 1) :
    IsOpen {x | ExtAt j a x} := by
  let s := ((map j).Rpush (coeff A U)).edge 1 (((map j).leray (coeff A U)).H 1 a)
  obtain ⟨W, h⟩ := EtSite.eq_global_open s.isGlobal (Sheets.global_zero _)
  have hp (p : X.GeomPt) :
      (pull A (pullback.fst j p.locMap)).H 1 a = 0 ↔ p.center ∈ W := by
    rw [← tube_zero, ← leray_edge]
    exact h p
  suffices e : (W : Set X) = {x | ExtAt j a x} by rw [← e]; exact W.isOpen
  refine Set.ext fun x => ⟨fun hx p e => (hp p).mpr (e.symm ▸ hx), ?_⟩
  obtain ⟨p, rfl⟩ := OverPoint.center_surjective x
  exact fun hx => (hp p).mp (hx p rfl)

lemma ExtAt.of_specializes [QuasiCompact j] [QuasiSeparated j] {x' : X}
    (ha : ExtAt j a x) (h : x' ⤳ x) :
    ExtAt j a x' :=
  h.mem_open (isOpen_extAt j a) ha

lemma ConnectedTubes.extend [QuasiCompact j] [QuasiSeparated j] (h : ConnectedTubes j)
    (ha : ∀ x, ExtAt j a x) :
    ∃ b, (pull A j).H 1 b = a :=
  h.extend_of_zero _ (fun p => ha _ p rfl)

lemma ExtAt.extend_along {f : Y ⟶ X} {g : V ⟶ U}
    [QuasiCompact k] [QuasiSeparated k] (w : g ≫ j = k ≫ f)
    (hk : ConnectedTubes k) {y : Y} (ha : ExtAt j a (f y))
    (hy : ∀ z : Y, z ⤳ y) :
    ∃ b, (Et.pull A k).H 1 b = (Et.pull A g).H 1 a :=
  hk.extend fun z => (ha.pull w).of_specializes (hy z)

end

/-! ## Regular targets -/

lemma connectedTubes_of_regular (j : U ⟶ X) [QuasiCompact j] [IsDominant j]
    [IsPreimmersion j] (hX : ∀ x, IsRegularLocalRing (X.Os x)) :
    ConnectedTubes j := by
  have hdom (x : X) : IsDomain (X.Os x) := IsRegularLocalRing.isDomain _
  have : AlgebraicGeometry.IsReduced X := by
    have (x : X) : IsDomain (X.presheaf.stalk x) := hdom x
    exact isReduced_of_isReduced_stalk X
  have := IsSchemeTheoreticallyDominant.of_isDominant j
  intro x
  have := x.regular_O
  have : IsDomain x.O := IsRegularLocalRing.isDomain _
  let f := pullback.snd j x.locMap
  have hi : IsIrreducible (Set.range f) := by
    rw [← isIrreducible_iff_closure, f.denseRange.closure_eq]
    exact IrreducibleSpace.isIrreducible_univ _
  rw [connectedSpace_iff_univ]
  constructor
  · obtain ⟨_, y, _⟩ := hi.1; exact ⟨y, trivial⟩
  · rw [← f.isEmbedding.isInducing.isPreconnected_image, Set.image_univ]
    exact hi.2.isPreconnected

variable {R S : Type} [CommRing R] [CommRing S]

lemma regular_sp [IsRegularRing R] (x : Sp R) : IsRegularLocalRing ((Sp R).Os x) :=
  IsRegularLocalRing.of_ringEquiv (Spec.stalkIso (.of R) x).symm.commRingCatIsoToRingEquiv

lemma sp_dominant {f : R →+* S} (hf : Injective f) : IsDominant (Sp.map f) := by
  refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).mpr ?_⟩
  rw [(RingHom.injective_iff_ker_eq_bot f).mp hf]
  exact bot_le

lemma connectedTubes_localization [IsRegularRing R] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] (h : Injective (algebraMap R S)) :
    ConnectedTubes (Sp.map (algebraMap R S)) := by
  have := sp_dominant h
  have : IsPreimmersion (Sp.map (algebraMap R S)) :=
    IsPreimmersion.of_isLocalization M
  exact connectedTubes_of_regular _ regular_sp

lemma connectedTubes_stalk (j : U ⟶ X) [QuasiCompact j] [IsDominant j]
    [IsPreimmersion j] (hX : ∀ x, IsRegularLocalRing (X.Os x)) (x : X)
    {g : V ⟶ U} {k : V ⟶ Sp (X.Os x)} (sq : IsPullback g k j (X.ptOs x).hom) :
    ConnectedTubes k := by
  have : AlgebraicGeometry.IsReduced X := by
    have (x : X) : IsDomain (X.presheaf.stalk x) :=
      IsRegularLocalRing.isDomain (X.Os x)
    exact isReduced_of_isReduced_stalk X
  have := IsSchemeTheoreticallyDominant.of_isDominant j
  have := IsSchemeTheoreticallyDominant.of_isPullback sq
  have : QuasiCompact k :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) sq inferInstance
  have : IsPreimmersion k :=
    MorphismProperty.of_isPullback (P := @IsPreimmersion) sq inferInstance
  have := IsRegularLocalRing.isRegularRing (X.Os x)
  exact connectedTubes_of_regular _ regular_sp

lemma extAt_iff_local [EtLocalBC.{u}] [QuasiCompact j] [IsDominant j]
    [IsPreimmersion j] (hX : ∀ x, IsRegularLocalRing (X.Os x))
    {g : V ⟶ U} {k : V ⟶ Sp (X.Os x)} (sq : IsPullback g k j (X.ptOs x).hom) :
    ExtAt j a x ↔ ∃ b, (pull A k).H 1 b = (pull A g).H 1 a := by
  have : QuasiCompact k :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) sq inferInstance
  have : QuasiSeparated k :=
    MorphismProperty.of_isPullback (P := @QuasiSeparated) sq inferInstance
  constructor
  · intro h
    refine ExtAt.extend_along sq.w (connectedTubes_stalk j hX x sq) ?_
      IsLocalRing.specializes_closedPoint
    change ExtAt j a (X.ptOs x).support
    simpa using h
  · rintro ⟨b, hb⟩; exact extAt_of_local sq b hb

end OAI.NumberTheory.Transcendence.Et
