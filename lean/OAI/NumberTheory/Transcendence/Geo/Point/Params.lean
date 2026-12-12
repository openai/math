module

public import OAI.NumberTheory.Transcendence.Geo.Point.Aff
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import OAI.NumberTheory.Transcendence.Geo.Point.Section
public import OAI.NumberTheory.Transcendence.Geo.Point.AffSpace
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Parameter spaces

A bit of user-facing API for parameter affine spaces when concrete
polynomial functions are helpful. Explicit identification with affine
space `affSpace`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits MvPolynomial
open scoped AlgebraicGeometry

namespace AlgebraicGeometry

universe u

variable {ι A R S : Type u} [CommRing R] [CommRing A] [CommRing S]

lemma Sp.rawMap_map (f : R →+* S) (a : R) :
    (Sp.map f).rawMap (Sp.raw a) = Sp.raw (f a) := by
  simpa [Scheme.Hom.spCoord_def] using Scheme.Hom.spCoord_comp_map (𝟙 (Sp S)) f a

namespace SFT

abbrev Params (ι R : Type u) [Finite ι] [CommRing R] : SchFT R :=
  aff R (MvPolynomial ι R)

namespace Params

variable [Finite ι]

lemma π : (Params ι R).π = Sp.map C := rfl

def x (R : Type u) [CommRing R] (i : ι) : (Params ι R).X.Raw := Sp.raw (MvPolynomial.X i)

lemma reg_x (R : Type u) [CommRing R] (i : ι) :
    (Params ι R).X.RegOn Set.univ (x R i) :=
  fun _ _ ↦ Sp.regAt_raw ..

lemma chart (a : (Params ι R).X) :
    (Params ι R).π.Chart a (fun i ↦ x R i a) :=
  Sp.chart_mvPolynomial a

instance smooth : Smooth (Params ι R).π :=
  Scheme.Hom.smooth_iff_forall_smoothAt.mpr fun a ↦ (chart a).coord.smoothAt

variable {p : (Sp R).pt A}

def coord (t : (Params ι R).pt p) (i : ι) : A := t.val.toRingHom (MvPolynomial.X i)

lemma eval_x [IsLocalRing A] (t : (Params ι R).pt p) (i : ι) :
    t.val.eval (x R i) = coord t i := Sp.eval_raw ..

def mkPt (p : (Sp R).pt A) (v : ι → A) : (Params ι R).pt p :=
  ⟨Sp.pt (eval₂Hom p.toRingHom v), by
    rw [π, Sp.map_pt, Sp.toRingHom_pt, eval₂Hom_comp_C, Sp.pt_toRingHom]⟩

@[simp] lemma coord_mkPt (p : (Sp R).pt A) (v : ι → A) :
    coord (mkPt p v) = v := by
  ext
  rw [coord, mkPt, Sp.toRingHom_pt, eval₂Hom_X']

lemma toRingHom (t : (Params ι R).pt p) :
    t.val.toRingHom = eval₂Hom p.toRingHom (coord t) := by
  have e := congrArg Scheme.pt.toRingHom t.property
  change ((Sp.map C).pt t.val).toRingHom = _ at e
  rw [Sp.map_pt, Sp.toRingHom_pt] at e
  ext
  · rw [e, eval₂Hom_comp_C]
  · rw [eval₂Hom_X']
    rfl

@[simp] lemma mkPt_coord (t : (Params ι R).pt p) :
    mkPt p (coord t) = t := by
  refine Subtype.ext ?_
  dsimp only [mkPt]
  rw [← toRingHom, Sp.pt_toRingHom]

def ptEquiv (p : (Sp R).pt A) : (Params ι R).pt p ≃ (ι → A) where
  toFun := coord
  invFun := mkPt p
  left_inv := mkPt_coord
  right_inv := coord_mkPt _

lemma coord_injective : Function.Injective (coord (ι := ι) (p := p)) :=
  (ptEquiv p).injective

lemma eval_raw (t : (Params ι R).ratPt) [IsLocalRing R] (a : MvPolynomial ι R) :
    t.val.eval (Sp.raw a) = eval (coord t) a := by
  rw [Sp.eval_raw, toRingHom, Sp.toRingHom_pt]
  rfl

def affIso (ι R : Type u) [Finite ι] [CommRing R] :
    Params ι R ≅ affSpace ι (Sp R) :=
  SFT.isoMk (AffineSpace.SpecIso ι (.of R)).symm (AffineSpace.SpecIso_inv_over ..)

lemma affIso_raw (R : Type u) [CommRing R] (i : ι) :
    (affIso ι R).hom.hom.rawMap (AffineSpace.raw _ i) = x R i :=
  AffineSpace.SpecIso_inv_raw R i

def cart (ι : Type u) [Finite ι] (f : R →+* S) :
    Cart (Sp.map f) (Params ι S) (Params ι R) where
  hom := Sp.map (MvPolynomial.map f)
  pb := by
    rw [← (affIso ι S).hom.over, ← (affIso ι R).hom.over]
    refine IsPullback.paste_vert (.of_vert_isIso ⟨?_⟩)
      (AffineSpace.isPullback_map (Sp.map f))
    change _ = (AffineSpace.SpecIso ι (.of S)).inv ≫
      AffineSpace.map ι (Spec.map (CommRingCat.ofHom f))
    rw [AffineSpace.map_SpecMap, Iso.inv_hom_id_assoc]
    rfl

lemma cart_hom (f : R →+* S) :
    (cart ι f).hom = Sp.map (MvPolynomial.map f) := rfl

lemma rawMap_cart (f : R →+* S) (i : ι) :
    (cart ι f).hom.rawMap (x R i) = x S i := by
  rw [cart_hom, x, Sp.rawMap_map, map_X, x]

variable {T : Scheme.{u}} (f : T ⟶ Sp R) (v : ι → T.Raw)

/-- Morphism into the underlying parameter space. -/
def lift (h : ∀ i, T.RegOn Set.univ (v i)) : T ⟶ (Params ι R).X :=
  AffineSpace.homOfRaw f v h ≫ (affIso ι R).inv.hom

@[reassoc] lemma lift_π (h) : lift f v h ≫ (Params ι R).π = f := by
  rw [lift, Category.assoc, (affIso ι R).inv.over]
  exact AffineSpace.homOfRaw_over ..

lemma rawMap_lift (h) (i) : (lift f v h).rawMap (x R i) = v i := by
  rw [← affIso_raw, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, lift,
    Category.assoc, inv_hom_hom, Category.comp_id]
  exact AffineSpace.rawMap_homOfRaw ..

lemma hom_ext {a b : T ⟶ (Params ι R).X}
    (he : a ≫ (Params ι R).π = b ≫ (Params ι R).π)
    (hr : ∀ i, a.rawMap (x R i) = b.rawMap (x R i)) : a = b := by
  rw [← cancel_mono (affIso ι R).hom.hom]
  refine AffineSpace.hom_ext_raw ?_ fun i ↦ ?_
  · rw [← (affIso ι R).hom.over, ← Category.assoc, ← Category.assoc] at he
    exact he
  · simpa only [← affIso_raw, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap] using hr i

variable {B : SchFT R}

/-- Morphism from a `SchFT` by coordinates. -/
def ofRaw (v : ι → B.X.Raw) (h : ∀ i, B.X.RegOn Set.univ (v i)) : B ⟶ Params ι R :=
  ⟨lift B.π v h, lift_π ..⟩

lemma rawMap_ofRaw (v : ι → B.X.Raw) (h) (i) :
    (ofRaw v h).hom.rawMap (x R i) = v i := rawMap_lift ..

lemma coord_pt [IsLocalRing A] (a : B ⟶ Params ι R) (b : B.pt p) (i) :
    coord (a.pt b) i = b.val.eval (a.hom.rawMap (x R i)) := by
  rw [← eval_x]; exact Scheme.pt.eval_pt ..

lemma coord_pt_ofRaw [IsLocalRing A] (v : ι → B.X.Raw) (h) (b : B.pt p) (i) :
    coord ((ofRaw v h).pt b) i = b.val.eval (v i) := by
  rw [coord_pt, rawMap_ofRaw]

lemma hom_ext' {a b : B ⟶ Params ι R}
    (hr : ∀ i, a.hom.rawMap (x R i) = b.hom.rawMap (x R i)) :
    a = b := Hom.ext (hom_ext (a.over.trans b.over.symm) hr)

variable {K : Type u} [Field K]

lemma mem_basicOpen (t : (Params ι K).ratPt) (q : MvPolynomial ι K) :
    t.val.support ∈ PrimeSpectrum.basicOpen q ↔ eval (coord t) q ≠ 0 := by
  rw [← eval_raw, Scheme.pt.eval_ne_zero_iff, Sp.raw_unit_iff]
  rfl

lemma exists_ratPt_mem_avoid [Infinite K] {U : (Params ι K).X.Opens}
    (hU : (U : Set (Params ι K).X).Nonempty) {q : MvPolynomial ι K} (hq : q ≠ 0) :
    ∃ t : (Params ι K).ratPt, t.val.support ∈ U ∧ eval (coord t) q ≠ 0 := by
  obtain ⟨z, hz⟩ := hU
  obtain ⟨_, ⟨p, rfl⟩, hp, le⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hz U.isOpen
  have pne : p ≠ 0 := fun e ↦ hp (e ▸ z.asIdeal.zero_mem)
  obtain ⟨a, ha⟩ : ∃ a, eval a (p*q) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero pne hq (MvPolynomial.funext fun a ↦ by simp only [map_zero, h])
  rw [map_mul, mul_ne_zero_iff] at ha
  refine ⟨mkPt _ a, le ?_, ?_⟩
  · exact (mem_basicOpen _ p).mpr (by simpa using ha.1)
  · simpa using ha.2

end Params
end SFT
end AlgebraicGeometry
