module

public import OAI.NumberTheory.Langlands.NSAVClosed
public import OAI.NumberTheory.Langlands.AG.SpaceBasic

/-!
# Ultraproducts for spaces

The points of an fp scheme in an ultrapower are the ultrapower of
the sets of points. We use this also for spaces (especially
perfections) satisfying suitable finiteness hypotheses in place of
finite presentation.

This file sets up the graph of this correspondence as a relation,
natural in the space and the coefficient ring.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.UFrame

open Filter CategoryTheory AG Space CommAlgCat

variable {k : Type} [CommRing k] {I : Type} (U : UFrame I)
  {A B D : CommAlgCat.{0} k} {X Y : Space k}

/-- Power `A^I`. -/
abbrev PowAlg (I : Type) (A : CommAlgCat.{0} k) : CommAlgCat.{0} k :=
  CommAlgCat.of k (I → A)

/-- Bundled algebra structure on the ultrapower. -/
abbrev up (A : CommAlgCat.{0} k) : CommAlgCat.{0} k :=
  letI := U.externalAlg k A
  CommAlgCat.of k (U.H A)

attribute [local instance] externalAlg

def proj (A : CommAlgCat.{0} k) (i : I) : PowAlg I A ⟶ A := ofHom {
  __ := Pi.evalRingHom (fun _ => A) i
  commutes' _ := rfl }

def ult (A : CommAlgCat.{0} k) : PowAlg I A ⟶ U.up A := ofHom {
  __ := U.clsHom
  commutes' _ := rfl }

def upMap (φ : A ⟶ B) : U.up A ⟶ U.up B := ofHom {
  __ := U.mapHom φ.hom.toRingHom
  commutes' x := congrArg U.std (φ.hom.commutes x) }


@[simp] lemma proj_apply (i : I) (a : I → A) : proj A i a = a i := rfl
@[simp] lemma ult_apply (a : I → A) : U.ult A a = U.cls a := rfl
@[simp] lemma upMap_cls (φ : A ⟶ B) (a : I → A) :
    U.upMap φ (U.cls a) = U.cls fun i => φ (a i) := rfl

def family (v : I → (D ⟶ A)) : D ⟶ PowAlg I A := ofHom {
  toFun d i := v i d
  map_zero' := funext fun i => (v i).hom.map_zero
  map_add' _ _ := funext fun i => (v i).hom.map_add ..
  map_one' := funext fun i => (v i).hom.map_one
  map_mul' _ _ := funext fun i => (v i).hom.map_mul ..
  commutes' x := funext fun i => (v i).hom.commutes x }

@[simp] lemma family_apply (v : I → (D ⟶ A)) (d : D) :
    family v d = fun i => v i d := rfl
@[simp] lemma family_proj (v : I → (D ⟶ A)) (i : I) : family v ≫ proj A i = v i := rfl

def upStd (A : CommAlgCat.{0} k) : A ⟶ U.up A := family (fun _ => 𝟙 A) ≫ U.ult A

@[simp] lemma upStd_apply (a : A) : U.upStd A a = U.std a := rfl

/-- A sequence and an ultrapower-valued point come from a single product-valued point.
No finiteness conditions are built in. -/
def Rep (x : X (U.up A)) (xs : I → X A) : Prop :=
  ∃ t : X (PowAlg I A), X.map (U.ult A) t = x ∧
    ∀ᶠ i in U.f, X.map (proj A i) t = xs i

/-- Ultrapower points are exactly germ points. -/
structure RepExact (A : CommAlgCat.{0} k) (X : Space k) : Prop where
  reps (x : X (U.up A)) : ∃ xs, U.Rep x xs
  realize (xs : I → X A) : ∃ x, U.Rep x xs
  eq_iff {x y : X (U.up A)} {xs ys} :
    U.Rep x xs → U.Rep y ys → (x = y ↔ xs =ᶠ[U.f] ys)

lemma Rep.std (x : X A) : U.Rep (X.map (U.upStd A) x) (fun _ => x) := by
  refine ⟨X.map (family (fun _ => 𝟙 _)) x, (X.map_comp _ _ _).symm, .of_forall fun i => ?_⟩
  rw [← X.map_comp, family_proj, X.map_id]

variable {U} {x : X (U.up A)} {xs : I → X A}

lemma Rep.congr (h : U.Rep x xs) {ys} (eq : xs =ᶠ[U.f] ys) : U.Rep x ys := by
  obtain ⟨t, h₁, h₂⟩ := h
  exact ⟨t, h₁, EventuallyEq.trans h₂ eq⟩

lemma Rep.app (h : U.Rep x xs) (f : X ⟶ Y) :
    U.Rep (f.app x) (fun i => f.app (xs i)) := by
  obtain ⟨t, rfl, he⟩ := h
  refine ⟨f.app t, by rw [f.naturality], ?_⟩
  filter_upwards [he] with i hi
  rw [← f.naturality, hi]

lemma Rep.map (h : U.Rep x xs) (φ : A ⟶ B) :
    U.Rep (X.map (U.upMap φ) x) (fun i => X.map φ (xs i)) := by
  obtain ⟨t, rfl, he⟩ := h
  let d := family (fun i : I => proj A i ≫ φ)
  have hd : d ≫ U.ult B = U.ult A ≫ U.upMap φ := by ext; rfl
  refine ⟨X.map d t, by rw [← X.map_comp, hd, X.map_comp], ?_⟩
  filter_upwards [he] with i hi
  rw [← X.map_comp, show d ≫ _ = proj A i ≫ φ from rfl, X.map_comp, hi]

lemma rep_affine {a : D ⟶ U.up A} {as : I → (D ⟶ A)} :
    U.Rep (X := Spec D) a as ↔ ∀ d : D, a d = U.cls fun i => as i d := by
  constructor
  · rintro ⟨t, rfl, he⟩ d
    change D ⟶ _ at t
    change U.cls (t d) = _
    rw [U.cls_eq]
    filter_upwards [he] with i hi
    rw [← hi]
    rfl
  · intro e
    refine ⟨family as, ?_, .of_forall fun _ => rfl⟩
    change family as ≫ _ = a
    ext d; exact (e d).symm

lemma RepExact.of_bijective (h : U.RepExact A Y) (f : X ⟶ Y)
    (ha : Function.Bijective (f.app (A := A)))
    (hu : Function.Bijective (f.app (A := U.up A)))
    (hp : Function.Surjective (f.app (A := PowAlg I A))) :
    U.RepExact A X where
  reps x := by
    obtain ⟨_, t, h₁, _⟩ := h.reps (f.app x)
    obtain ⟨t, rfl⟩ := hp t
    exact ⟨_, t, hu.1 ((f.naturality _ _).trans h₁), .of_forall fun _ => rfl⟩
  realize xs := by
    obtain ⟨_, t, _, h₂⟩ := h.realize (fun i => f.app (xs i))
    obtain ⟨t, rfl⟩ := hp t
    refine ⟨_, t, rfl, ?_⟩
    filter_upwards [h₂] with i hi
    exact ha.1 ((f.naturality _ _).trans hi)
  eq_iff hx hy := by
    rw [← hu.1.eq_iff, h.eq_iff (hx.app f) (hy.app f)]
    simp only [EventuallyEq, ha.1.eq_iff]

private lemma iso_bijective (e : X ≅ Y) :
    Function.Bijective (e.hom.app (A := A)) :=
  ⟨Function.LeftInverse.injective (inv_hom_app e), fun y => ⟨_, hom_inv_app e y⟩⟩

lemma RepExact.of_iso (h : U.RepExact A Y) (e : X ≅ Y) :
    U.RepExact A X := h.of_bijective e.hom (iso_bijective e) (iso_bijective e)
      (iso_bijective e).2

end OAI.NumberTheory.Langlands.UFrame
