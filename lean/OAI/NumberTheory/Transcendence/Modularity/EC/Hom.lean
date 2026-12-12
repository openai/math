module

import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
public import OAI.NumberTheory.Transcendence.Modularity.EC.Law

/-!
# Homomorphisms of elliptic curves

Bundled as a morphism respecting the group structure.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.Modularity.EC

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {E F G H : EC R}

def mapOn (f : E.scheme ⟶ F.scheme) (i : R →+* S) (P : (E.map i).Pt) :
    (F.map i).Pt :=
  F.points i (f.pt ((E.points i).symm P))

lemma lift_mapOn (f : E.scheme ⟶ F.scheme) (i : R →+* S) (P) :
    F.lift i (mapOn f i P) = f.hom.pt (E.lift i P) := lift_points ..

lemma mapOn_map (f : E.scheme ⟶ F.scheme) (i : R →+* S) (P) (j : S →+* T) :
    mapOn f (j.comp i) (P.map j) = (mapOn f i P).map j := by
  unfold mapOn
  rw [← bmap_points_symm, SFT.Hom.pt_bmap, points_bmap]

lemma mapOn_id (i : R →+* S) (P) :
    mapOn (𝟙 E.scheme) i P = P := by simp [mapOn]

lemma mapOn_comp (f : E.scheme ⟶ F.scheme) (g : F.scheme ⟶ G.scheme) (i : R →+* S) (P) :
    mapOn (f ≫ g) i P = mapOn g i (mapOn f i P) := by simp [mapOn]


lemma mapOn_ext {f g : E.scheme ⟶ F.scheme}
    (h : ∀ {A : Type} [CommRing A] [IsLocalRing A] (i : R →+* A) (P),
      mapOn f i P = mapOn g i P) : f = g := by
  apply SFT.Hom.ext_sp
  intro A _ _ i x
  obtain ⟨P,rfl⟩ := (E.points i).symm.surjective x
  exact (F.points i).injective (h i P)

lemma exists_mapOn
    (f : ∀ {A : Type} [CommRing A] (i : R →+* A), (E.map i).Pt → (F.map i).Pt)
    (h : ∀ {A B : Type} [CommRing A] [CommRing B] (i : R →+* A) (P) (j : A →+* B),
      f (j.comp i) (P.map j) = (f i P).map j) :
    ∃ g : E.scheme ⟶ F.scheme,
      ∀ {A : Type} [CommRing A] (i : R →+* A) (P), mapOn g i P = f i P := by
  obtain ⟨g,hg⟩ := SFT.exists_hom_of_bmap
    (fun i x => (F.points i).symm (f i (E.points i x)))
    (by intros; rw [points_bmap, bmap_points_symm, h])
  exact ⟨g, by simp [mapOn,hg]⟩

structure Hom (E F : EC R) where
  mor : E.scheme ⟶ F.scheme
  respect : ∀ {A : Type} [CommRing A] (i : R →+* A) (P Q),
    mapOn mor i (P+Q) = mapOn mor i P + mapOn mor i Q

abbrev End (E : EC R) := E.Hom E


namespace Hom

variable (f g : E.Hom F) (i : R →+* S)

lemma mor_injective : Function.Injective (mor : E.Hom F → _) := by
  rintro ⟨⟩ ⟨⟩ e
  cases e; rfl

def act : (E.map i).Pt →+ (F.map i).Pt :=
  AddMonoidHom.mk' (mapOn f.mor i) (f.respect i)

lemma lift_act (P) :
    F.lift i (f.act i P) = f.mor.hom.pt (E.lift i P) :=
  lift_mapOn ..

lemma points_act (P) :
    (F.points i).symm (f.act i P) = f.mor.pt ((E.points i).symm P) :=
  Equiv.symm_apply_apply ..

lemma act_points (x) :
    f.act i (E.points i x) = F.points i (f.mor.pt x) := by
  rw [← (F.points i).symm.injective.eq_iff, points_act]
  simp

lemma act_map (P) (j : S →+* T) :
    f.act (j.comp i) (P.map j) = (f.act i P).map j :=
  mapOn_map ..

/-- The homomorphism on points of the base ring. -/
def pt : E.Pt →+ F.Pt := f.act (RingHom.id R)

lemma act_id (P) : f.act (RingHom.id R) P = f.pt P := rfl

lemma map_pt (P : E.Pt) : (f.pt P).map i = f.act i (P.map i) :=
  (f.act_map (RingHom.id _) P i).symm

lemma ext_local {f g : E.Hom F}
    (h : ∀ {A : Type} [CommRing A] [IsLocalRing A] (i : R →+* A) (P),
      f.act i P = g.act i P) : f = g :=
  mor_injective (mapOn_ext h)


@[ext] lemma ext {f g : E.Hom F}
    (h : ∀ {A : Type} [CommRing A] (i : R →+* A) (P),
      f.act i P = g.act i P) : f = g :=
  ext_local fun i => h i

section
variable (Fct : ∀ {A : Type} [CommRing A] (i : R →+* A), (E.map i).Pt → (F.map i).Pt)
  (hadd : ∀ {A : Type} [CommRing A] (i : R →+* A) (P Q), Fct i (P+Q) = Fct i P + Fct i Q)
  (h : ∀ {A B : Type} [CommRing A] [CommRing B] (i : R →+* A) (P) (j : A →+* B),
    Fct (j.comp i) (P.map j) = (Fct i P).map j)
include hadd h

lemma exists_of_nat :
    ∃ f : E.Hom F,
      ∀ {A : Type} [CommRing A] (i : R →+* A) (P), f.act i P = Fct i P := by
  obtain ⟨g,hg⟩ := exists_mapOn Fct h
  exact ⟨⟨g, by simp [hg,hadd]⟩, hg⟩

def ofNatural : E.Hom F :=
  (exists_of_nat Fct hadd h).choose

lemma ofNatural_act (P) :
    (ofNatural Fct hadd h).act i P = Fct i P :=
  (exists_of_nat Fct hadd h).choose_spec i P

end


/-! ### Operations -/

lemma zero_aux : ∃ z : E.Hom F,
    ∀ {A : Type} [CommRing A] (i : R →+* A) (P), z.act i P = 0 :=
  exists_of_nat (fun _ _ => 0) (by simp) (by intros; rw [Pt.map_zero]; rfl)

lemma add_aux : ∃ z : E.Hom F,
    ∀ {A : Type} [CommRing A] (i : R →+* A) (P),
      z.act i P = f.act i P + g.act i P :=
  exists_of_nat (fun i P => f.act i P + g.act i P)
    (by intros; rw [map_add,map_add]; exact add_add_add_comm ..)
    (by intros; rw [act_map,act_map,Pt.map_add]; rfl)

lemma neg_aux : ∃ z : E.Hom F,
    ∀ {A : Type} [CommRing A] (i : R →+* A) (P),
      z.act i P = -(f.act i P) :=
  exists_of_nat (fun i P => -(f.act i P))
    (by simp [add_comm]) (by intros; rw [act_map,Pt.map_neg]; rfl)

instance : Zero (E.Hom F) := ⟨zero_aux.choose⟩
instance : Add (E.Hom F) := ⟨fun f g => (add_aux f g).choose⟩
instance : Neg (E.Hom F) := ⟨fun f => (neg_aux f).choose⟩

@[simp] lemma zero_act (P) : (0 : E.Hom F).act i P = 0 :=
  (zero_aux (E := E) (F := F)).choose_spec i P

@[simp] lemma add_act (P) : (f + g).act i P = f.act i P + g.act i P :=
  (add_aux f g).choose_spec i P

@[simp] lemma neg_act (P) : (-f).act i P = -(f.act i P) :=
  (neg_aux f).choose_spec i P

instance : AddCommGroup (E.Hom F) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := ext (by simp [add_assoc])
  zero_add _ := ext (by simp)
  add_zero _ := ext (by simp)
  neg_add_cancel _ := ext (by simp)
  add_comm _ _ := ext (by simp [add_comm])

def evalAdd (F : EC R) (P : (E.map i).Pt) : E.Hom F →+ (F.map i).Pt where
  toFun f := f.act i P
  map_zero' := zero_act ..
  map_add' _ _ := add_act ..


@[simp] lemma sub_act (P) : (f - g).act i P = f.act i P - g.act i P :=
  map_sub (evalAdd i F P) f g

@[simp] lemma nsmul_act (n : ℕ) (P) : (n • f).act i P = n • f.act i P :=
  map_nsmul (evalAdd i F P) n f

@[simp] lemma zsmul_act (n : ℤ) (P) : (n • f).act i P = n • f.act i P :=
  map_zsmul (evalAdd i F P) n f

instance : One (E.Hom E) :=
  ⟨⟨𝟙 E.scheme, by simp [mapOn_id]⟩⟩

@[simp] lemma one_mor : (1 : E.End).mor = 𝟙 E.scheme := rfl

@[simp] lemma one_act (P) : (1 : E.End).act i P = P := mapOn_id ..

def comp (g : F.Hom G) (f : E.Hom F) : E.Hom G :=
  ⟨f.mor ≫ g.mor, by intros; simp [mapOn_comp, respect]⟩

lemma comp_mor (g : F.Hom G) (f : E.Hom F) :
    (g.comp f).mor = f.mor ≫ g.mor := rfl

@[simp] lemma comp_act (g : F.Hom G) (f : E.Hom F) (i : R →+* S) (P) :
    (g.comp f).act i P = g.act i (f.act i P) := mapOn_comp ..


lemma comp_assoc (h : G.Hom H) (g : F.Hom G) (f : E.Hom F) :
    (h.comp g).comp f = h.comp (g.comp f) := ext (by simp)

@[simp] lemma one_comp : (1 : F.End).comp f = f := ext (by simp)
@[simp] lemma comp_one : f.comp 1 = f := ext (by simp)
@[simp] lemma zero_comp : (0 : F.Hom G).comp f = 0 := ext (by simp)
@[simp] lemma comp_zero : f.comp (0 : G.Hom E) = 0 := ext (by simp)

lemma add_comp (f g : E.Hom F) (h : G.Hom E) :
    (f + g).comp h = f.comp h + g.comp h := ext (by simp)

lemma comp_add (h : F.Hom G) (f g : E.Hom F) :
    h.comp (f + g) = h.comp f + h.comp g := ext (by simp)

lemma sub_comp (f g : E.Hom F) (h : G.Hom E) :
    (f - g).comp h = f.comp h - g.comp h := ext (by simp)

lemma comp_sub (h : F.Hom G) (f g : E.Hom F) :
    h.comp (f - g) = h.comp f - h.comp g := ext (by simp)

lemma neg_comp (f : E.Hom F) (h : G.Hom E) :
    (-f).comp h = -(f.comp h) := ext (by simp)

lemma comp_neg (h : F.Hom G) (f : E.Hom F) :
    h.comp (-f) = -(h.comp f) := ext (by simp)

lemma nsmul_comp (n : ℕ) (f : E.Hom F) (h : G.Hom E) :
    (n • f).comp h = n • (f.comp h) := ext (by simp)

lemma comp_nsmul (h : F.Hom G) (n : ℕ) (f : E.Hom F) :
    h.comp (n • f) = n • (h.comp f) := ext (by simp)

lemma zsmul_comp (n : ℤ) (f : E.Hom F) (h : G.Hom E) :
    (n • f).comp h = n • (f.comp h) := ext (by simp)

lemma comp_zsmul (h : F.Hom G) (n : ℤ) (f : E.Hom F) :
    h.comp (n • f) = n • (h.comp f) := ext (by simp)


instance : Ring (E.Hom E) where
  mul := comp
  mul_assoc := comp_assoc
  one_mul := one_comp
  mul_one := comp_one
  zero_mul := zero_comp
  mul_zero := comp_zero
  left_distrib := comp_add
  right_distrib := add_comp

lemma mul_def (f g : E.End) : f * g = f.comp g := rfl

@[simp] lemma mul_act (f g : E.End) (i : R →+* S) (P) :
    (f * g).act i P = f.act i (g.act i P) :=
  comp_act ..

@[simp] lemma natCast_act (n : ℕ) (P) : (n : E.End).act i P = n • P := by
  rw [← nsmul_one, nsmul_act, one_act]

@[simp] lemma intCast_act (n : ℤ) (P) : (n : E.End).act i P = n • P := by
  rw [← zsmul_one, zsmul_act, one_act]

@[simp] lemma ofNat_act (n : ℕ) [n.AtLeastTwo] (P) :
    (ofNat(n) : E.End).act i P = n • P :=
  natCast_act ..

@[simp] lemma natCast_comp (n : ℕ) : (n : F.End).comp f = n • f :=
  ext (by simp)

@[simp] lemma comp_natCast (n : ℕ) : f.comp (n : E.End) = n • f :=
  ext (by simp)

@[simp] lemma intCast_comp (n : ℤ) : (n : F.End).comp f = n • f :=
  ext (by simp)

@[simp] lemma comp_intCast (n : ℤ) : f.comp (n : E.End) = n • f :=
  ext (by simp)

@[simp] lemma zero_pt (P) : (0 : E.Hom F).pt P = 0 :=
  zero_act ..

@[simp] lemma add_pt (P) : (f + g).pt P = f.pt P + g.pt P :=
  add_act ..

@[simp] lemma neg_pt (P) : (-f).pt P = -(f.pt P) :=
  neg_act ..

@[simp] lemma sub_pt (P) : (f - g).pt P = f.pt P - g.pt P :=
  sub_act ..

@[simp] lemma nsmul_pt (n : ℕ) (P) : (n • f).pt P = n • f.pt P :=
  nsmul_act ..

@[simp] lemma zsmul_pt (n : ℤ) (P) : (n • f).pt P = n • f.pt P :=
  zsmul_act ..

@[simp] lemma one_pt (P) : (1 : E.End).pt P = P :=
  one_act ..

@[simp] lemma comp_pt (g : F.Hom G) (f : E.Hom F) (P) :
    (g.comp f).pt P = g.pt (f.pt P) :=
  comp_act ..

@[simp] lemma mul_pt (f g : E.End) (P) :
    (f * g).pt P = f.pt (g.pt P) :=
  mul_act ..

@[simp] lemma natCast_pt (n : ℕ) (P) : (n : E.End).pt P = n • P :=
  natCast_act ..

@[simp] lemma intCast_pt (n : ℤ) (P) : (n : E.End).pt P = n • P :=
  intCast_act ..

@[simp] lemma ofNat_pt (n : ℕ) [n.AtLeastTwo] (P) :
    (ofNat(n) : E.End).pt P = n • P :=
  ofNat_act ..


/-! ### Change of base -/

lemma exists_map : ∃ g : (E.map i).Hom (F.map i),
    ∀ {A : Type} [CommRing A] (j : S →+* A) (P),
      g.act j P = f.act (j.comp i) P :=
  exists_of_nat (E := E.map i) (F := F.map i) (fun j P => f.act (j.comp i) P)
    (fun j => map_add (f.act (j.comp i))) (fun j P k => f.act_map (j.comp i) P k)

def map : (E.map i).Hom (F.map i) :=
  (exists_map f i).choose

lemma map_act (j : S →+* T) (P) :
    (f.map i).act j P = f.act (j.comp i) P :=
  (exists_map f i).choose_spec j P

lemma pt_map (P) : (f.map i).pt P = f.act i P :=
  map_act f i (RingHom.id _) P

lemma map_pt' (P : E.Pt) : (f.pt P).map i = (f.map i).pt (P.map i) :=
  (map_pt f i P).trans (pt_map ..).symm

lemma map_id : f.map (RingHom.id _) = f :=
  ext fun j P => map_act _ _ j P

lemma map_map (j : S →+* T) : (f.map i).map j = f.map (j.comp i) :=
  ext fun k P => (map_act _ _ k P).trans ((map_act ..).trans (map_act f (j.comp i) k P).symm)


@[simp] lemma map_zero : (0 : E.Hom F).map i = 0 :=
  ext fun j P => (map_act _ _ j P).trans
    ((zero_act (E := E) (F := F) (i := j.comp i) P).trans
      (zero_act (E := E.map i) (F := F.map i) (i := j) P).symm)

set_option maxHeartbeats 800000 in
@[simp] lemma map_add : (f + g).map i = f.map i + g.map i :=
  ext fun j P => (map_act _ _ j P).trans
    ((add_act (f := f) (g := g) (i := j.comp i) P).trans
      ((congrArg₂ (· + ·) (map_act f i j P).symm (map_act g i j P).symm).trans
        (add_act (f.map i) (g.map i) j P).symm))

@[simp] lemma map_one : (1 : E.End).map i = 1 :=
  ext fun j P => (map_act _ _ j P).trans
    ((one_act (E := E) (i := j.comp i) P).trans (one_act (i := j) P).symm)

set_option maxHeartbeats 800000 in
@[simp] lemma map_comp (g : F.Hom G) (f : E.Hom F) (i : R →+* S) :
    (g.comp f).map i = (g.map i).comp (f.map i) :=
  ext fun j P => (map_act _ _ j P).trans
    ((comp_act g f (j.comp i) P).trans
      ((congrArg (fun z : (F.map (j.comp i)).Pt => g.act (j.comp i) z)
        (map_act f i j P).symm).trans
        ((map_act g i j ((f.map i).act j P)).symm.trans
          (comp_act (g.map i) (f.map i) j P).symm)))

@[simp] lemma map_mul (f g : E.End) (i : R →+* S) :
    (f*g).map i = f.map i * g.map i :=
  map_comp ..

def mapAdd : (E.Hom F) →+ ((E.map i).Hom (F.map i)) where
  toFun f := f.map i
  map_zero' := map_zero i
  map_add' f g := map_add f g i

def mapRing : E.End →+* (E.map i).End where
  __ := mapAdd i
  map_one' := map_one i
  map_mul' f g := map_mul f g i

@[simp] lemma mapAdd_apply : mapAdd i f = f.map i := rfl
@[simp] lemma mapRing_apply (f : E.End) : mapRing i f = f.map i := rfl


@[simp] lemma map_neg : (-f).map i = -(f.map i) := _root_.map_neg (mapAdd i) f
@[simp] lemma map_sub : (f - g).map i = f.map i - g.map i := _root_.map_sub (mapAdd i) f g
@[simp] lemma map_nsmul (n : ℕ) : (n • f).map i = n • f.map i := _root_.map_nsmul (mapAdd i) n f
@[simp] lemma map_zsmul (n : ℤ) : (n • f).map i = n • f.map i := _root_.map_zsmul (mapAdd i) n f

@[simp] lemma map_natCast (n : ℕ) : (n : E.End).map i = n := _root_.map_natCast (mapRing i) n
@[simp] lemma map_intCast (n : ℤ) : (n : E.End).map i = n := _root_.map_intCast (mapRing i) n

@[simp] lemma map_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : E.End).map i = ofNat(n) :=
  map_natCast ..

@[simp] lemma map_pow (f : E.End) (n : ℕ) (i : R →+* S) :
    (f^n).map i = f.map i ^ n :=
  _root_.map_pow (mapRing i) f n


set_option maxHeartbeats 800000 in
@[reassoc] lemma bc_mor :
    E.bc i ≫ f.mor.hom = (f.map i).mor.hom ≫ F.bc i := by
  apply Scheme.Hom.ext_pt
  intro A _ x
  obtain ⟨j,P,rfl⟩ := (E.map i).exists_lift x
  rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp, bc_lift]
  have h₁ := lift_act f (j.comp i) (show (E.map (j.comp i)).Pt from P)
  have h₂ := lift_act (f.map i) j P
  rw [← h₁, ← h₂, bc_lift]
  exact congrArg (F.lift (j.comp i)) (map_act f i j P).symm

lemma pullback : IsPullback (E.bc i) (f.map i).mor.hom f.mor.hom (F.bc i) := by
  refine IsPullback.of_bot ?_ (bc_mor f i) (F.pullback i)
  simpa using E.pullback i


lemma map_injective {i : R →+* S} (hi : Function.Injective i) :
    Function.Injective (fun f : E.Hom F => f.map i) := by
  have : IsSchemeTheoreticallyDominant (Sp.map i) := dense_specMap _ hi
  have := IsSchemeTheoreticallyDominant.of_isPullback (E.pullback i).flip
  intro f g h
  change f.map i = g.map i at h
  exact mor_injective (SFT.Hom.ext (ext_of_dense F.scheme.π (by simp) (E.bc i)
    (by rw [bc_mor,bc_mor,h])))

/-! ### Transport -/

def cast {E' F'} (hE : E = E') (hF : F = F') : E'.Hom F' :=
  hE ▸ hF ▸ f

@[simp] lemma cast_refl : f.cast rfl rfl = f := rfl

variable {E' F' : EC S} (hE : E.map i = E') (hF : F.map i = F')

def mapTo : E'.Hom F' :=
  (f.map i).cast hE hF

lemma mapTo_refl : f.mapTo i rfl rfl = f.map i := rfl


lemma mapTo_act (j : S →+* T) (P) :
    (f.mapTo i hE hF).act j P =
      (f.act (j.comp i) (P.cast (by rw [← hE]; rfl))).cast (by rw [← hF]; rfl) := by
  subst E' F'
  exact map_act ..

lemma mapTo_pt (P : E.Pt) :
    (f.pt P).mapTo i hF = (f.mapTo i hE hF).pt (P.mapTo i hE) := by
  subst E' F'; exact map_pt' ..

lemma mapTo_mapTo (j : S →+* T) {E'' F''} (hE' : E'.map j = E'') (hF' : F'.map j = F'') :
    (f.mapTo i hE hF).mapTo j hE' hF' =
      f.mapTo (j.comp i) (by rw [← hE',← hE]; rfl) (by rw [← hF',← hF]; rfl) := by
  subst E' F' E'' F''
  exact map_map ..

@[simp] lemma mapTo_id : f.mapTo (RingHom.id R) rfl rfl = f := map_id _

@[simp] lemma mapTo_zero : (0 : E.Hom F).mapTo i hE hF = 0 := by
  subst E' F'; exact map_zero ..

@[simp] lemma mapTo_add : (f + g).mapTo i hE hF = f.mapTo i hE hF + g.mapTo i hE hF := by
  subst E' F'; exact map_add ..

@[simp] lemma mapTo_one : (1 : E.End).mapTo i hE hE = 1 := by
  subst E'; exact map_one ..

@[simp] lemma mapTo_mul (f g : E.End) :
    (f*g).mapTo i hE hE = f.mapTo i hE hE * g.mapTo i hE hE := by
  subst E'; exact map_mul ..

@[simp] lemma mapTo_neg : (-f).mapTo i hE hF = -(f.mapTo i hE hF) := by
  subst E' F'; exact map_neg ..

@[simp] lemma mapTo_sub : (f - g).mapTo i hE hF = f.mapTo i hE hF - g.mapTo i hE hF := by
  subst E' F'; exact map_sub ..

@[simp] lemma mapTo_nsmul (n : ℕ) : (n • f).mapTo i hE hF = n • f.mapTo i hE hF := by
  subst E' F'; exact map_nsmul ..

@[simp] lemma mapTo_zsmul (n : ℤ) : (n • f).mapTo i hE hF = n • f.mapTo i hE hF := by
  subst E' F'; exact map_zsmul ..

@[simp] lemma mapTo_natCast (n : ℕ) : (n : E.End).mapTo i hE hE = n := by
  subst E'; exact map_natCast ..

@[simp] lemma mapTo_intCast (n : ℤ) : (n : E.End).mapTo i hE hE = n := by
  subst E'; exact map_intCast ..

@[simp] lemma mapTo_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : E.End).mapTo i hE hE = ofNat(n) := by
  subst E'; exact map_ofNat ..

@[simp] lemma mapTo_pow (f : E.End) (n : ℕ) :
    (f^n).mapTo i hE hE = f.mapTo i hE hE ^ n := by
  subst E'; exact map_pow ..

lemma mapTo_comp {G'} (hG : G.map i = G') (g : F.Hom G) (f : E.Hom F) :
    (g.comp f).mapTo i hE hG = (g.mapTo i hF hG).comp (f.mapTo i hE hF) := by
  subst E' F' G'; exact map_comp ..


end Hom

instance [IsReduced R] : AlgebraicGeometry.IsReduced E.scheme.X :=
  Smooth.isReduced E.scheme.π

lemma Hom.ext_geom {k K : Type} [Field k] [Field K] [IsAlgClosed K]
    {E F : EC k} {f g : E.Hom F}
    (i : k →+* K) (h : ∀ P, f.act i P = g.act i P) : f = g :=
  Hom.mor_injective <| SFT.Hom.ext_geom (Sp.pt i) (fun x => (F.points _).injective (by
    rw [← Hom.act_points,← Hom.act_points,h]))

lemma Hom.ext_pt {K : Type} [Field K] [IsAlgClosed K]
    {E F : EC K} {f g : E.Hom F}
    (h : ∀ P, f.pt P = g.pt P) : f = g :=
  Hom.ext_geom (RingHom.id K) h

end OAI.NumberTheory.Transcendence.Modularity.EC
