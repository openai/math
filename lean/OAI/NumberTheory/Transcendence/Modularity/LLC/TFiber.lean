module

public import OAI.NumberTheory.Transcendence.Geo.Point.Residue
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Base fibers

Elementary API for fibers over Spec ℤ and their points.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

def toZ (X : Scheme.{0}) : X ⟶ Sp ℤ :=
  specZIsTerminal.from _

variable {X Y Z : Scheme.{0}} {R S T A : Type}
  [CommRing R] [CommRing S] [CommRing T] [CommRing A]

instance : Subsingleton (X ⟶ Sp ℤ) := ⟨specZIsTerminal.hom_ext⟩

@[simp, reassoc] lemma comp_toZ (f : X ⟶ Y) : f ≫ toZ Y = toZ X := Subsingleton.elim ..

def Fiber (X : Scheme.{0}) (R : Type) [CommRing R] :=
  pullback (toZ X) (toZ (Sp R))

namespace Fiber

def fst (X : Scheme.{0}) (R : Type) [CommRing R] : Fiber X R ⟶ X :=
  pullback.fst _ _

def snd (X : Scheme.{0}) (R : Type) [CommRing R] : Fiber X R ⟶ Sp R :=
  pullback.snd _ _

lemma isPullback (X : Scheme.{0}) (R : Type) [CommRing R] :
    IsPullback (fst X R) (snd X R) (toZ X) (toZ (Sp R)) :=
  .of_hasPullback _ _

lemma hom_ext {a b : Y ⟶ Fiber X R}
    (h : a ≫ fst X R = b ≫ fst X R) (k : a ≫ snd X R = b ≫ snd X R) : a = b :=
  (isPullback X R).hom_ext h k

def lift (a : Y ⟶ X) (b : Y ⟶ Sp R) : Y ⟶ Fiber X R :=
  (isPullback X R).lift a b (Subsingleton.elim ..)

@[reassoc (attr := simp)] lemma lift_fst (a : Y ⟶ X) (b : Y ⟶ Sp R) :
    lift a b ≫ fst X R = a := (isPullback X R).lift_fst ..

@[reassoc (attr := simp)] lemma lift_snd (a : Y ⟶ X) (b : Y ⟶ Sp R) :
    lift a b ≫ snd X R = b := (isPullback X R).lift_snd ..

def map (f : X ⟶ Y) (g : S →+* R) : Fiber X R ⟶ Fiber Y S :=
  lift (fst X R ≫ f) (snd X R ≫ Sp.map g)

@[reassoc (attr := simp)] lemma map_fst (f : X ⟶ Y) (g : S →+* R) :
    map f g ≫ fst Y S = fst X R ≫ f := lift_fst ..

@[reassoc (attr := simp)] lemma map_snd (f : X ⟶ Y) (g : S →+* R) :
    map f g ≫ snd Y S = snd X R ≫ Sp.map g := lift_snd ..

@[simp] lemma map_id : map (𝟙 X) (RingHom.id R) = 𝟙 _ := by
  apply hom_ext <;> simp

@[reassoc] lemma map_map (f : X ⟶ Y) (g : S →+* R) (f' : Y ⟶ Z) (g' : T →+* S) :
    map f g ≫ map f' g' = map (f ≫ f') (g.comp g') := by
  apply hom_ext <;> simp [Sp.map_comp]

variable (R) in
abbrev xmap (f : X ⟶ Y) : Fiber X R ⟶ Fiber Y R :=
  map f (RingHom.id R)

variable (X) in
abbrev bmap (g : S →+* R) : Fiber X R ⟶ Fiber X S :=
  map (𝟙 X) g

variable (R) in
@[reassoc] lemma xmap_comp (f : X ⟶ Y) (f' : Y ⟶ Z) :
    xmap R (f ≫ f') = xmap R f ≫ xmap R f' := by
  simp only [xmap, map_map, RingHom.id_comp]

variable (X) in
@[reassoc] lemma bmap_comp (g : S →+* R) (g' : T →+* S) :
    bmap X (g.comp g') = bmap X g ≫ bmap X g' := by
  rw [bmap, bmap, bmap, map_map, Category.id_comp]

@[reassoc] lemma xmap_bmap (f : X ⟶ Y) (g : S →+* R) :
    xmap R f ≫ bmap Y g = map f g := by
  simp only [xmap, bmap, map_map, RingHom.id_comp, Category.comp_id]

@[reassoc] lemma bmap_xmap (f : X ⟶ Y) (g : S →+* R) :
    bmap X g ≫ xmap S f = map f g := by
  simp only [xmap, bmap, map_map, RingHom.comp_id, Category.id_comp]

variable (R) in
lemma isPullback_xmap (f : X ⟶ Y) :
    IsPullback (xmap R f) (fst X R) (fst Y R) f := by
  refine .of_right ?_ (map_fst ..) (isPullback Y R).flip
  simpa using (isPullback X R).flip

variable (X) in
lemma isPullback_bmap (g : S →+* R) :
    IsPullback (bmap X g) (snd X R) (snd X S) (Sp.map g) := by
  refine .of_right ?_ (map_snd ..) (isPullback X S)
  simpa using isPullback X R

lemma isPullback_both (f : X ⟶ Y) (g : S →+* R) :
    IsPullback (xmap R f) (bmap X g) (bmap Y g) (xmap S f) := by
  refine .of_right ?_ ((xmap_bmap ..).trans (bmap_xmap ..).symm) (isPullback_bmap Y g).flip
  simpa using (isPullback_bmap X g).flip

section

variable (P : MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange]

lemma snd_property (X : Scheme.{0}) (R : Type) [CommRing R] :
    P (toZ X) → P (snd X R) :=
  MorphismProperty.of_isPullback (isPullback X R)

lemma xmap_property (R : Type) [CommRing R] (f : X ⟶ Y) :
    P f → P (xmap R f) :=
  MorphismProperty.of_isPullback (isPullback_xmap R f).flip

lemma bmap_property (X : Scheme.{0}) (g : S →+* R) :
    P (Sp.map g) → P (bmap X g) :=
  MorphismProperty.of_isPullback (isPullback_bmap X g).flip

end

instance [LocallyOfFiniteType (toZ X)] : LocallyOfFiniteType (snd X R) :=
  snd_property @LocallyOfFiniteType _ _ inferInstance

instance [IsProper (toZ X)] : IsProper (snd X R) :=
  snd_property @IsProper _ _ inferInstance

instance [Flat (toZ X)] : Flat (snd X R) :=
  snd_property @Flat _ _ inferInstance

instance [QuasiCompact (toZ X)] : QuasiCompact (snd X R) :=
  snd_property @QuasiCompact _ _ inferInstance

instance [IsSeparated (toZ X)] : IsSeparated (snd X R) :=
  snd_property @IsSeparated _ _ inferInstance

instance (f : X ⟶ Y) [IsFinite f] : IsFinite (xmap R f) :=
  xmap_property @IsFinite _ _ inferInstance

instance (f : X ⟶ Y) [IsClosedImmersion f] : IsClosedImmersion (xmap R f) :=
  xmap_property @IsClosedImmersion _ _ inferInstance

instance (f : X ⟶ Y) [IsOpenImmersion f] : IsOpenImmersion (xmap R f) :=
  xmap_property IsOpenImmersion _ _ inferInstance

instance (f : X ⟶ Y) [Surjective f] : Surjective (xmap R f) :=
  xmap_property @Surjective _ _ inferInstance

instance (g : S →+* R) [IsFinite (Sp.map g)] : IsFinite (bmap X g) :=
  bmap_property @IsFinite _ _ inferInstance

instance (g : S →+* R) [IsClosedImmersion (Sp.map g)] : IsClosedImmersion (bmap X g) :=
  bmap_property @IsClosedImmersion _ _ inferInstance

instance (g : S →+* R) [IsOpenImmersion (Sp.map g)] : IsOpenImmersion (bmap X g) :=
  bmap_property IsOpenImmersion _ _ inferInstance

instance (g : S →+* R) [Surjective (Sp.map g)] : Surjective (bmap X g) :=
  bmap_property @Surjective _ _ inferInstance

instance (g : S →+* R) [Flat (Sp.map g)] : Flat (bmap X g) :=
  bmap_property @Flat _ _ inferInstance

instance (g : S →+* R) [IsIso (Sp.map g)] : IsIso (bmap X g) :=
  bmap_property (MorphismProperty.isomorphisms _) _ _ inferInstance

instance [LocallyOfFiniteType (toZ X)] [JacobsonSpace (Sp R)] :
    JacobsonSpace (Fiber X R) :=
  LocallyOfFiniteType.jacobsonSpace (snd X R)

instance [LocallyOfFiniteType (toZ X)] [IsNoetherianRing R] :
    IsLocallyNoetherian (Fiber X R) :=
  LocallyOfFiniteType.isLocallyNoetherian (snd X R)

instance [QuasiCompact (toZ X)] : CompactSpace (Fiber X R) :=
  QuasiCompact.compactSpace_of_compactSpace (snd X R)

instance [IsSeparated (toZ X)] : Scheme.IsSeparated (Fiber X R) where
  isSeparated_terminal_from := by
    rw [← terminal.comp_from (snd X R)]
    infer_instance

/-! ## Points -/

lemma pt_ext {a b : (Fiber X R).pt A}
    (h : (fst X R).pt a = (fst X R).pt b) (k : (snd X R).pt a = (snd X R).pt b) :
    a = b :=
  Scheme.pt.ext (hom_ext (congrArg Scheme.pt.hom h) (congrArg Scheme.pt.hom k))

def point (x : X.pt A) (g : R →+* A) : (Fiber X R).pt A :=
  ⟨lift x.hom (Sp.map g)⟩

@[simp] lemma fst_point (x : X.pt A) (g : R →+* A) :
    (fst X R).pt (point x g) = x :=
  Scheme.pt.ext (lift_fst ..)

@[simp] lemma snd_point (x : X.pt A) (g : R →+* A) :
    (snd X R).pt (point x g) = Sp.pt g :=
  Scheme.pt.ext (lift_snd ..)

@[simp] lemma point_fst_snd (x : (Fiber X R).pt A) :
    point ((fst X R).pt x) (((snd X R).pt x).toRingHom) = x := by
  apply pt_ext <;> simp

@[simp] lemma point_map (x : X.pt S) (g : R →+* S) (a : S →+* A) :
    (point x g).map a = point (x.map a) (a.comp g) := by
  apply pt_ext <;> simp

@[simp] lemma map_point (f : X ⟶ Y) (g : S →+* R) (x : X.pt A) (a : R →+* A) :
    (map f g).pt (point x a) = point (f.pt x) (a.comp g) := by
  apply pt_ext
  · rw [← Scheme.pt.pt_comp, map_fst, Scheme.pt.pt_comp, fst_point, fst_point]
  · rw [← Scheme.pt.pt_comp, map_snd, Scheme.pt.pt_comp, snd_point, snd_point, Sp.map_pt,
      Sp.toRingHom_pt]

/-- Point from x. -/
def ofPt [IsLocalRing R] (x : X.pt R) : Fiber X R :=
  (point x (RingHom.id R)).support

@[simp] lemma fst_ofPt [IsLocalRing R] (x : X.pt R) :
    fst X R (ofPt x) = x.support := by
  rw [ofPt, ← Scheme.pt.support_pt, fst_point]

lemma map_ofPt_map [IsLocalRing R] [IsLocalRing S] (f : X ⟶ Y)
    (g : S →+* R) [IsLocalHom g] (x : X.pt S) :
    map f g (ofPt (x.map g)) = ofPt (f.pt x) := by
  simpa [ofPt, ← Scheme.pt.support_pt] using
    Scheme.pt.support_map (point (f.pt x) (RingHom.id S)) g

@[simp] lemma xmap_ofPt [IsLocalRing R] (f : X ⟶ Y) (x : X.pt R) :
    xmap R f (ofPt x) = ofPt (f.pt x) := by
  simpa using map_ofPt_map f (RingHom.id R) x

lemma bmap_ofPt_map [IsLocalRing R] [IsLocalRing S]
    (g : S →+* R) [IsLocalHom g] (x : X.pt S) :
    bmap X g (ofPt (x.map g)) = ofPt x := by
  simpa using map_ofPt_map (𝟙 X) g x

lemma bmap_equiv_ofPt [IsLocalRing R] [IsLocalRing S] (e : S ≃+* R) (x : X.pt R) :
    bmap X e.toRingHom (ofPt x) = ofPt (x.map e.symm.toRingHom) := by
  have : e.toRingHom.comp e.symm.toRingHom = RingHom.id R :=
    RingHom.ext fun r => e.apply_symm_apply r
  have he : IsLocalHom e.toRingHom := .of_surjective _ e.surjective
  simpa [this] using bmap_ofPt_map e.toRingHom (x.map e.symm.toRingHom)

@[reassoc (attr := simp)] lemma point_id_snd (x : X.pt R) :
    (point x (RingHom.id R)).hom ≫ snd X R = 𝟙 _ := by
  rw [point, lift_snd, Sp.map_id]

instance [IsSeparated (toZ X)] (x : X.pt R) :
    IsClosedImmersion (point x (RingHom.id R)).hom := by
  have : IsClosedImmersion ((point x (RingHom.id R)).hom ≫ snd X R) := by
    rw [point_id_snd]
    infer_instance
  exact .of_comp _ (snd X R)

variable {k : Type} [Field k]

lemma ofPt_injective : Function.Injective (ofPt (X := X) (R := k)) := by
  intro a b h
  exact (fst_point a _).symm.trans ((congrArg _ (Scheme.pt.rational_ext _ (snd_point a _)
    (snd_point b _) h)).trans (fst_point b _))

lemma isClosed_ofPt (x : X.pt k) : IsClosed {ofPt x} := by
  have : IsClosedImmersion (point x (RingHom.id k)).hom :=
    isClosedImmersion_of_comp_eq_id (snd X k) _ (point_id_snd x)
  have e : Set.range (point x (RingHom.id k)).hom = {ofPt x} :=
    Set.range_eq_singleton fun _ => congrArg (point x (RingHom.id k)).hom (Subsingleton.elim ..)
  rw [← e]
  exact (point x (RingHom.id k)).hom.isClosedEmbedding.isClosed_range

variable [IsAlgClosed k] [LocallyOfFiniteType (toZ X)]

lemma exists_ofPt {x : Fiber X k} (hx : IsClosed {x}) :
    ∃ a : X.pt k, ofPt a = x := by
  let y : (Fiber X k).pt k := ⟨pointOfClosedPoint (snd X k) x hx⟩
  have he : point ((fst X k).pt y) (RingHom.id k) = y :=
    Scheme.pt.ext (hom_ext (lift_fst ..) ((point_id_snd _).trans (pointOfClosedPoint_comp ..).symm))
  exact ⟨(fst X k).pt y, by rw [ofPt, he]; exact pointOfClosedPoint_apply ..⟩

lemma exists_ofPt_mem {Z : Set (Fiber X k)} (h : Z.Nonempty) (hc : IsLocallyClosed Z) :
    ∃ a : X.pt k, ofPt a ∈ Z := by
  obtain ⟨x,hx,hc⟩ := nonempty_inter_closedPoints h hc
  obtain ⟨a,rfl⟩ := exists_ofPt hc
  exact ⟨a,hx⟩

end Fiber

end OAI.NumberTheory.Transcendence.Modularity.LLC
