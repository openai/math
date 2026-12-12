module

public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart

/-! # Working via points

Yoneda for affine tests (`Scheme.Hom.ofPt`) and accompanying API, including
pullbacks and detection of mono/iso, and relative versions (`SFT.Hom.ofPt`).
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe v u
variable {X Y Z S P : Scheme.{u}}
variable {R T : Type u} [CommRing R] [CommRing T]

namespace Scheme

lemma pt.ext_local {x y : X.pt R}
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (f : R →+* A), x.map f = y.map f) :
    x = y := by
  apply pt.ext
  apply Hom.ext_local_pt
  intro A _ _ z
  obtain ⟨f, rfl⟩ := Sp.ptEquiv.symm.surjective z
  exact h f

lemma OpenCover.exists_pt (𝒰 : X.OpenCover) [IsLocalRing R] (x : X.pt R) :
    ∃ i y, (𝒰.f i).pt y = x :=
  ⟨_, _, x.pt_lift _ (𝒰.covers x.support)⟩

lemma exists_localPt_of_cover (F : ∀ {A : Type u} [CommRing A] [IsLocalRing A], X.pt A → Y.pt A)
    (𝒰 : OpenCover.{v} X)
    (h : ∀ i, ∃ f : 𝒰.X i ⟶ Y, ∀ {A : Type u} [CommRing A] [IsLocalRing A]
      (x : (𝒰.X i).pt A), f.pt x = F ((𝒰.f i).pt x)) :
    ∃ f : X ⟶ Y, ∀ {A : Type u} [CommRing A] [IsLocalRing A] (x : X.pt A), f.pt x = F x := by
  choose g hg using h
  have key (i j : 𝒰.I₀) : pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i =
      pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j := by
    apply Hom.ext_local_pt
    intro A _ _ x
    rw [pt.pt_comp, pt.pt_comp, hg, hg, ← pt.pt_comp, ← pt.pt_comp, pullback.condition]
  refine ⟨𝒰.glueMorphisms g key, ?_⟩
  intro A _ _ x
  obtain ⟨i, y, rfl⟩ := OpenCover.exists_pt 𝒰 x
  rw [← pt.pt_comp, 𝒰.ι_glueMorphisms]
  exact hg i y

section yoneda

variable (F : ∀ {A : Type u} [CommRing A], X.pt A → Y.pt A)
  (h : ∀ {A B : Type u} [CommRing A] [CommRing B] (x : X.pt A) (f : A →+* B),
    F (x.map f) = (F x).map f)
include h

private lemma exists_pt_affine (p : Sp R ⟶ X) :
    ∃ f : Sp R ⟶ Y, ∀ {A : Type u} [CommRing A] (x : (Sp R).pt A),
      f.pt x = F (p.pt x) := by
  refine ⟨(F ⟨p⟩).hom, ?_⟩
  intro A _ x
  obtain ⟨g, rfl⟩ := Sp.ptEquiv.symm.surjective x
  exact (h ⟨p⟩ g).symm

lemma exists_hom_of_pt :
    ∃ f : X ⟶ Y, ∀ {A : Type u} [CommRing A] (x : X.pt A), f.pt x = F x := by
  obtain ⟨f, hf⟩ := exists_localPt_of_cover (fun x => F x) X.affineCover (by
    intro i
    obtain ⟨f, hf⟩ := exists_pt_affine F h (X.affineCover.f i)
    exact ⟨f, fun x => hf x⟩)
  refine ⟨f, ?_⟩
  intro A _ x
  apply pt.ext_local
  intro B _ _ g
  rw [← h, ← pt.pt_map]
  exact hf _

/-- Construct a scheme morphism from a natural operation on affine points. -/
def Hom.ofPt : X ⟶ Y := (exists_hom_of_pt F h).choose

@[simp] lemma Hom.ofPt_pt (x : X.pt R) : (Hom.ofPt F h).pt x = F x :=
  (exists_hom_of_pt F h).choose_spec x

end yoneda

namespace Hom

lemma mono_of_localPt (f : X ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A], Function.Injective (f.pt : X.pt A → _)) :
    Mono f := by
  constructor
  intro Z g k eq
  apply ext_local_pt
  intro A _ _ z
  apply h
  rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, eq]

lemma mono_of_pt (f : X ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A], Function.Injective (f.pt : X.pt A → _)) : Mono f :=
  f.mono_of_localPt (fun e => h e)

lemma pt_bijective (f : X ⟶ Y) [IsIso f] :
    Function.Bijective (f.pt : X.pt R → _) := by
  refine ⟨f.pt_injective, fun y => ⟨(inv f).pt y, ?_⟩⟩
  rw [← Scheme.pt.pt_comp, IsIso.inv_hom_id, Scheme.pt.pt_id]

/-- Lift a map through a mono if every affine point lies in its range. -/
lemma lifts_of_pt (f : X ⟶ Y) [Mono f] (g : Z ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A] (z : Z.pt A), g.pt z ∈ Set.range f.pt) :
    ∃ l : Z ⟶ X, l ≫ f = g := by
  choose l hl using @h

  obtain ⟨k, hk⟩ := exists_hom_of_pt l (by
    intro A B _ _ z t
    apply f.pt_injective
    simp only [hl, Scheme.pt.pt_map])
  refine ⟨k, ext_pt _ _ ?_⟩
  intro A _ z
  rw [Scheme.pt.pt_comp, hk, hl]

lemma isIso_of_pt (f : X ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A], Function.Bijective (f.pt : X.pt A → _)) :
    IsIso f := by
  have := f.mono_of_pt (fun e => h.injective e)
  obtain ⟨g, hg⟩ := f.lifts_of_pt (𝟙 _) (fun _ => h.surjective _)
  exact ⟨⟨g, (cancel_mono f).mp (by rw [Category.assoc, hg, Category.comp_id,
    Category.id_comp]), hg⟩⟩

end Hom

end Scheme

end AlgebraicGeometry

open AlgebraicGeometry

namespace CategoryTheory.IsPullback

universe u
variable {P X Y S : Scheme.{u}} {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
variable {R : Type u} [CommRing R]

lemma pt_comm (h : IsPullback p q f g) (x : P.pt R) :
    f.pt (p.pt x) = g.pt (q.pt x) := by
  rw [← Scheme.pt.pt_comp, h.w, Scheme.pt.pt_comp]

lemma pt_ext (h : IsPullback p q f g) {x y : P.pt R}
    (hp : p.pt x = p.pt y) (hq : q.pt x = q.pt y) : x = y :=
  Scheme.pt.ext (h.hom_ext (congrArg Scheme.pt.hom hp) (congrArg Scheme.pt.hom hq))

def ptLift (h : IsPullback p q f g) (x : X.pt R) (y : Y.pt R)
    (e : f.pt x = g.pt y) : P.pt R :=
  ⟨h.lift x.hom y.hom (congrArg Scheme.pt.hom e)⟩

@[simp] lemma ptLift_fst (h : IsPullback p q f g) (x : X.pt R) (y : Y.pt R)
    (e : f.pt x = g.pt y) : p.pt (h.ptLift x y e) = x :=
  Scheme.pt.ext (h.lift_fst ..)

@[simp] lemma ptLift_snd (h : IsPullback p q f g) (x : X.pt R) (y : Y.pt R)
    (e : f.pt x = g.pt y) : q.pt (h.ptLift x y e) = y :=
  Scheme.pt.ext (h.lift_snd ..)

lemma lift_pt_bijective {P' : Scheme.{u}} {p' : P' ⟶ X} {q' : P' ⟶ Y}
    (h : IsPullback p q f g) (w : p' ≫ f = q' ≫ g)
    (inj : ∀ {z z' : P'.pt R}, p'.pt z = p'.pt z' → q'.pt z = q'.pt z' → z = z')
    (surj : ∀ (x : X.pt R) (y : Y.pt R), f.pt x = g.pt y →
      ∃ z, p'.pt z = x ∧ q'.pt z = y) :
    Function.Bijective ((h.lift p' q' w).pt : P'.pt R → _) := by
  have hp (z : P'.pt R) : p.pt ((h.lift p' q' w).pt z) = p'.pt z := by
    rw [← Scheme.pt.pt_comp, h.lift_fst]
  have hq (z : P'.pt R) : q.pt ((h.lift p' q' w).pt z) = q'.pt z := by
    rw [← Scheme.pt.pt_comp, h.lift_snd]
  constructor
  · intro z z' e
    exact inj (by rw [← hp, ← hp, e]) (by rw [← hq, ← hq, e])
  · intro z
    obtain ⟨t, ht, ht'⟩ := surj _ _ (h.pt_comm z)
    exact ⟨t, h.pt_ext ((hp t).trans ht) ((hq t).trans ht')⟩

lemma of_pt (w : p ≫ f = q ≫ g)
    (inj : ∀ {R : Type u} [CommRing R] {z z' : P.pt R},
      p.pt z = p.pt z' → q.pt z = q.pt z' → z = z')
    (surj : ∀ {R : Type u} [CommRing R] (x : X.pt R) (y : Y.pt R),
      f.pt x = g.pt y → ∃ z, p.pt z = x ∧ q.pt z = y) :
    IsPullback p q f g := by
  have h := of_hasPullback f g
  have : IsIso (h.lift p q w) := Scheme.Hom.isIso_of_pt _ (by
    intro R _
    exact h.lift_pt_bijective w inj surj)
  exact of_iso_pullback ⟨w⟩ (asIso (h.lift p q w)) (h.lift_fst ..) (h.lift_snd ..)

end CategoryTheory.IsPullback

namespace AlgebraicGeometry.SFT

universe u
variable {S T : Scheme.{u}} {X Y Z W : SFT S}
variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
variable {s : S.pt A}

lemma Hom.ext_local_pt (f g : X ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A]
      {s : S.pt A} (x : X.pt s), f.pt x = g.pt x) : f = g :=
  Hom.ext (Scheme.Hom.ext_local_pt _ _ (fun x => congrArg Subtype.val (h ⟨x, rfl⟩)))

lemma Hom.ext_pt (f g : X ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A] {s : S.pt A} (x : X.pt s), f.pt x = g.pt x) :
    f = g :=
  f.ext_local_pt g h

/-- Map on relative points along a ring map. -/
def pt.map (x : X.pt s) (f : A →+* B) : X.pt (s.map f) :=
  ⟨x.val.map f, by rw [Scheme.pt.pt_map, x.property]⟩

@[simp] lemma pt.map_val (x : X.pt s) (f : A →+* B) :
    (x.map f).val = x.val.map f := rfl

/-- Transport to specified equal fiber. -/
def pt.cast (x : X.pt s) {t : S.pt A} (e : s = t) : X.pt t := ⟨x.val, x.property.trans e⟩

@[simp] lemma pt.cast_val (x : X.pt s) {t : S.pt A} (e : s = t) : (x.cast e).val = x.val := rfl

lemma pt.cast_rfl (x : X.pt s) : x.cast rfl = x := rfl

lemma pt.map_id (x : X.pt s) :
    (x.map (RingHom.id A)).cast s.map_id = x :=
  Subtype.ext x.val.map_id

lemma pt.map_map (x : X.pt s) (f : A →+* B) (g : B →+* C) :
    ((x.map f).map g).cast (s.map_map f g) = x.map (g.comp f) :=
  Subtype.ext (x.val.map_map f g)

@[simp] lemma Hom.pt_map (f : X ⟶ Y) (x : X.pt s) (g : A →+* B) :
    f.pt (x.map g) = (f.pt x).map g :=
  Subtype.ext (Scheme.pt.pt_map ..)

lemma Hom.pt_cast (f : X ⟶ Y) (x : X.pt s) {t : S.pt A} (e : s = t) :
    f.pt (x.cast e) = (f.pt x).cast e := rfl

lemma fiberwise_congr (F : ∀ {s : S.pt A}, X.pt s → Y.pt s)
    {t : S.pt A} {x : X.pt s} {y : X.pt t} (e : x.val = y.val) :
    (F x).val = (F y).val := by
  obtain rfl : s = t := x.property.symm.trans ((congrArg _ e).trans y.property)
  rw [Subtype.ext e]

section yoneda

variable (F : ∀ {A : Type u} [CommRing A] {s : S.pt A}, X.pt s → Y.pt s)
  (h : ∀ {A B : Type u} [CommRing A] [CommRing B] {s : S.pt A}
      (x : X.pt s) (f : A →+* B), F (x.map f) = (F x).map f)
include h

lemma exists_hom_of_pt :
    ∃ f : X ⟶ Y, ∀ {A : Type u} [CommRing A] {s : S.pt A} (x : X.pt s),
      f.pt x = F x := by
  obtain ⟨f, hf⟩ := Scheme.exists_hom_of_pt (fun x => (F ⟨x, rfl⟩).val) (by
    intro A B _ _ x g
    exact (fiberwise_congr F rfl).trans
      (congrArg Subtype.val (h ⟨x, rfl⟩ g)))
  have e : f ≫ Y.π = X.π := by
    apply Scheme.Hom.ext_pt
    intro A _ x
    rw [Scheme.pt.pt_comp, hf]
    exact (F _).property
  exact ⟨⟨f, e⟩, fun x =>
    Subtype.ext ((hf x.val).trans (fiberwise_congr F rfl))⟩

def Hom.ofPt : X ⟶ Y := (exists_hom_of_pt F h).choose

@[simp] lemma Hom.ofPt_pt (x : X.pt s) : (Hom.ofPt F h).pt x = F x :=
  (exists_hom_of_pt F h).choose_spec x

end yoneda

lemma Hom.pt_bijective (f : X ⟶ Y) [IsIso f] :
    Function.Bijective (f.pt : X.pt s → _) := by
  have e (x : X.pt s) : (inv f).pt (f.pt x) = x := by
    rw [← pt_comp, IsIso.hom_inv_id, pt_id]
  refine ⟨Function.LeftInverse.injective e, fun y => ⟨(inv f).pt y, ?_⟩⟩
  rw [← pt_comp, IsIso.inv_hom_id, pt_id]

lemma Hom.injective_pt_of_fiberwise (f : X ⟶ Y)
    (h : ∀ s : S.pt A, Function.Injective (f.pt : X.pt s → _)) :
    Function.Injective (f.hom.pt : X.X.pt A → _) := by
  intro x y e
  have hy : X.π.pt y = X.π.pt x := by rw [← f.pt_over, ← f.pt_over, e]
  exact congrArg Subtype.val
    (h _ (a₁ := ⟨x, rfl⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext e))

lemma Hom.surjective_pt_of_fiberwise (f : X ⟶ Y)
    (h : ∀ s : S.pt A, Function.Surjective (f.pt : X.pt s → _)) :
    Function.Surjective (f.hom.pt : X.X.pt A → _) := by
  intro y
  obtain ⟨x, hx⟩ := h _ ⟨y, rfl⟩
  exact ⟨_, congrArg Subtype.val hx⟩

lemma Hom.bijective_pt_of_fiberwise (f : X ⟶ Y)
    (h : ∀ s : S.pt A, Function.Bijective (f.pt : X.pt s → _)) :
    Function.Bijective (f.hom.pt : X.X.pt A → _) :=
  ⟨f.injective_pt_of_fiberwise (fun s => (h s).injective),
    f.surjective_pt_of_fiberwise (fun s => (h s).surjective)⟩

lemma Hom.isIso_of_pt (f : X ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A] (s : S.pt A), Function.Bijective (f.pt : X.pt s → _)) :
    IsIso f :=
  have := f.hom.isIso_of_pt (by intro _ _; exact f.bijective_pt_of_fiberwise h)
  isIso_of_hom f

def basePt (s : S.pt A) : (base S).pt s := ⟨s, Scheme.pt.pt_id _⟩

lemma basePt_unique (x : (base S).pt s) : x = basePt s :=
  Subtype.ext ((Scheme.pt.pt_id _).symm.trans x.property)

instance : Subsingleton ((base S).pt s) :=
  ⟨fun x y => (basePt_unique x).trans (basePt_unique y).symm⟩

def pairPt (x : X.pt s) (y : Y.pt s) : (X.prod Y).pt s :=
  ⟨(prod_pb X Y).ptLift x.val y.val (x.property.trans y.property.symm), by
    rw [← (fst _ _).pt_over, (prod_pb X Y).ptLift_fst]
    exact x.property⟩

@[simp] lemma fst_pairPt (x : X.pt s) (y : Y.pt s) :
    (fst _ _).pt (pairPt x y) = x :=
  Subtype.ext ((prod_pb X Y).ptLift_fst _ _ (x.property.trans y.property.symm))

@[simp] lemma snd_pairPt (x : X.pt s) (y : Y.pt s) :
    (snd _ _).pt (pairPt x y) = y :=
  Subtype.ext ((prod_pb X Y).ptLift_snd _ _ (x.property.trans y.property.symm))

lemma prod_pt_ext {x y : (X.prod Y).pt s} (h : (fst _ _).pt x = (fst _ _).pt y)
    (k : (snd _ _).pt x = (snd _ _).pt y) : x = y :=
  Subtype.ext ((prod_pb X Y).pt_ext (congrArg Subtype.val h) (congrArg Subtype.val k))

@[simp] lemma pairPt_fst_snd (x : (X.prod Y).pt s) :
    pairPt ((fst _ _).pt x) ((snd _ _).pt x) = x :=
  prod_pt_ext (fst_pairPt ..) (snd_pairPt ..)

@[simp] lemma pair_pt (f : X ⟶ Y) (g : X ⟶ Z) (x : X.pt s) :
    (pair f g).pt x = pairPt (f.pt x) (g.pt x) := by
  apply prod_pt_ext
  · rw [fst_pairPt, ← pt_comp, pair_fst]
  · rw [snd_pairPt, ← pt_comp, pair_snd]

@[simp] lemma prodMap_pt (f : X ⟶ Y) (g : Z ⟶ W) (x : (X.prod Z).pt s) :
    (prodMap f g).pt x = pairPt (f.pt ((fst _ _).pt x)) (g.pt ((snd _ _).pt x)) := by
  simp [prodMap]

lemma map_pairPt (x : X.pt s) (y : Y.pt s) (f : A →+* B) :
    (pairPt x y).map f = pairPt (x.map f) (y.map f) := by
  apply prod_pt_ext <;> simp

def prodPtEquiv (X Y : SFT S) (s : S.pt A) :
    (X.prod Y).pt s ≃ X.pt s × Y.pt s where
  toFun x := ((fst _ _).pt x, (snd _ _).pt x)
  invFun p := pairPt p.1 p.2
  left_inv := pairPt_fst_snd
  right_inv _ := Prod.ext (fst_pairPt ..) (snd_pairPt ..)

namespace Cart

variable {u : S ⟶ T} {X' Y' : SFT T}

def pt (a : Cart u X X') (x : X.pt s) : X'.pt (u.pt s) :=
  ⟨a.hom.pt x.val, by rw [a.pb.pt_comm, x.property]⟩

lemma pt_val (a : Cart u X X') (x : X.pt s) : (a.pt x).val = a.hom.pt x.val := rfl

lemma pt_bijective (a : Cart u X X') : Function.Bijective (a.pt : X.pt s → _) := by
  constructor
  · intro x y h
    exact Subtype.ext (a.pb.pt_ext (congrArg Subtype.val h)
      (x.property.trans y.property.symm))
  · intro y
    exact ⟨⟨a.pb.ptLift y.val s y.property, a.pb.ptLift_snd ..⟩,
      Subtype.ext (a.pb.ptLift_fst _ _ y.property)⟩

def ptEquiv (a : Cart u X X') (s : S.pt A) : X.pt s ≃ X'.pt (u.pt s) :=
  Equiv.ofBijective _ a.pt_bijective

def ptEquiv' (a : Cart u X X') {t : T.pt A} (h : u.pt s = t) : X.pt s ≃ X'.pt t :=
  Equiv.ofBijective (fun x => (a.pt x).cast h) (by subst t; exact a.pt_bijective)

lemma Comm.pt {a : Cart u X X'} {b : Cart u Y Y'}
    {f : X ⟶ Y} {g : X' ⟶ Y'} (h : a.Comm b f g) (x : X.pt s) :
    b.pt (f.pt x) = g.pt (a.pt x) :=
  Subtype.ext (h.pb.pt_comm x.val).symm

lemma pt_map (a : Cart u X X') (x : X.pt s) (g : A →+* B) :
    a.pt (x.map g) = ((a.pt x).map g).cast (Scheme.pt.pt_map u s g).symm :=
  Subtype.ext (Scheme.pt.pt_map ..)

@[simp] lemma prod_pt (a : Cart u X X') (b : Cart u Y Y') (x : (X.prod Y).pt s) :
    (a.prod b).pt x = pairPt (a.pt ((fst _ _).pt x)) (b.pt ((snd _ _).pt x)) := by
  rw [(a.comm_fst b).pt, (a.comm_snd b).pt, pairPt_fst_snd]

lemma comp_pt {U : Scheme.{u}} {v : T ⟶ U} {Z : SFT U}
    (a : Cart u X X') (b : Cart v X' Z) (x : X.pt s) :
    (a.comp b).pt x = (b.pt (a.pt x)).cast (Scheme.pt.pt_comp ..).symm :=
  Subtype.ext (Scheme.pt.pt_comp ..)

end Cart

lemma baseChange_pt {X Y : SFT T} (f : X ⟶ Y) (u : S ⟶ T)
    (x : (X.baseChange u).pt s) :
    (Y.cart u).pt ((f.baseChange u).pt x) = f.pt ((X.cart u).pt x) :=
  (comm_baseChange f u).pt x

end AlgebraicGeometry.SFT
