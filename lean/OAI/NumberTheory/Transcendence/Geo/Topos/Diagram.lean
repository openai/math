module

public import OAI.NumberTheory.Transcendence.Geo.Topos.CxSh

/-!
# Diagrams of sites, with coefficient systems

Package (J)-diagrams of sites, coefficient systems on them (`CxSh` on
each site, with arrows **backwards** along the site maps), and maps between
these. No cartesianness conditions.

* `Sites J`, arrows natural in (J) called `Map`.
* `Coeffs S` on fixed `S : Sites J`. Two kinds of arrows:
  * `Coeffs.Arrow A B` over an arbitrary geometric map **from B's
    diagram to A's diagram**, just consisting of `CxSh.Arrow`s
    satisfying naturality.
  * `Coeffs.Hom A B` when both live over `S`, for vertical arrows,
    i.e. those covering the identity.
* Composition `g.comp f` = first `f`, then `g`.
* All allow restriction along `I ⥤ J`, by `pre`.
* Constant coefficients.
-/

@[expose] public section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence

universe u v

/-- A diagram of sites. -/
structure Sites (J : Type*) [Category* J] where
  obj : J → Site.{u}
  map {i j : J} (f : i ⟶ j) : Geom (obj i) (obj j)
  map_id (i) : map (𝟙 i) = .id _
  map_comp {i j k} (f : i ⟶ j) (g : j ⟶ k) :
    map (f ≫ g) = (map g).comp (map f)

variable {J I : Type*} [Category* J] [Category* I]

namespace Sites

attribute [simp] map_id

@[ext]
structure Map (S : Sites J) (T : Sites J) where
  app (i) : Geom (S.obj i) (T.obj i)
  naturality {i j} (f : i ⟶ j) :
    (T.map f).comp (app i) = (app j).comp (S.map f)

variable {S : Sites J} {T : Sites J} {R : Sites J} {Q : Sites J}

namespace Map

def id (S : Sites J) : S.Map S where
  app _ := .id _
  naturality _ := by simp

def comp (β : T.Map R) (α : S.Map T) : S.Map R where
  app i := (β.app i).comp (α.app i)
  naturality f := by
    rw [← Geom.comp_assoc, β.naturality, Geom.comp_assoc, α.naturality, ← Geom.comp_assoc]

@[simp] lemma id_app (i) : (id S).app i = .id _ := rfl

@[simp] lemma comp_app (β : T.Map R) (α : S.Map T) (i) :
    (β.comp α).app i = (β.app i).comp (α.app i) := rfl

@[simp] lemma id_comp (α : S.Map T) : (id T).comp α = α := by ext i; simp

@[simp] lemma comp_id (α : S.Map T) : α.comp (id S) = α := by ext i; simp

lemma comp_assoc (γ : R.Map Q) (β : T.Map R) (α : S.Map T) :
    (γ.comp β).comp α = γ.comp (β.comp α) := by
  ext i; exact Geom.comp_assoc ..

end Map

/-- Restriction of diagrams. -/
@[implicit_reducible]
def pre (S : Sites J) (F : I ⥤ J) : Sites I where
  obj i := S.obj (F.obj i)
  map f := S.map (F.map f)
  map_id _ := by rw [F.map_id, S.map_id]
  map_comp _ _ := by rw [F.map_comp, S.map_comp]

lemma pre_obj (S : Sites J) (F : I ⥤ J) (i) : (S.pre F).obj i = S.obj (F.obj i) := rfl

lemma pre_map (S : Sites J) (F : I ⥤ J) {i j} (f : i ⟶ j) :
    (S.pre F).map f = S.map (F.map f) := rfl

@[implicit_reducible]
def Map.pre (α : S.Map T) (F : I ⥤ J) : (S.pre F).Map (T.pre F) where
  app i := α.app (F.obj i)
  naturality f := α.naturality (F.map f)

lemma Map.pre_app (α : S.Map T) (F : I ⥤ J) (i) :
    (α.pre F).app i = α.app (F.obj i) := rfl

def preMap (S : Sites J) {F G : I ⥤ J} (η : F ⟶ G) : (S.pre F).Map (S.pre G) where
  app i := S.map (η.app i)
  naturality f := by rw [pre_map, pre_map, ← S.map_comp, ← η.naturality, S.map_comp]

lemma preMap_app (S : Sites J) {F G : I ⥤ J} (η : F ⟶ G) (i) :
    (S.preMap η).app i = S.map (η.app i) := rfl

@[simp] lemma preMap_id (S : Sites J) (F : I ⥤ J) :
    S.preMap (𝟙 F) = .id _ := by ext i; exact S.map_id _

lemma preMap_comp (S : Sites J) {F G H : I ⥤ J} (η : F ⟶ G) (θ : G ⟶ H) :
    S.preMap (η ≫ θ) = (S.preMap θ).comp (S.preMap η) := by ext i; exact S.map_comp _ _

end Sites

open CxSh.Arrow (ofHom)

/-- Coefficients (complexes of abelian sheaves) on a diagram of sites.
Composition is formulated using total arrows so missing definitional
equalities of bases aren't an issue. See also `Coeffs.map`. -/
structure Coeffs (S : Sites.{u} J) where
  obj (i : J) : CxSh.{u,v} (S.obj i)
  move {i j : J} (f : i ⟶ j) : ((S.map f).pullCx (obj j)).Hom (obj i)
  move_id (i : J) : ofHom _ (move (𝟙 i)) = .id _
  move_comp {i j k} (f : i ⟶ j) (g : j ⟶ k) :
    ofHom _ (move (f ≫ g)) = (ofHom _ (move f)).comp (ofHom _ (move g))

namespace Coeffs

variable {S : Sites J} {T : Sites J} {R : Sites J} {Q : Sites J}

@[implicit_reducible]
def atPt (A : Coeffs S) {i j} (f : i ⟶ j) (p) :
    (A.obj j).stalk (S.map f p) ⟶ₖ (A.obj i).stalk p :=
  (A.move f).app p

@[implicit_reducible]
def map (A : Coeffs S) {i j} (f : i ⟶ j) : (A.obj j).Arrow (A.obj i) where
  base := S.map f
  app := A.atPt f
  map := (A.move f).map

lemma map_base (A : Coeffs S) {i j} (f : i ⟶ j) :
    (A.map f).base = S.map f := rfl

lemma map_app (A : Coeffs S) {i j} (f : i ⟶ j) (p) :
    (A.map f).app p = A.atPt f p := rfl

@[simp] lemma map_id (A : Coeffs S) (i) : A.map (𝟙 i) = .id _ := A.move_id i

lemma map_comp (A : Coeffs S) {i j k} (f : i ⟶ j) (g : j ⟶ k) :
    A.map (f ≫ g) = (A.map f).comp (A.map g) :=
  A.move_comp ..

@[ext]
structure Arrow (A : Coeffs S) (B : Coeffs T) where
  app (i : J) : (A.obj i).Arrow (B.obj i)
  naturality {i j : J} (f : i ⟶ j) :
    (B.map f).comp (app j) = (app i).comp (A.map f)

namespace Arrow

variable {A : Coeffs S} {B : Coeffs T} {C : Coeffs R} {D : Coeffs Q}

def base (α : A.Arrow B) : T.Map S where
  app i := (α.app i).base
  naturality f := congrArg CxSh.Arrow.base (α.naturality f).symm

lemma base_app (α : A.Arrow B) (i) : α.base.app i = (α.app i).base := rfl

def id (A : Coeffs S) : A.Arrow A where
  app i := .id _
  naturality _ := by simp

def comp (β : B.Arrow C) (α : A.Arrow B) : A.Arrow C where
  app i := (β.app i).comp (α.app i)
  naturality f := by
    rw [← CxSh.Arrow.comp_assoc, β.naturality, CxSh.Arrow.comp_assoc, α.naturality,
      ← CxSh.Arrow.comp_assoc]

@[simp] lemma id_app (i) : (id A).app i = .id _ := rfl

@[simp] lemma comp_app (β : B.Arrow C) (α : A.Arrow B) (i) :
    (β.comp α).app i = (β.app i).comp (α.app i) := rfl

@[simp] lemma id_base : (id A).base = .id _ := rfl

@[simp] lemma comp_base (β : B.Arrow C) (α : A.Arrow B) :
    (β.comp α).base = α.base.comp β.base := rfl

@[simp] lemma id_comp (α : A.Arrow B) : (id B).comp α = α := by ext i; simp

@[simp] lemma comp_id (α : A.Arrow B) : α.comp (id A) = α := by ext i; simp

lemma comp_assoc (γ : C.Arrow D) (β : B.Arrow C) (α : A.Arrow B) :
    (γ.comp β).comp α = γ.comp (β.comp α) := by ext i; exact CxSh.Arrow.comp_assoc ..

end Arrow

/-- A morphism over the identity. -/
structure Hom (A : Coeffs S) (B : Coeffs S) where
  app (i : J) : (A.obj i).Hom (B.obj i)
  commute {i j : J} (f : i ⟶ j) (p : (S.obj i).pt) :
    (B.atPt f p).comp ((app j).app (S.map f p)) =
      ((app i).app p).comp (A.atPt f p)

namespace Hom

variable {A : Coeffs S} {B : Coeffs S} {C : Coeffs S} {D : Coeffs S}

lemma app_injective : Function.Injective (app : A.Hom B → _) := by
  rintro ⟨⟩ ⟨⟩ e; cases e; rfl

@[ext] lemma ext {α β : A.Hom B} (h : ∀ i, α.app i = β.app i) : α = β :=
  app_injective (funext h)

lemma naturality (α : A.Hom B) {i j : J} (f : i ⟶ j) :
    (B.map f).comp (α.app j).arrow = (α.app i).arrow.comp (A.map f) :=
  CxSh.Arrow.ext ((Geom.id_comp (S.map f)).trans (Geom.comp_id _).symm) fun p =>
    heq_of_eq (α.commute f p)

def arrow (α : A.Hom B) : A.Arrow B where
  app i := (α.app i).arrow
  naturality f := α.naturality f

@[simp] lemma arrow_app (α : A.Hom B) (i) : α.arrow.app i = (α.app i).arrow := rfl

@[simp] lemma arrow_base (α : A.Hom B) : α.arrow.base = .id _ := rfl

def id (A : Coeffs S) : A.Hom A where
  app _ := .id _
  commute _ _ := rfl

def comp (β : B.Hom C) (α : A.Hom B) : A.Hom C where
  app i := (β.app i).comp (α.app i)
  commute f p := by
    rw [CxSh.Hom.comp_app, ← Cx.Hom.comp_assoc, β.commute,
      Cx.Hom.comp_assoc, α.commute]
    rfl

@[simp] lemma id_app (i) : (id A).app i = .id _ := rfl

@[simp] lemma comp_app (β : B.Hom C) (α : A.Hom B) (i) :
    (β.comp α).app i = (β.app i).comp (α.app i) := rfl

@[simp] lemma id_arrow : (id A).arrow = .id _ := rfl

@[simp] lemma comp_arrow (β : B.Hom C) (α : A.Hom B) :
    (β.comp α).arrow = β.arrow.comp α.arrow := by ext i; exact CxSh.Hom.comp_arrow ..

@[simp] lemma id_comp (α : A.Hom B) : (id B).comp α = α := rfl
@[simp] lemma comp_id (α : A.Hom B) : α.comp (id A) = α := rfl

lemma comp_assoc (γ : C.Hom D) (β : B.Hom C) (α : A.Hom B) :
    (γ.comp β).comp α = γ.comp (β.comp α) := rfl

lemma commute_apply (α : A.Hom B) {i j : J} (f : i ⟶ j) (p) (k : ℤ) (x) :
    (B.atPt f p).f k (((α.app j).app (S.map f p)).f k x) =
      ((α.app i).app p).f k ((A.atPt f p).f k x) :=
  congrArg (fun g => g.f k x) (α.commute f p)

instance : Zero (A.Hom B) :=
  ⟨⟨0, fun _ _ => by simp⟩⟩

instance : Add (A.Hom B) :=
  ⟨fun f g => ⟨f.app + g.app, fun _ _ => by ext; simp [commute_apply]⟩⟩

instance : Neg (A.Hom B) :=
  ⟨fun f => ⟨-f.app, fun _ _ => by ext; simp [commute_apply]⟩⟩

instance : Sub (A.Hom B) :=
  ⟨fun f g => ⟨f.app - g.app, fun _ _ => by ext; simp [commute_apply]⟩⟩

instance : SMul ℕ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ => by ext; simp [commute_apply]⟩⟩

instance : SMul ℤ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ => by ext; simp [commute_apply]⟩⟩

instance : AddCommGroup (A.Hom B) :=
  Function.Injective.addCommGroup app app_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma zero_app (i) : (0 : A.Hom B).app i = 0 := rfl
@[simp] lemma add_app (α β : A.Hom B) (i) : (α + β).app i = α.app i + β.app i := rfl
@[simp] lemma neg_app (α : A.Hom B) (i) : (-α).app i = -α.app i := rfl
@[simp] lemma sub_app (α β : A.Hom B) (i) : (α - β).app i = α.app i - β.app i := rfl
@[simp] lemma nsmul_app (n : ℕ) (α : A.Hom B) (i) : (n • α).app i = n • α.app i := rfl
@[simp] lemma zsmul_app (n : ℤ) (α : A.Hom B) (i) : (n • α).app i = n • α.app i := rfl

def Qiso (α : A.Hom B) : Prop := ∀ i, (α.app i).Qiso

end Hom

@[implicit_reducible]
def pre (A : Coeffs S) (F : I ⥤ J) : Coeffs (S.pre F) where
  obj i := A.obj (F.obj i)
  move f := A.move (F.map f)
  move_id i := by
    change A.map (F.map (𝟙 i)) = .id _
    rw [F.map_id, A.map_id]
  move_comp f g := by
    change A.map (F.map (f ≫ g)) = _
    rw [F.map_comp]; exact A.map_comp ..

lemma pre_obj (A : Coeffs S) (F : I ⥤ J) (i) : (A.pre F).obj i = A.obj (F.obj i) := rfl

lemma pre_map (A : Coeffs S) (F : I ⥤ J) {i j} (f : i ⟶ j) :
    (A.pre F).map f = A.map (F.map f) := rfl

@[implicit_reducible]
def Arrow.pre {A : Coeffs S} {B : Coeffs T} (α : A.Arrow B) (F : I ⥤ J) :
    (A.pre F).Arrow (B.pre F) where
  app i := α.app (F.obj i)
  naturality f := α.naturality (F.map f)

lemma Arrow.pre_app {A : Coeffs S} {B : Coeffs T} (α : A.Arrow B) (F : I ⥤ J) (i) :
    (α.pre F).app i = α.app (F.obj i) := rfl

@[simp] lemma Arrow.pre_base {A : Coeffs S} {B : Coeffs T} (α : A.Arrow B) (F : I ⥤ J) :
    (α.pre F).base = α.base.pre F := rfl

@[implicit_reducible]
def Hom.pre {A : Coeffs S} {B : Coeffs S} (α : A.Hom B) (F : I ⥤ J) :
    (A.pre F).Hom (B.pre F) where
  app i := α.app (F.obj i)
  commute f := α.commute (F.map f)

lemma Hom.pre_app {A : Coeffs S} {B : Coeffs S} (α : A.Hom B) (F : I ⥤ J) (i) :
    (α.pre F).app i = α.app (F.obj i) := rfl

@[simp] lemma Hom.pre_arrow {A : Coeffs S} {B : Coeffs S} (α : A.Hom B) (F : I ⥤ J) :
    (α.pre F).arrow = α.arrow.pre F := rfl

def preMap (A : Coeffs S) {F G : I ⥤ J} (η : F ⟶ G) :
    (A.pre G).Arrow (A.pre F) where
  app i := A.map (η.app i)
  naturality f := by rw [pre_map, pre_map, ← A.map_comp, η.naturality, A.map_comp]

lemma preMap_app (A : Coeffs S) {F G : I ⥤ J} (η : F ⟶ G) (i) :
    (A.preMap η).app i = A.map (η.app i) := rfl

@[simp] lemma preMap_base (A : Coeffs S) {F G : I ⥤ J} (η : F ⟶ G) :
    (A.preMap η).base = S.preMap η := rfl

@[simp] lemma preMap_id (A : Coeffs S) (F : I ⥤ J) :
    A.preMap (𝟙 F) = .id _ := by ext i; exact A.map_id _

lemma preMap_comp (A : Coeffs S) {F G H : I ⥤ J} (η : F ⟶ G) (θ : G ⟶ H) :
    A.preMap (η ≫ θ) = (A.preMap η).comp (A.preMap θ) := by ext i; exact A.map_comp ..

lemma Arrow.pre_naturality {A : Coeffs S} {B : Coeffs T} (α : A.Arrow B)
    {F G : I ⥤ J} (η : F ⟶ G) :
    (B.preMap η).comp (α.pre G) = (α.pre F).comp (A.preMap η) := by
  ext i; exact α.naturality _

@[implicit_reducible]
def const (S : Sites J) (X : Cx) : Coeffs S where
  obj i := .const (S.obj i) X
  move f := (CxSh.Arrow.const (S.map f) (.id X)).hom
  move_id i := CxSh.Arrow.ext (S.map_id i) fun _ => .refl _
  move_comp f g := CxSh.Arrow.ext (S.map_comp f g) fun _ => .refl _

lemma const_obj (S : Sites J) (X : Cx) (i) :
    (const S X).obj i = .const (S.obj i) X := rfl

lemma const_map (S : Sites J) (X : Cx) {i j} (f : i ⟶ j) :
    (const S X).map f = .const (S.map f) (.id _) := rfl

def Arrow.const (g : T.Map S) {X : Cx} {Y : Cx} (u : X ⟶ₖ Y) :
    (const S X).Arrow (const T Y) where
  app i := .const (g.app i) u
  naturality f := CxSh.Arrow.ext (g.naturality f).symm fun _ => .refl _

@[simp] lemma Arrow.const_base (g : T.Map S) {X : Cx} {Y : Cx} (u : X ⟶ₖ Y) :
    (Arrow.const g u).base = g := rfl

lemma Arrow.const_app (g : T.Map S) {X : Cx} {Y : Cx} (u : X ⟶ₖ Y) (i) :
    (Arrow.const g u).app i = .const (g.app i) u := rfl

@[simp] lemma Arrow.const_id (S : Sites J) (X : Cx) :
    Arrow.const (.id S) (.id X) = Arrow.id _ := rfl

lemma Arrow.const_comp (g : T.Map S) (h : R.Map T)
    {X : Cx} {Y : Cx} {Z : Cx} (u : X ⟶ₖ Y) (v : Y ⟶ₖ Z) :
    Arrow.const (g.comp h) (v.comp u) = (Arrow.const h v).comp (Arrow.const g u) := rfl

def Hom.const (S : Sites J) {X : Cx} {Y : Cx} (u : X ⟶ₖ Y) :
    (const S X).Hom (const S Y) where
  app _ := ⟨fun _ => u, fun k => Sheets.map_const _ (u.f k)⟩
  commute _ _ := rfl

@[simp] lemma Hom.const_arrow (S : Sites J) {X : Cx} {Y : Cx} (u : X ⟶ₖ Y) :
    (Hom.const S u).arrow = Arrow.const (.id S) u := rfl

@[simp] lemma Hom.const_id (S : Sites J) (X : Cx) :
    Hom.const S (.id X) = Hom.id _ := rfl

lemma Hom.const_comp (S : Sites J) {X : Cx} {Y : Cx} {Z : Cx}
    (v : Y ⟶ₖ Z) (u : X ⟶ₖ Y) :
    Hom.const S (v.comp u) = (Hom.const S v).comp (Hom.const S u) := rfl

end Coeffs
end OAI.NumberTheory.Transcendence
