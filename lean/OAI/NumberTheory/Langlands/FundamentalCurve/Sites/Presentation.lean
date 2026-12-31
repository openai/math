module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


variable {k : Type} [CommRing k]
variable {D E : Display k}

/-- Presentation by labels up to a stable equivalence relation. Used to present a sheaf
(sheafification of the quotient), and its slice topos (via tests with a choice of label). -/
structure Presentation (D : Display k) where
  val (X : D.Test) : Type 1
  map {X Y} : (X ⟶ Y) → val Y → val X
  map_id {X} (x : val X) : map (𝟙 X) x = x
  map_comp {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) (z : val Z) :
    map (f ≫ g) z = map f (map g z)
  rel (X : D.Test) : val X → val X → Prop
  equiv (X) : Equivalence (rel X)
  stable {X Y} (f : X ⟶ Y) {y y' : val Y} :
    rel Y y y' → rel X (map f y) (map f y')

attribute [simp] Presentation.map_id Presentation.map_comp

namespace Presentation

variable (P : Presentation D)
variable {X Y Z : D.Test}

/-- Arrow respecting chosen labels. -/
def Matches (f : X ⟶ Y) (x : P.val X) (y : P.val Y) : Prop :=
  P.rel X x (P.map f y)

@[simp] theorem matches_id (x y : P.val X) :
    P.Matches (𝟙 X) x y ↔ P.rel X x y := by
  simp [Matches]

theorem matches_refl (x : P.val X) : P.Matches (𝟙 X) x x :=
  (P.matches_id x x).2 ((P.equiv X).refl _)

theorem matches_map (f : X ⟶ Y) (y : P.val Y) :
    P.Matches f (P.map f y) y :=
  (P.equiv X).refl _

theorem matches_comp_iff {g : Y ⟶ Z} {y z} (hg : P.Matches g y z)
    (f : X ⟶ Y) (x : P.val X) :
    P.Matches (f ≫ g) x z ↔ P.Matches f x y := by
  unfold Matches
  rw [map_comp]
  have h := P.stable f hg
  exact ⟨fun he => (P.equiv X).trans he ((P.equiv X).symm h),
    fun he => (P.equiv X).trans he h⟩

theorem Matches.comp {P : Presentation D} {f : X ⟶ Y} {g : Y ⟶ Z} {x y z}
    (hf : P.Matches f x y) (hg : P.Matches g y z) :
    P.Matches (f ≫ g) x z :=
  (P.matches_comp_iff hg f x).mpr hf

/-- Objects in the slice presentation. -/
structure Obj (val : D.Test → Type 1) (S : Aff k) where
  obj : D.Obj S
  label : val ⟨_, obj⟩

variable {S T : Aff k}

/-- Arrows in the slice presentation. -/
structure Arr (x : Obj P.val S) (y : Obj P.val T) where
  hom : (⟨S, x.obj⟩ : D.Test) ⟶ ⟨T, y.obj⟩
  good : P.Matches hom x.label y.label

theorem Arr.ext {x : Obj P.val S} {y : Obj P.val T}
    {f g : P.Arr x y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

/-- Display presenting the slice. -/
def site : Display k where
  Obj := Obj P.val
  Arr := P.Arr
  id x := ⟨𝟙 _, P.matches_refl x.label⟩
  comp f g := ⟨f.hom ≫ g.hom, f.good.comp g.good⟩
  id_comp f := Arr.ext P (Category.id_comp f.hom)
  comp_id f := Arr.ext P (Category.comp_id f.hom)
  assoc f g h := Arr.ext P (Category.assoc f.hom g.hom h.hom)
  proj f := baseMap f.hom
  proj_id _ := baseMap_id _
  proj_comp f g := baseMap_comp f.hom g.hom

/-- Projection to underlying tests. -/
abbrev proj : DisplayMap P.site D where
  data A := A.data.obj
  map' f := f.hom
  map_id' _ := rfl
  map_comp' _ _ := rfl
  base_map' _ := rfl

/-- Constructor. -/
abbrev test (X : D.Test) (x : P.val X) : P.site.Test :=
  ⟨X.base, X.data, x⟩

/-- Chosen label. -/
abbrev label (A : P.site.Test) : P.val (P.proj.obj A) := A.data.label

@[simp] theorem proj_obj_test (X : D.Test) (x : P.val X) :
    P.proj.obj (P.test X x) = X := rfl

@[simp] theorem label_test (X : D.Test) (x : P.val X) :
    P.label (P.test X x) = x := rfl

variable {A B : P.site.Test}

theorem proj_matches (f : A ⟶ B) :
    P.Matches (P.proj.map f) (P.label A) (P.label B) :=
  f.good

theorem hom_ext {f g : A ⟶ B} (h : P.proj.map f = P.proj.map g) : f = g :=
  Arr.ext P h

def arr (f : P.proj.obj A ⟶ P.proj.obj B)
    (h : P.Matches f (P.label A) (P.label B)) : A ⟶ B :=
  ⟨f, h⟩

@[simp] theorem proj_map_arr (f : P.proj.obj A ⟶ P.proj.obj B) (h) :
    P.proj.map (P.arr f h) = f := rfl

/-- Lift through projection using a family of labels. -/
abbrev lift (F : DisplayMap E D) (l : ∀ X, P.val (F.obj X))
    (h : ∀ {X Y} (f : X ⟶ Y), P.Matches (F.map f) (l X) (l Y)) :
    DisplayMap E P.site where
  data X := (P.test (F.obj X) (l X)).data
  map' f := P.arr (F.map f) (h f)
  map_id' X := P.hom_ext (F.map_id X)
  map_comp' f g := P.hom_ext (F.map_comp f g)
  base_map' f := F.base_map f

end Presentation

namespace Presentation

/-- A map of presentations. -/
structure Hom (P Q : Presentation D) where
  app (X : D.Test) : P.val X → Q.val X
  resp {X Y} (f : X ⟶ Y) (x y) :
    P.Matches f x y → Q.Matches f (app X x) (app Y y)

namespace Hom
variable {P Q R : Presentation D} (α : P.Hom Q)

theorem congr {X : D.Test} {x y : P.val X} (h : P.rel X x y) :
    Q.rel X (α.app X x) (α.app X y) := by
  simpa using α.resp (𝟙 X) x y (by simpa)

theorem naturality {X Y : D.Test} (f : X ⟶ Y) (y : P.val Y) :
    Q.rel X (α.app X (P.map f y)) (Q.map f (α.app Y y)) :=
  α.resp f _ _ (P.matches_map f y)

/-- Induced map of slices. -/
abbrev siteMap : DisplayMap P.site Q.site :=
  Q.lift P.proj (fun X => α.app _ (P.label X))
    (fun f => α.resp _ _ _ (P.proj_matches f))

@[simp] theorem siteMap_proj_obj (X : P.site.Test) :
    Q.proj.obj (α.siteMap.obj X) = P.proj.obj X := rfl

@[simp] theorem siteMap_proj_map {X Y : P.site.Test} (f : X ⟶ Y) :
    Q.proj.map (α.siteMap.map f) = P.proj.map f := rfl

@[simp] theorem siteMap_label (X : P.site.Test) :
    Q.label (α.siteMap.obj X) = α.app _ (P.label X) := rfl

theorem ext {α β : P.Hom Q} (h : ∀ X x, α.app X x = β.app X x) : α = β := by
  cases α; cases β; cases funext (fun X => funext (h X)); rfl

abbrev id (P : Presentation D) : P.Hom P where
  app _ x := x
  resp _ _ _ h := h

abbrev comp (β : Q.Hom R) : P.Hom R where
  app X x := β.app X (α.app X x)
  resp f _ _ h := β.resp _ _ _ (α.resp f _ _ h)

theorem siteMap_id (P : Presentation D) : (id P).siteMap = DisplayMap.id _ := rfl

theorem siteMap_comp (β : Q.Hom R) :
    (α.comp β).siteMap = α.siteMap.comp β.siteMap := rfl

end Hom
end Presentation

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
