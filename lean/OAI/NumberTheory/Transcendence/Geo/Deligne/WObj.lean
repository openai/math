module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Exact
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import OAI.NumberTheory.Transcendence.Geo.Cx.Ops

/-!
# The additive category of weight-filtered complexes

Objects are increasing ℤ-filtered complexes (no exhaustivity assumptions
until `Positive`). We include the graded complexes as data, not literal
quotients, for good behavior with acyclic resolutions.
-/

@[expose] public section

open CategoryTheory Limits Function

namespace OAI.NumberTheory.Transcendence.Deligne

universe u

/-- A filtered complex, with graded pieces. -/
structure WObj where
  tot : Cx.{u}
  W : ℤ → Cx.{u}
  gr : ℤ → Cx.{u}
  inc (m : ℤ) : W m ⟶ tot
  up (m : ℤ) : W (m-1) ⟶ W m
  π (m : ℤ) : W m ⟶ gr m
  inj (m n : ℤ) : Injective ((inc m).f n)
  up_inc (m : ℤ) : up m ≫ inc m = inc (m-1)
  exact (m : ℤ) : Cx.ShortExact (up m) (π m)

namespace WObj

attribute [simp] up_inc

lemma inc_up (X : WObj) (m : ℤ) {n : ℤ} (x : (X.W (m-1)).E n) :
    (X.inc m).f n ((X.up m).f n x) = (X.inc (m-1)).f n x :=
  congrArg (fun f => Cx.Hom.f f n x) (X.up_inc m)

/-- Positivity bounds for pre-décalage complexes on SNC pairs. -/
structure Positive (X : WObj) : Prop where
  nonneg (n : ℤ) (h : n < 0) : Subsingleton (X.tot.E n)
  bot (m : ℤ) (h : m < 0) (n : ℤ) : Subsingleton ((X.W m).E n)
  top (m n : ℤ) (h : n < m) : Surjective ((X.inc m).f n)

/-- Morphisms of filtered complexes. -/
structure Hom (X Y : WObj) where
  tot : X.tot ⟶ Y.tot
  W (m : ℤ) : X.W m ⟶ Y.W m
  gr (m : ℤ) : X.gr m ⟶ Y.gr m
  inc_comm (m : ℤ) : X.inc m ≫ tot = W m ≫ Y.inc m
  π_comm (m : ℤ) : X.π m ≫ gr m = W m ≫ Y.π m

instance : Category.{u} WObj.{u} where
  Hom := Hom
  id _ := ⟨𝟙 _, fun _ => 𝟙 _, fun _ => 𝟙 _, fun _ => rfl, fun _ => rfl⟩
  comp f g :=
    ⟨f.tot ≫ g.tot, fun m => f.W m ≫ g.W m, fun m => f.gr m ≫ g.gr m,
     fun m => by rw [← Category.assoc, f.inc_comm, Category.assoc, g.inc_comm, Category.assoc],
     fun m => by rw [← Category.assoc, f.π_comm, Category.assoc, g.π_comm, Category.assoc]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {X Y Z : WObj}

namespace Hom

lemma inc_comm_apply (f : X ⟶ Y) (m : ℤ) {n : ℤ} (x : (X.W m).E n) :
    f.tot.f n ((X.inc m).f n x) = (Y.inc m).f n ((f.W m).f n x) :=
  congrArg (fun g => Cx.Hom.f g n x) (f.inc_comm m)

lemma π_comm_apply (f : X ⟶ Y) (m : ℤ) {n : ℤ} (x : (X.W m).E n) :
    (f.gr m).f n ((X.π m).f n x) = (Y.π m).f n ((f.W m).f n x) :=
  congrArg (fun g => Cx.Hom.f g n x) (f.π_comm m)

lemma up_comm (f : X ⟶ Y) (m : ℤ) :
    X.up m ≫ f.W m = f.W (m-1) ≫ Y.up m := by
  ext n x
  apply Y.inj m
  rw [Cx.comp_f, Cx.comp_f, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    ← f.inc_comm_apply, X.inc_up, Y.inc_up, f.inc_comm_apply]

@[ext] lemma ext {f g : X ⟶ Y} (h : f.tot = g.tot) : f = g := by
  have p : f.W = g.W := by
    ext m n x
    exact Y.inj m n (by rw [← f.inc_comm_apply, ← g.inc_comm_apply, h])
  have q : f.gr = g.gr := by
    ext m n x
    obtain ⟨x,rfl⟩ := (X.exact m).surj n x
    rw [f.π_comm_apply, g.π_comm_apply, p]
  cases f; cases g; cases h; cases p; cases q; rfl

end Hom

instance : Preadditive WObj where
  homGroup X Y :=
    letI : Zero (X ⟶ Y) := ⟨
      ⟨0,fun _ => 0,fun _ => 0, fun _ => by simp, fun _ => by simp⟩⟩
    letI : Add (X ⟶ Y) := ⟨fun f g =>
      ⟨f.tot + g.tot, fun m => f.W m + g.W m, fun m => f.gr m + g.gr m,
        fun _ => by rw [Preadditive.comp_add, Preadditive.add_comp, f.inc_comm, g.inc_comm],
        fun _ => by rw [Preadditive.comp_add, Preadditive.add_comp, f.π_comm, g.π_comm]⟩⟩
    letI : Neg (X ⟶ Y) := ⟨fun f => ⟨-f.tot, fun m => -f.W m, fun m => -f.gr m,
      fun _ => by simp [f.inc_comm], fun _ => by simp [f.π_comm]⟩⟩
    {
      add_assoc f g h := Hom.ext (add_assoc f.tot g.tot h.tot)
      zero_add f := Hom.ext (zero_add f.tot)
      add_zero f := Hom.ext (add_zero f.tot)
      add_comm f g := Hom.ext (add_comm f.tot g.tot)
      neg_add_cancel f := Hom.ext (neg_add_cancel f.tot)
      nsmul := nsmulRec
      zsmul := zsmulRec
    }
  add_comp _ _ _ f g h := Hom.ext (Preadditive.add_comp _ _ _ f.tot g.tot h.tot)
  comp_add _ _ _ f g h := Hom.ext (Preadditive.comp_add _ _ _ f.tot g.tot h.tot)

@[simp] lemma id_tot : (𝟙 X : X ⟶ X).tot = 𝟙 _ := rfl
@[simp] lemma comp_tot (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).tot = f.tot ≫ g.tot := rfl
@[simp] lemma zero_tot : (0 : X ⟶ Y).tot = 0 := rfl
@[simp] lemma add_tot (f g : X ⟶ Y) :
    (f + g).tot = f.tot + g.tot := rfl

def totF : WObj ⥤ Cx where
  obj X := X.tot
  map f := f.tot
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (totF).Additive where map_add := by intros; rfl

@[simp] lemma id_W (m : ℤ) : (𝟙 X : X ⟶ X).W m = 𝟙 _ := rfl
@[simp] lemma comp_W (f : X ⟶ Y) (g : Y ⟶ Z) (m : ℤ) :
    (f ≫ g).W m = f.W m ≫ g.W m := rfl
@[simp] lemma zero_W (m : ℤ) : (0 : X ⟶ Y).W m = 0 := rfl
@[simp] lemma add_W (f g : X ⟶ Y) (m : ℤ) :
    (f + g).W m = f.W m + g.W m := rfl

def WF (m : ℤ) : WObj ⥤ Cx where
  obj X := X.W m
  map f := f.W m
  map_id _ := rfl
  map_comp _ _ := rfl

instance (m : ℤ) : (WF m).Additive where map_add := by intros; rfl

@[simp] lemma id_gr (m : ℤ) : (𝟙 X : X ⟶ X).gr m = 𝟙 _ := rfl
@[simp] lemma comp_gr (f : X ⟶ Y) (g : Y ⟶ Z) (m : ℤ) :
    (f ≫ g).gr m = f.gr m ≫ g.gr m := rfl
@[simp] lemma zero_gr (m : ℤ) : (0 : X ⟶ Y).gr m = 0 := rfl
@[simp] lemma add_gr (f g : X ⟶ Y) (m : ℤ) :
    (f + g).gr m = f.gr m + g.gr m := rfl

def grF (m : ℤ) : WObj ⥤ Cx where
  obj X := X.gr m
  map f := f.gr m
  map_id _ := rfl
  map_comp _ _ := rfl

instance (m : ℤ) : (grF m).Additive where map_add := by intros; rfl

def incNat (m : ℤ) : WF m ⟶ totF where
  app X := X.inc m
  naturality _ _ f := (f.inc_comm m).symm

def upNat (m : ℤ) : WF (m-1) ⟶ WF m where
  app X := X.up m
  naturality _ _ f := (f.up_comm m).symm

def πNat (m : ℤ) : WF m ⟶ grF m where
  app X := X.π m
  naturality _ _ f := (f.π_comm m).symm

lemma up_incNat (m : ℤ) : upNat m ≫ incNat m = incNat (m-1) :=
  NatTrans.ext (funext fun X => X.up_inc m)

/-! ### Additive category -/

open Cx.prod

private noncomputable def product (X Y : WObj.{u}) : WObj where
  tot := X.tot.prod Y.tot
  W m := (X.W m).prod (Y.W m)
  gr m := (X.gr m).prod (Y.gr m)
  inc m := Cx.prod.map (X.inc m) (Y.inc m)
  up m := Cx.prod.map (X.up m) (Y.up m)
  π m := Cx.prod.map (X.π m) (Y.π m)
  inj m n := (X.inj m n).prodMap (Y.inj m n)
  up_inc m := by ext <;> simp [inc_up]
  exact m := {
    inj n := ((X.exact m).inj n).prodMap ((Y.exact m).inj n)
    surj n := ((X.exact m).surj n).prodMap ((Y.exact m).surj n)
    exact n z := by
      constructor
      · intro hz
        obtain ⟨x,p⟩ := ((X.exact m).exact n (fst z)).mp (congrArg fst hz)
        obtain ⟨y,q⟩ := ((Y.exact m).exact n (snd z)).mp (congrArg snd hz)
        exact ⟨Cx.prod.mk x y, Cx.prod.ext p q⟩
      rintro ⟨w,rfl⟩
      exact Cx.prod.ext ((X.exact m).zero (fst w)) ((Y.exact m).zero (snd w))
  }

private lemma inl_map {A B C D : Cx} (f : A ⟶ C) (g : B ⟶ D) :
    f ≫ inl C D = inl A B ≫ Cx.prod.map f g := by
  ext <;> simp [inl]

private lemma inr_map {A B C D : Cx} (f : A ⟶ C) (g : B ⟶ D) :
    g ≫ inr C D = inr A B ≫ Cx.prod.map f g := by
  ext <;> simp [inr]

private noncomputable def bicone (X Y : WObj.{u}) : BinaryBicone X Y where
  pt := product X Y
  fst := ⟨π₁ _ _, fun _ => π₁ _ _, fun _ => π₁ _ _, fun _ => rfl, fun _ => rfl⟩
  snd := ⟨π₂ _ _, fun _ => π₂ _ _, fun _ => π₂ _ _, fun _ => rfl, fun _ => rfl⟩
  inl := ⟨inl _ _, fun _ => inl _ _, fun _ => inl _ _,
    fun _ => inl_map _ _, fun _ => inl_map _ _⟩
  inr := ⟨inr _ _, fun _ => inr _ _, fun _ => inr _ _,
    fun _ => inr_map _ _, fun _ => inr_map _ _⟩
  inl_fst := rfl
  inr_snd := rfl
  inl_snd := rfl
  inr_fst := rfl

instance : HasBinaryBiproducts WObj where
  has_binary_biproduct X Y := by
    apply hasBinaryBiproduct_of_total (bicone X Y)
    ext n z
    change (X.tot.prod Y.tot).E n at z
    change Cx.prod.mk (fst z) 0 + Cx.prod.mk 0 (snd z) = z
    ext <;> simp

end WObj
end OAI.NumberTheory.Transcendence.Deligne
