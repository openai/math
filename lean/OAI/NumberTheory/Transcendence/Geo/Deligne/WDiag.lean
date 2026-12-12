module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.WObj
public import OAI.NumberTheory.Transcendence.Geo.Cx.Actions
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts

/-!
# Diagrams of weight-filtered complexes

Equivalent to the ordinary functor category. An uncurried presentation
so projections to a diagram of complexes can be definitionally chosen.
-/

@[expose] public section

open CategoryTheory Limits Function

namespace OAI.NumberTheory.Transcendence.Deligne

open Cx (NatX)

universe u

structure WDiag (J : Type*) [Category* J] where
  tot : J ⥤ Cx.{u}
  W : ℤ → J ⥤ Cx.{u}
  gr : ℤ → J ⥤ Cx.{u}
  inc (m : ℤ) : NatX (W m) tot
  up (m : ℤ) : NatX (W (m-1)) (W m)
  π (m : ℤ) : NatX (W m) (gr m)
  inj (m : ℤ) (i) (n : ℤ) : Injective (((inc m).app i).f n)
  inc_up (m : ℤ) : (inc m).comp (up m) = inc (m-1)
  exact (m : ℤ) (i) : Cx.ShortExact ((up m).app i) ((π m).app i)

namespace WDiag

variable {J : Type*} [Category* J]

structure Hom (X Y : WDiag J) where
  tot : NatX X.tot Y.tot
  W (m : ℤ) : NatX (X.W m) (Y.W m)
  gr (m : ℤ) : NatX (X.gr m) (Y.gr m)
  inc_comm (m : ℤ) : tot.comp (X.inc m) = (Y.inc m).comp (W m)
  π_comm (m : ℤ) : (gr m).comp (X.π m) = (Y.π m).comp (W m)

instance : Category (WDiag J) where
  Hom := Hom
  id _ := ⟨.id _, fun _ => .id _, fun _ => .id _, fun _ => rfl, fun _ => rfl⟩
  comp f g :=
    ⟨g.tot.comp f.tot, fun m => (g.W m).comp (f.W m), fun m => (g.gr m).comp (f.gr m),
     fun _ => by rw [NatX.comp_assoc, f.inc_comm, ← NatX.comp_assoc, g.inc_comm]; rfl,
     fun _ => by rw [NatX.comp_assoc, f.π_comm, ← NatX.comp_assoc, g.π_comm]; rfl⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {X Y Z : WDiag J}

@[implicit_reducible] def obj (X : WDiag J) (i : J) : WObj where
  tot := X.tot.obj i
  W m := (X.W m).obj i
  gr m := (X.gr m).obj i
  inc m := (X.inc m).app i
  up m := (X.up m).app i
  π m := (X.π m).app i
  inj m := X.inj m i
  up_inc m := congrArg (fun f => NatX.app f i) (X.inc_up m)
  exact m := X.exact m i

@[implicit_reducible] def map (X : WDiag J) {i j : J} (e : i ⟶ j) : X.obj i ⟶ X.obj j where
  tot := X.tot.map e
  W m := (X.W m).map e
  gr m := (X.gr m).map e
  inc_comm m := (X.inc m).naturality e
  π_comm m := (X.π m).naturality e

@[implicit_reducible] def Hom.app (f : X ⟶ Y) (i : J) : X.obj i ⟶ Y.obj i where
  tot := f.tot.app i
  W m := (f.W m).app i
  gr m := (f.gr m).app i
  inc_comm m := congrArg (fun g => NatX.app g i) (f.inc_comm m)
  π_comm m := congrArg (fun g => NatX.app g i) (f.π_comm m)

lemma Hom.up_comm (f : X ⟶ Y) (m : ℤ) :
    (f.W m).comp (X.up m) = (Y.up m).comp (f.W (m-1)) :=
  NatX.ext fun i => (f.app i).up_comm m

@[implicit_reducible] def pack : WDiag J ⥤ (J ⥤ WObj) where
  obj X := {
    obj := X.obj
    map := X.map
    map_id i := WObj.Hom.ext (X.tot.map_id i)
    map_comp _ _ := WObj.Hom.ext (X.tot.map_comp _ _) }
  map f := {
    app := f.app
    naturality _ _ e := WObj.Hom.ext (f.tot.naturality e).symm }
  map_id _ := rfl
  map_comp _ _ := rfl


open Functor in
@[implicit_reducible] def unpack : (J ⥤ WObj) ⥤ WDiag J where
  obj F := {
    tot := F ⋙ WObj.totF
    W m := F ⋙ WObj.WF m
    gr m := F ⋙ WObj.grF m
    inc m := .ofNatTrans (whiskerLeft F (WObj.incNat m))
    up m := .ofNatTrans (whiskerLeft F (WObj.upNat m))
    π m := .ofNatTrans (whiskerLeft F (WObj.πNat m))
    inj m i := (F.obj i).inj m
    inc_up m := NatX.ext fun i => (F.obj i).up_inc m
    exact m i := (F.obj i).exact m }
  map f := {
    tot := .ofNatTrans (whiskerRight f WObj.totF)
    W m := .ofNatTrans (whiskerRight f (WObj.WF m))
    gr m := .ofNatTrans (whiskerRight f (WObj.grF m))
    inc_comm m := NatX.ext fun i => (f.app i).inc_comm m
    π_comm m := NatX.ext fun i => (f.app i).π_comm m }
  map_id _ := rfl
  map_comp _ _ := rfl

def equivalence : WDiag J ≌ (J ⥤ WObj) where
  functor := pack
  inverse := unpack
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.id_comp _

def homEquiv (X Y : WDiag J) : (X ⟶ Y) ≃ (pack.obj X ⟶ pack.obj Y) where
  toFun f := pack.map f
  invFun f := unpack.map f
  left_inv _ := rfl
  right_inv _ := rfl

@[ext] lemma Hom.ext {f g : X ⟶ Y} (h : f.tot = g.tot) : f = g :=
  (homEquiv X Y).injective <|
    NatTrans.ext (funext fun i => WObj.Hom.ext (congrArg (fun a => NatX.app a i) h))

instance : Preadditive (WDiag J) where
  homGroup X Y := (homEquiv X Y).addCommGroup
  add_comp _ _ _ f g h := (homEquiv _ _).injective
    (Preadditive.add_comp _ _ _ (pack.map f) (pack.map g) (pack.map h))
  comp_add _ _ _ f g h := (homEquiv _ _).injective
    (Preadditive.comp_add _ _ _ (pack.map f) (pack.map g) (pack.map h))

instance : (pack (J := J)).Additive where map_add := by intros; rfl
instance : (unpack (J := J)).Additive where map_add := by intros; rfl

instance : HasBinaryBiproducts (WDiag J) where
  has_binary_biproduct X Y := by
    let := preservesBinaryBiproducts_of_preservesBiproducts (unpack (J := J))
    exact unpack.hasBinaryBiproduct_of_preserves (pack.obj X) (pack.obj Y)

@[simp] lemma id_tot : (𝟙 X : X ⟶ X).tot = .id _ := rfl
@[simp] lemma comp_tot (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).tot = g.tot.comp f.tot := rfl
@[simp] lemma zero_tot : (0 : X ⟶ Y).tot = 0 := rfl
@[simp] lemma add_tot (f g : X ⟶ Y) :
    (f + g).tot = f.tot + g.tot := rfl

@[implicit_reducible] def totF : WDiag J ⥤ (J ⥤ Cx) where
  obj X := X.tot
  map f := f.tot.toNatTrans
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (totF (J := J)).Additive where map_add := by intros; rfl

@[simp] lemma id_W (m : ℤ) : (𝟙 X : X ⟶ X).W m = .id _ := rfl
@[simp] lemma comp_W (f : X ⟶ Y) (g : Y ⟶ Z) (m : ℤ) :
    (f ≫ g).W m = (g.W m).comp (f.W m) := rfl
@[simp] lemma zero_W (m : ℤ) : (0 : X ⟶ Y).W m = 0 := rfl
@[simp] lemma add_W (f g : X ⟶ Y) (m : ℤ) :
    (f + g).W m = f.W m + g.W m := rfl

@[implicit_reducible] def WF (m : ℤ) : WDiag J ⥤ (J ⥤ Cx) where
  obj X := X.W m
  map f := (f.W m).toNatTrans
  map_id _ := rfl
  map_comp _ _ := rfl

instance (m : ℤ) : (WF m (J := J)).Additive where map_add := by intros; rfl

@[simp] lemma id_gr (m : ℤ) : (𝟙 X : X ⟶ X).gr m = .id _ := rfl
@[simp] lemma comp_gr (f : X ⟶ Y) (g : Y ⟶ Z) (m : ℤ) :
    (f ≫ g).gr m = (g.gr m).comp (f.gr m) := rfl
@[simp] lemma zero_gr (m : ℤ) : (0 : X ⟶ Y).gr m = 0 := rfl
@[simp] lemma add_gr (f g : X ⟶ Y) (m : ℤ) :
    (f + g).gr m = f.gr m + g.gr m := rfl

@[implicit_reducible] def grF (m : ℤ) : WDiag J ⥤ (J ⥤ Cx) where
  obj X := X.gr m
  map f := (f.gr m).toNatTrans
  map_id _ := rfl
  map_comp _ _ := rfl

instance (m : ℤ) : (grF m (J := J)).Additive where map_add := by intros; rfl

variable {I : Type*} [Category* I]

@[implicit_reducible]
def pre (X : WDiag J) (F : I ⥤ J) : WDiag I where
  tot := F ⋙ X.tot
  W m := F ⋙ X.W m
  gr m := F ⋙ X.gr m
  inc m := (X.inc m).whisker F
  up m := (X.up m).whisker F
  π m := (X.π m).whisker F
  inj m i := X.inj m (F.obj i)
  inc_up m := congrArg (fun a => NatX.whisker a F) (X.inc_up m)
  exact m i := X.exact m (F.obj i)

@[implicit_reducible]
def Hom.pre (f : X ⟶ Y) (F : I ⥤ J) : X.pre F ⟶ Y.pre F where
  tot := f.tot.whisker F
  W m := (f.W m).whisker F
  gr m := (f.gr m).whisker F
  inc_comm m := congrArg (fun a => NatX.whisker a F) (f.inc_comm m)
  π_comm m := congrArg (fun a => NatX.whisker a F) (f.π_comm m)

def Positive (X : WDiag J) : Prop := ∀ i, (X.obj i).Positive

end WDiag
end OAI.NumberTheory.Transcendence.Deligne
