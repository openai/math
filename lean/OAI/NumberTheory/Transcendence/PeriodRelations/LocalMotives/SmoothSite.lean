module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Smooth site

Smooth, separated schemes of finite presentation over an arbitrary base.
We will use this as a site of definition for constructible rational motives,
via an explicit presentation.

* `Sm`: objects A have `A.X` (scheme), `A.π`; morphisms `f.hom`, `f.over` (simp).
* `Sm.pull u`: base change along `u : T ⟶ S`. Projection `back u A` to `A.X`.
* Cartesian monoidal; use notation `⊗`, `fst`, `snd`. The underlying scheme
  of a product or base change is defeq the expected pullback, but try
  reasoning via `Sm.prod_pb` and `Sm.pull_pb`.

Adapts the code in `OAI.NumberTheory.Transcendence.Geo.Point.SFT`.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.LocalMotives

variable {R : Type} [CommRing R] {S T U : Scheme.{0}}

/-- Smooth, separated schemes of finite presentation over S. -/
structure Sm (S : Scheme.{0}) where
  X : Scheme.{0}
  π : X ⟶ S
  [sft : IsSFT π]
  [smooth : Smooth π]

namespace Sm

attribute [instance] sft smooth

/-- Point of an Sm scheme over a base point. -/
abbrev pt (A : Sm S) (s : S.pt R) := A.π.fiberPt s

structure Hom (A B : Sm S) where
  hom : A.X ⟶ B.X
  over : hom ≫ B.π = A.π

variable {A B C : Sm S}

lemma Hom.ext' (f g : Hom A B) (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

instance : Category (Sm S) where
  Hom := Hom
  id A := ⟨𝟙 A.X, Category.id_comp _⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [Category.assoc,g.over,f.over]⟩
  id_comp f := Hom.ext' _ _ (Category.id_comp _)
  comp_id f := Hom.ext' _ _ (Category.comp_id _)
  assoc f g h := Hom.ext' _ _ (Category.assoc _ _ _)

@[ext] lemma Hom.ext {f g : A ⟶ B} (h : f.hom = g.hom) : f = g :=
  Hom.ext' f g h

@[simp] lemma id_hom : (𝟙 A : A ⟶ A).hom = 𝟙 A.X := rfl
@[simp] lemma comp_hom (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

attribute [reassoc (attr := simp)] Hom.over

instance (f : A ⟶ B) : IsSFT f.hom :=
  have : IsSFT (f.hom ≫ B.π) := f.over.symm ▸ A.sft
  IsSFT.of_comp _ B.π

variable {s : S.pt R}

@[simp] lemma Hom.pt_over (f : A ⟶ B) (x : A.X.pt R) :
    B.π.pt (f.hom.pt x) = A.π.pt x := by
  rw [← Scheme.pt.pt_comp, f.over]

def Hom.pt (f : A ⟶ B) (x : A.pt s) : B.pt s :=
  ⟨f.hom.pt x.val, by rw [f.pt_over]; exact x.property⟩

@[simp] lemma pt_id (x : A.pt s) : (𝟙 A : A ⟶ A).pt x = x :=
  Subtype.ext (Scheme.pt.pt_id _)

@[simp] lemma pt_comp (f : A ⟶ B) (g : B ⟶ C) (x : A.pt s) :
    (f ≫ g).pt x = g.pt (f.pt x) :=
  Subtype.ext (Scheme.pt.pt_comp _ _ _)

lemma pt_val (f : A ⟶ B) (x : A.pt s) : (f.pt x).val = f.hom.pt x.val := rfl

@[simps] def forget (S : Scheme.{0}) : Sm S ⥤ Scheme where
  obj := Sm.X
  map := Hom.hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (forget S).Faithful := ⟨fun e => Hom.ext e⟩

instance (f : A ⟶ B) [IsIso f] : IsIso f.hom :=
  inferInstanceAs (IsIso ((forget S).map f))

theorem isIso_of_hom (f : A ⟶ B) [IsIso f.hom] : IsIso f :=
  ⟨⟨⟨inv f.hom, by rw [← f.over, IsIso.inv_hom_id_assoc]⟩,
    Hom.ext (IsIso.hom_inv_id _), Hom.ext (IsIso.inv_hom_id _)⟩⟩

instance : (forget S).ReflectsIsomorphisms :=
  ⟨fun f h => @isIso_of_hom _ _ _ f h⟩

@[simp] lemma inv_hom (f : A ⟶ B) [IsIso f] : (inv f).hom = inv f.hom :=
  (forget S).map_inv f

@[simps] def isoMk (e : A.X ≅ B.X) (he : e.hom ≫ B.π = A.π) : A ≅ B where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, by rw [← he, e.inv_hom_id_assoc]⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

@[reassoc (attr := simp)] lemma hom_inv_hom (e : A ≅ B) :
    e.hom.hom ≫ e.inv.hom = 𝟙 _ := by rw [← comp_hom, e.hom_inv_id, id_hom]

@[reassoc (attr := simp)] lemma inv_hom_hom (e : A ≅ B) :
    e.inv.hom ≫ e.hom.hom = 𝟙 _ := by rw [← comp_hom, e.inv_hom_id, id_hom]

@[simp] lemma hom_inv_pt (e : A ≅ B) (x : A.pt s) :
    e.inv.pt (e.hom.pt x) = x := by rw [← pt_comp, e.hom_inv_id, pt_id]

@[simp] lemma inv_hom_pt (e : A ≅ B) (x : B.pt s) :
    e.hom.pt (e.inv.pt x) = x := by rw [← pt_comp, e.inv_hom_id, pt_id]

@[implicit_reducible] def toSFT (A : Sm S) : SFT S := ⟨A.X, A.π⟩

def Hom.base (f : A ⟶ B) : A.toSFT ⟶ B.toSFT := ⟨f.hom, f.over⟩

def ofSFT (f : A.toSFT ⟶ B.toSFT) : A ⟶ B := ⟨f.hom, f.over⟩

def isoOfSFT (e : A.toSFT ≅ B.toSFT) : A ≅ B where
  hom := ofSFT e.hom
  inv := ofSFT e.inv
  hom_inv_id := Hom.ext (congrArg SFT.Hom.hom e.hom_inv_id)
  inv_hom_id := Hom.ext (congrArg SFT.Hom.hom e.inv_hom_id)

/-! ## Cartesian monoidal -/

namespace Aux

@[implicit_reducible] def unit (S : Scheme.{0}) : Sm S := ⟨_,𝟙 S⟩

@[implicit_reducible] def prod (A B : Sm S) : Sm S :=
  ⟨_, pullback.fst A.π B.π ≫ A.π⟩

def p (A B : Sm S) : prod A B ⟶ A := ⟨pullback.fst _ _, rfl⟩
def q (A B : Sm S) : prod A B ⟶ B := ⟨pullback.snd _ _, pullback.condition.symm⟩
def pairing (f : A ⟶ B) (g : A ⟶ C) : A ⟶ prod B C :=
  ofSFT (SFT.pair f.base g.base)

def terminal (S : Scheme.{0}) : IsTerminal (unit S) :=
  .ofUniqueHom (fun A => ⟨A.π, Category.comp_id _⟩) (fun _ m =>
    Hom.ext ((Category.comp_id _).symm.trans m.over))

lemma pf (f : A ⟶ B) (g : A ⟶ C) : pairing f g ≫ p _ _ = f :=
  Hom.ext (congrArg SFT.Hom.hom (SFT.pair_fst f.base g.base))

lemma qg (f : A ⟶ B) (g : A ⟶ C) : pairing f g ≫ q _ _ = g :=
  Hom.ext (congrArg SFT.Hom.hom (SFT.pair_snd f.base g.base))

def binary (A B : Sm S) :
    IsLimit (BinaryFan.mk (p A B) (q A B)) :=
  BinaryFan.IsLimit.mk _ pairing pf qg (fun _ _ _ h k =>
    Hom.ext (pullback.hom_ext
      (congrArg Hom.hom (h.trans (pf _ _).symm))
      (congrArg Hom.hom (k.trans (qg _ _).symm))))

end Aux

instance : CartesianMonoidalCategory (Sm S) :=
  .ofChosenFiniteProducts ⟨_, Aux.terminal S⟩ (fun A B => ⟨_, Aux.binary A B⟩)

lemma prod_pb (A B : Sm S) : IsPullback (fst A B).hom (snd A B).hom A.π B.π :=
  .of_hasPullback _ _

lemma tensor_X : (A ⊗ B).X = pullback A.π B.π := rfl
lemma tensor_π : (A ⊗ B).π = pullback.fst A.π B.π ≫ A.π := rfl
lemma fst_hom : (fst A B).hom = pullback.fst A.π B.π := rfl

lemma snd_hom : (snd A B).hom = pullback.snd A.π B.π := rfl
lemma unit_X : (𝟙_ (Sm S)).X = S := rfl
lemma unit_π : (𝟙_ (Sm S)).π = 𝟙 S := rfl
lemma toUnit_hom : (toUnit A).hom = A.π := rfl

instance : Smooth (fst A B).hom := inferInstanceAs (Smooth (pullback.fst A.π B.π))
instance : Smooth (snd A B).hom := inferInstanceAs (Smooth (pullback.snd A.π B.π))

@[reassoc (attr := simp)] lemma lift_fst_hom (f : A ⟶ B) (g : A ⟶ C) :
    (lift f g).hom ≫ (fst B C).hom = f.hom := by rw [← comp_hom, lift_fst]

@[reassoc (attr := simp)] lemma lift_snd_hom (f : A ⟶ B) (g : A ⟶ C) :
    (lift f g).hom ≫ (snd B C).hom = g.hom := by rw [← comp_hom, lift_snd]

lemma isPullback_whiskerRight (f : A ⟶ B) (C : Sm S) :
    IsPullback (f ▷ C).hom (fst A C).hom (fst B C).hom f.hom := by
  refine IsPullback.of_right ?_ ?_ (prod_pb B C).flip
  · rw [← comp_hom, whiskerRight_snd, f.over]
    exact (prod_pb A C).flip
  · rw [← comp_hom, whiskerRight_fst, comp_hom]

lemma isPullback_whiskerLeft (A : Sm S) (f : B ⟶ C) :
    IsPullback (A ◁ f).hom (snd A B).hom (snd A C).hom f.hom := by
  refine IsPullback.of_right ?_ ?_ (prod_pb A C)
  · rw [← comp_hom, whiskerLeft_fst, f.over]
    exact prod_pb A B
  · rw [← comp_hom, whiskerLeft_snd, comp_hom]

/-! ## Base change -/

variable (u : T ⟶ S)

/-- Base change (pullback with the structure morphism as first argument). -/
@[implicit_reducible] def pull : Sm S ⥤ Sm T where
  obj A := ⟨_,pullback.snd A.π u⟩
  map f := ofSFT (f.base.baseChange u)
  map_id A := Hom.ext (congrArg SFT.Hom.hom (SFT.baseChange_id (A' := A.toSFT) (u := u)))
  map_comp f g := Hom.ext (congrArg SFT.Hom.hom (SFT.baseChange_comp (u := u) f.base g.base))

def back (A : Sm S) : ((pull u).obj A).X ⟶ A.X := pullback.fst _ _

lemma pull_pb (A : Sm S) : IsPullback (back u A) ((pull u).obj A).π A.π u :=
  .of_hasPullback _ _

lemma pull_obj_X : ((pull u).obj A).X = pullback A.π u := rfl
lemma pull_obj_π : ((pull u).obj A).π = pullback.snd A.π u := rfl

@[reassoc (attr := simp)] lemma back_π (A : Sm S) :
    back u A ≫ A.π = ((pull u).obj A).π ≫ u := (pull_pb u A).w

@[reassoc (attr := simp)] lemma pull_map_back (f : A ⟶ B) :
    ((pull u).map f).hom ≫ back u B = back u A ≫ f.hom :=
  SFT.comm_baseChange f.base u

lemma pull_map_pb (f : A ⟶ B) :
    IsPullback ((pull u).map f).hom (back u A) (back u B) f.hom :=
  IsPullback.of_right (by rw [f.over, Hom.over]; exact (pull_pb u A).flip)
    (pull_map_back u f) (pull_pb u B).flip

variable {X Y : Sm T}

lemma pull_ext {f g : X ⟶ (pull u).obj A}
    (h : f.hom ≫ back u A = g.hom ≫ back u A) : f = g :=
  Hom.ext ((pull_pb u A).hom_ext h (by simp))

def pullLift (X : Sm T) (A : Sm S) (f : X.X ⟶ A.X) (w : f ≫ A.π = X.π ≫ u) :
    X ⟶ (pull u).obj A where
  hom := (pull_pb u A).lift f X.π w
  over := (pull_pb u A).lift_snd ..

@[reassoc (attr := simp)] lemma pullLift_back (f : X.X ⟶ A.X) (w) :
    (pullLift u X A f w).hom ≫ back u A = f := (pull_pb u A).lift_fst ..

lemma isIso_of_pull_pb (f : X ⟶ (pull u).obj A)
    (h : IsPullback (f.hom ≫ back u A) X.π A.π u) : IsIso f := by
  have : IsPullback f.hom X.π ((pull u).obj A).π (𝟙 _) :=
    IsPullback.of_right (by rw [Category.id_comp]; exact h) (by simp) (pull_pb u A)
  have := this.isIso_fst_of_isIso
  exact isIso_of_hom f

/-- Compare an explicit base change to our chosen one. -/
def pullIso (X : Sm T) (A : Sm S) (f : X.X ⟶ A.X) (h : IsPullback f X.π A.π u) :
    X ≅ (pull u).obj A :=
  have : IsIso (pullLift u X A f h.w) := isIso_of_pull_pb _ _ (by rwa [pullLift_back])
  asIso (pullLift u X A f h.w)

@[reassoc (attr := simp)] lemma pullIso_hom_back (f : X.X ⟶ A.X) (h) :
    (pullIso u X A f h).hom.hom ≫ back u A = f := pullLift_back u _ h.w

@[reassoc (attr := simp)] lemma pullIso_inv (f : X.X ⟶ A.X) (h) :
    (pullIso u X A f h).inv.hom ≫ f = back u A := by
  conv => lhs; rhs; rw [← pullIso_hom_back u f h]
  rw [inv_hom_hom_assoc]

def pullId (S : Scheme.{0}) : pull (𝟙 S) ≅ 𝟭 _ :=
  (NatIso.ofComponents (fun A => pullIso _ A A (𝟙 _) (.of_horiz_isIso (by simp)))
    (fun f => pull_ext _ (by simp))).symm

@[reassoc (attr := simp)] lemma pullId_inv_back :
    ((pullId S).inv.app A).hom ≫ back (𝟙 _) A = 𝟙 _ := by simp [pullId]

@[simp] lemma pullId_hom :
    ((pullId S).hom.app A).hom = back (𝟙 _) A := by
  rw [← Category.comp_id ((pullId S).hom.app A).hom, ← pullId_inv_back (A := A)]
  exact hom_inv_hom_assoc ((pullId S).app A) _

section

variable (v : U ⟶ T) (w : U ⟶ S)

def pullCompApp (h : v ≫ u = w) (A : Sm S) :
    (pull v).obj ((pull u).obj A) ≅ (pull w).obj A :=
  pullIso w _ _ (back v _ ≫ back u A) (by
    subst w
    exact (pull_pb v _).paste_horiz (pull_pb u _))

def pullComp (h : v ≫ u = w) : pull u ⋙ pull v ≅ pull w :=
  NatIso.ofComponents (pullCompApp u v w h) (fun f => by
    change (pull v).map ((pull u).map f) ≫ (pullCompApp u v w h _).hom =
      (pullCompApp u v w h _).hom ≫ _
    exact pull_ext _ (by simp [pullCompApp]))

@[reassoc (attr := simp)] lemma pullCompApp_hom_back (h) :
    (pullCompApp u v w h A).hom.hom ≫ back w A = back v _ ≫ back u A :=
  by simp [pullCompApp]

@[reassoc (attr := simp)] lemma pullCompApp_inv_back (h) :
    (pullCompApp u v w h A).inv.hom ≫ back v _ ≫ back u A = back w A :=
  by simp [pullCompApp]

lemma pullComp_hom_app (h) :
    (pullComp u v w h).hom.app A = (pullCompApp u v w h A).hom := rfl

lemma pullComp_inv_app (h) :
    (pullComp u v w h).inv.app A = (pullCompApp u v w h A).inv := rfl

end

instance : BraidedCategory (Sm S) := .ofCartesianMonoidalCategory

instance : (pull u).Braided :=
  have : IsIso (CartesianMonoidalCategory.terminalComparison (pull u)) := by
    let e : (pull u).obj (𝟙_ _) ≅ 𝟙_ _ := isoOfSFT (SFT.baseChangeBaseIso u)
    rw [toUnit_unique (CartesianMonoidalCategory.terminalComparison (pull u)) e.hom]
    infer_instance
  have (A B : Sm S) : IsIso (CartesianMonoidalCategory.prodComparison (pull u) A B) := by
    let e : (pull u).obj (A ⊗ B) ≅ _ ⊗ _ :=
      isoOfSFT (A := _) (B := (pull u).obj A ⊗ (pull u).obj B)
        (SFT.baseChangeProdIso A.toSFT B.toSFT u)
    have he : CartesianMonoidalCategory.prodComparison (pull u) A B = e.hom := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [CartesianMonoidalCategory.prodComparison_fst]
        exact Hom.ext (congrArg SFT.Hom.hom
          (SFT.baseChangeProdIso_hom_fst A.toSFT B.toSFT u).symm)
      · rw [CartesianMonoidalCategory.prodComparison_snd]
        exact Hom.ext (congrArg SFT.Hom.hom
          (SFT.baseChangeProdIso_hom_snd A.toSFT B.toSFT u).symm)
    rw [he]
    infer_instance
  have := CartesianMonoidalCategory.preservesLimitsOfShape_discrete_walkingPair_of_isIso_prodComparison (pull u)
  have := CartesianMonoidalCategory.preservesLimit_empty_of_isIso_terminalComparison (pull u)
  have := preservesLimitsOfShape_pempty_of_preservesTerminal (pull u)
  have := PreservesFiniteProducts.of_preserves_binary_and_terminal (pull u)
  .ofChosenFiniteProducts _

end Sm

end OAI.NumberTheory.Transcendence.PeriodRelations.LocalMotives
