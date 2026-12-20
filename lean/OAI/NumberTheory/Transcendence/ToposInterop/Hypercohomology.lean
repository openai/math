module

public import OAI.NumberTheory.Transcendence.ToposInterop.SingleComplex
public import OAI.NumberTheory.Transcendence.ToposInterop.CohomologyExt
public import OAI.NumberTheory.Transcendence.ToposInterop.DerivedFunctor
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbCohom

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Abelian DerivedCategory ToposInterop

universe u v w w' t
variable {S : Site.{u}} {J : GrothendieckTopology S.Obj}
variable (h : S.topology = J)

namespace AbSh

/-- Map to Mathlib sheaves for a mixed-universe arrow. -/
def Hom.toMap {A : AbSh.{u,v} S} {B : AbSh.{u,max u v} S}
    (f : A.Hom B) :
    A.toSheaf h ⟶ B.toSheaf h :=
  ⟨{app := fun U => AddCommGrpCat.ofHom (f.onSection (S.yon U.unop))
    naturality := fun _ _ _ => rfl}⟩

end AbSh

namespace ToposInterop

structure Represents (U : Sh.{u,w} S) (M : Sheaf J AddCommGrpCat.{max u v}) where
  F : Sheaf J AddCommGrpCat.{max u v} ⥤ AddCommGrpCat.{max u v w}
  additive : F.Additive
  e : AbSh.secFunctor U ≅ Site.abFunctor.{u,max u v} S h ⋙ F
  r : (F ⋙ forget _).CorepresentableBy M

namespace Represents

attribute [local instance] additive
variable {h} {U : Sh.{u,w} S} {M : Sheaf J AddCommGrpCat.{max u v}}
variable (p : Represents.{u,v,w} h U M)

def ev (A : AbSh.{u,max u v} S) : (M ⟶ A.toSheaf h) ≃+ A.SectionsOn U :=
  (corepAdd p.r (A.toSheaf h)).trans
    (p.e.app A).symm.addCommGroupIsoToAddEquiv

lemma ev_comp {A B : AbSh.{u,max u v} S} (x : M ⟶ A.toSheaf h) (f : A.Hom B) :
    p.ev B (x ≫ (S.abFunctor h).map f) = f.onSection U (p.ev A x) := by
  change p.e.inv.app B (p.r.homEquiv _) = _
  rw [p.r.homEquiv_comp]
  exact ConcreteCategory.congr_hom (p.e.inv.naturality f) _

variable {A B : CxSh.{u,v} S}

def models (A : CxSh.{u,v} S) :
    Models M (A.god.model h) (A.cochains U) where
  sectionAt i := p.ev (A.god.term i)
  d {i j} k x := by
    change p.ev _ (x ≫ (S.abFunctor h).map (A.god.complex.d i j)) = _
    rw [CxSh.complex_d _ k, p.ev_comp]
    rfl

variable {M' : Sheaf J AddCommGrpCat.{max u v}} {U' : Sh.{u,w'} S}
variable {X Y : AbSh.{u,v} S}

section

variable [HasDerivedCategory (Sheaf J AddCommGrpCat.{max u v})]

lemma bijective_models (hA : A.BoundedBelow) (n : ℤ) :
    Function.Bijective ((p.models A).toD (n := n)) :=
  Models.bijective_toD _ p.r (CxSh.secRFModel h U p.F p.e hA).computes

def postIso {C : Type*} [Category* C] [Preadditive C] {X Y Z : C} (i : Y ≅ Z) :
    (X ⟶ Y) ≃+ (X ⟶ Z) where
  toFun f := f ≫ i.hom
  invFun f := f ≫ i.inv
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' _ _ := Preadditive.add_comp ..

variable (h) in
lemma iso_aug (hA : A.BoundedBelow) : IsIso (Q.map (A.modelAug h)) :=
  have := hA.quasiIso_modelAug h
  inferInstance

/-- Hypercohomology as maps in the derived category. -/
def hyper (hA : A.BoundedBelow) (n : ℤ) :
    (A.cochains U).H n ≃+ ((qPure _ n).obj M ⟶ Q.obj (A.model h)) :=
  have := iso_aug h hA
  (AddEquiv.ofBijective _ (p.bijective_models hA n)).trans
    (postIso (asIso (Q.map (A.modelAug h))).symm)

lemma hyper_aug (hA : A.BoundedBelow) (n : ℤ) (x) :
    p.hyper hA n x ≫ Q.map (A.modelAug h) = (p.models A).toD x := by
  have := iso_aug h hA
  change (_ ≫ inv (Q.map (A.modelAug h))) ≫ _ = _
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]; rfl

lemma hyper_naturality (hA : A.BoundedBelow) (hB : B.BoundedBelow) (f : A.Hom B)
    (n : ℤ) (x) :
    p.hyper hB n ((f.onCochains U).H n x) =
      p.hyper hA n x ≫ Q.map (f.model h) := by
  have := iso_aug h hB
  rw [← cancel_mono (Q.map (B.modelAug h)), hyper_aug, Category.assoc, ← Q.map_comp,
    ← CxSh.modelAug_naturality, Q.map_comp, ← Category.assoc, hyper_aug]
  exact Models.toD_naturality _ _ _ _ (fun i y => p.ev_comp y (f.god.term i)) _

def Correspond (p' : Represents.{u,v,w'} h U' M') (f : U'.Hom U) (g : M' ⟶ M) : Prop :=
  ∀ X x, p'.ev X (g ≫ x) = X.res f (p.ev X x)

lemma hyper_res (hA : A.BoundedBelow) (p' : Represents.{u,v,w'} h U' M')
    (f : U'.Hom U) (g : M' ⟶ M) (e : p.Correspond p' f g)
    (n : ℤ) (x) :
    p'.hyper hA n ((A.god.res f).H n x) =
      (qPure _ n).map g ≫ p.hyper hA n x := by
  have := iso_aug h hA
  rw [← cancel_mono (Q.map (A.modelAug h)), hyper_aug, Category.assoc, hyper_aug]
  exact Models.toD_precomp _ _ g _ (fun i y => e (A.god.term i) y) _

/-! ### Single coefficients -/
def one (X : AbSh.{u,v} S) (n : ℤ) :
    X.HOn U n ≃+ ((qPure _ n).obj M ⟶ (qPure _ 0).obj (X.toSheaf h)) :=
  (p.hyper (AbSh.single.boundedBelow X 0) n).trans
    (postIso (asIso (Q.map (X.singleToModel h 0))).symm)

lemma one_eq (X : AbSh.{u,v} S) (n : ℤ) (x) :
    p.one X n x ≫ Q.map (X.singleToModel h 0) =
      p.hyper (AbSh.single.boundedBelow X 0) n x := by
  change (_ ≫ inv (Q.map (X.singleToModel h 0))) ≫ _ = _
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]; rfl

lemma one_naturality (f : X.Hom Y) (n : ℤ) (x) :
    p.one Y n (f.HOn U n x) =
      p.one X n x ≫ (qPure _ 0).map ((S.abFunctor h).map f) := by
  rw [← cancel_mono (Q.map (Y.singleToModel h 0)), one_eq, Category.assoc,
    Functor.comp_map, ← Q.map_comp, AbSh.singleToModel_naturality,
    Q.map_comp, ← Category.assoc, one_eq]
  exact p.hyper_naturality _ _ (f.single 0) n x

lemma one_res (p' : Represents.{u,v,w'} h U' M')
    (f : U'.Hom U) (g : M' ⟶ M) (e : p.Correspond p' f g) (n : ℤ) (x) :
    p'.one X n (X.resH f n x) = (qPure _ n).map g ≫ p.one X n x := by
  rw [← cancel_mono (Q.map (X.singleToModel h 0)), one_eq, Category.assoc, one_eq]
  exact p.hyper_res _ p' f g e n x

/-- The map represents the given section: tested against maps into
coefficients of stable universe level. -/
def IsSection (s : X.SectionsOn U) (z : M ⟶ X.toSheaf h) : Prop :=
  ∀ Y (f : X.Hom Y), p.ev Y (z ≫ f.toMap h) = f.onSection U s

lemma one_hZero (s : X.SectionsOn U) (z : M ⟶ X.toSheaf h) (hs : p.IsSection s z) :
    p.one X 0 (X.hZeroOn U s) = (qPure _ 0).map z := by
  have := iso_aug h (AbSh.single.boundedBelow X 0)
  rw [← cancel_mono (Q.map (X.singleToModel h 0)), one_eq,
    ← cancel_mono (Q.map ((X.single 0).modelAug h)), hyper_aug,
    Functor.comp_map, ← Q.map_comp, ← Q.map_comp, ← (p.models _).toD_clMap]
  congr 1
  rw [AbSh.hZeroOn, AbSh.sectionEquivOn_apply, Models.clMap_apply, Models.value,
    pureComponent_comp]
  erw [pureComponent_precomp, AbSh.pureComponent_singleToModel,
    Category.assoc]
  exact congrArg _ (hs _ (((X.single 0).augment.term 0).comp (AbSh.single.mk 0 X))).symm

end

attribute [local instance] HasDerivedCategory.standard
variable [HasExt.{t} (Sheaf J AddCommGrpCat.{max u v})]

def toExt (X : AbSh.{u,v} S) (n : ℕ) :
    X.HOn U n ≃+ Ext.{t} M (X.toSheaf h) n :=
  (p.one X n).trans (pureExt _ _ n)

lemma toExt_apply (X : AbSh.{u,v} S) (n : ℕ) (x) :
    p.toExt X n x = pureExt M (X.toSheaf h) n (p.one X n x) :=
  rfl

lemma toExt_naturality (f : X.Hom Y) (n : ℕ) (x) :
    p.toExt Y n (f.HOn U n x) =
      (p.toExt X n x).comp (Ext.mk₀ ((S.abFunctor h).map f)) (add_zero _) := by
  rw [toExt_apply, one_naturality, pureExt_post, toExt_apply]

lemma toExt_res (p' : Represents.{u,v,w'} h U' M')
    (f : U'.Hom U) (g : M' ⟶ M) (e : p.Correspond p' f g) (n : ℕ) (x) :
    p'.toExt X n (X.resH f n x) =
      (Ext.mk₀ g).comp (p.toExt X n x) (zero_add _) := by
  rw [toExt_apply, p.one_res p' f g e, pureExt_pre, toExt_apply]

lemma toExt_hZero (s : X.SectionsOn U) (z : M ⟶ X.toSheaf h) (hs : p.IsSection s z) :
    p.toExt X 0 (X.hZeroOn U s) = Ext.mk₀ z := by
  erw [toExt_apply, one_hZero p s z hs, pureExt_zero]

end Represents
end ToposInterop
end OAI.NumberTheory.Transcendence
