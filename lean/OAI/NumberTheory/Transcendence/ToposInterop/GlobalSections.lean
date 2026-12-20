module

public import OAI.NumberTheory.Transcendence.ToposInterop.AbelianSheaves
public import Mathlib.CategoryTheory.Sites.GlobalSections

/-! Global sections, constant sheaves, representables. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite Limits
open scoped ToposInterop

universe u v
variable {S : Site.{u}}

namespace Sh

@[implicit_reducible]
def globalFunctor (S : Site.{u}) : Sh.{u,v} S ⥤ Type (max u v) where
  obj A := A.sheets.Sections
  map f := ↾(fun s => Sheets.Hom.comp f s)
  map_id _ := rfl
  map_comp _ _ := rfl

def globalCone (A : Sh S) : Cone A.presheaf where
  pt := (globalFunctor S).obj A
  π := { app := fun _ => ↾(fun s => A.sheets.mkSec
           (fun p _ => s.app p ()) (Sheets.Hom.isGlobal s _))
         naturality := fun _ _ _ => rfl }

def globalLift (A : Sh S) (c : Cone A.presheaf) (x : c.pt) : A.sheets.Sections :=
  Sheets.ofCharts (fun U _ => c.π.app (op U) x) (fun _ _ i _ => c.π.naturality_apply i.op x)

def isLimitGlobalCone (A : Sh S) : IsLimit A.globalCone where
  lift c := ↾(A.globalLift c)
  fac c U := ConcreteCategory.hom_ext _ _ fun x =>
    Sheets.ofCharts_comp (fun V _ => c.π.app (op V) x)
      (fun _ _ i _ => c.π.naturality_apply i.op x)
      ((Sheets.const S Unit).mkSec _ (Sheets.global_const S () U.unop))
  uniq c g h := by
    refine ConcreteCategory.hom_ext _ _ fun x =>
      Sheets.Hom.ext (funext fun p => funext fun _ => ?_)
    obtain ⟨U,⟨y⟩⟩ := S.inhabited p
    refine (congrArg (fun s => s.app p y) (ConcreteCategory.congr_hom (h (op U)) x)).trans ?_
    symm
    change (A.globalLift c x).app p () = _
    unfold globalLift
    exact Sheets.ofCharts_app _ _ y
        ((Sheets.const S Unit).mkSec _ (Sheets.global_const S () U))

end Sh

namespace ToposInterop

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
variable {D E : Type*} [Category* D] [Category* E]
variable [HasWeakSheafify J E] [HasGlobalSectionsFunctor J E]

attribute [local implicit_reducible] Sheaf.coneΓ

def isoGlobal (F : D ⥤ Sheaf J E) (G : D ⥤ E)
    (π : ∀ A, (Functor.const _).obj (G.obj A) ⟶ (F.obj A).obj)
    (hπ : ∀ {A B} (f : A ⟶ B) (U : Cᵒᵖ),
      G.map f ≫ (π B).app U = (π A).app U ≫ (F.map f).hom.app U)
    (h : ∀ A, IsLimit (Cone.mk _ (π A))) :
    G ≅ F ⋙ Sheaf.Γ J E :=
  let e A : G.obj A ≅ _ :=
    (h A).conePointUniqueUpToIso (F.obj A).isLimitConeΓ
  have eq A U : (e A).hom ≫ (F.obj A).ΓRes U = (π A).app U :=
    (h A).conePointUniqueUpToIso_hom_comp _ U
  NatIso.ofComponents e (by
    intro A B f
    apply (F.obj B).isLimitConeΓ.hom_ext
    intro U
    simp only [Category.assoc, Functor.comp_map, Sheaf.coneΓ_π_app,
      Sheaf.ΓRes_naturality]
    rw [eq, ← Category.assoc, eq, hπ])

end ToposInterop

namespace AbSh

attribute [local implicit_reducible] Sh.const

@[implicit_reducible]
def globalFunctor (S : Site.{u}) : AbSh.{u,v} S ⥤ AddCommGrpCat.{max u v} where
  obj A := AddCommGrpCat.of A.Sections
  map f := AddCommGrpCat.ofHom (f.onSection (Sh.const S Unit))
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (globalFunctor S).Additive where
  map_add := rfl

def globalCone (A : AbSh S) : Cone A.presheaf where
  pt := (globalFunctor S).obj A
  π :=
    { app := fun U =>
        let t : (S.yon U.unop).Hom (Sh.const S Unit) :=
          ⟨_, (Sheets.global_const S () U.unop).map⟩
        AddCommGrpCat.ofHom (A.res t)
      naturality := fun _ _ _ => rfl }

def isLimitGlobalCone (A : AbSh S) : IsLimit A.globalCone :=
  isLimitOfReflects (forget _) (by
    change IsLimit A.toSh.globalCone
    exact A.toSh.isLimitGlobalCone)

end AbSh

variable {J : GrothendieckTopology S.Obj} (h : S.topology = J)

namespace Sh

def globalIso :
    globalFunctor S ≅ Site.shFunctor.{u,v} S h ⋙ Sheaf.Γ J _ :=
  ToposInterop.isoGlobal _ _ (fun A => A.globalCone.π)
    (fun _ _ => rfl) isLimitGlobalCone

end Sh

namespace AbSh

def globalIso :
    globalFunctor S ≅ Site.abFunctor.{u,v} S h ⋙ Sheaf.Γ J _ :=
  ToposInterop.isoGlobal _ _ (fun A => A.globalCone.π)
    (fun _ _ => rfl) isLimitGlobalCone

end AbSh

namespace ToposInterop

section
variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
variable {D E : Type*} [Category* D] [Category* E]
variable [HasWeakSheafify J E]
variable (P : D ⥤ Cᵒᵖ ⥤ E) (X : D ⥤ Sheaf J E)
variable (η : P ⟶ X ⋙ sheafToPresheaf J E)

def associatedNatIso (w : ∀ d, J.W (η.app d)) :
    P ⋙ presheafToSheaf J E ≅ X :=
  NatIso.ofComponents (fun d => associatedIso (X.obj d) (η.app d) (w d)) (by
    intro d d' f
    apply Sheaf.hom_ext
    change sheafifyMap J (P.map f) ≫ sheafifyLift J (η.app d') (X.obj d').property =
      sheafifyLift J (η.app d) (X.obj d).property ≫ (X.map f).hom
    refine sheafify_hom_ext J _ _ (X.obj d').property ?_
    erw [toSheafify_sheafifyLift_assoc, ← toSheafify_naturality_assoc, toSheafify_sheafifyLift]
    exact η.naturality f)

end

end ToposInterop

namespace Sh

attribute [local implicit_reducible] Sh.const

@[implicit_reducible]
def constantFunctor (S : Site.{u}) : Type v ⥤ Sh S where
  obj := const S
  map f := ⟨_,Sheets.map_const S f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def unitConstant : Functor.const _ ⟶
    (constantFunctor.{u,max u v} S ⋙ S.shFunctor h) ⋙ sheafToPresheaf J _ where
  app _ := {
    app U := ↾(fun x => Sheets.mkSec _ _ (Sheets.global_const S x U.unop))
    naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

lemma unitConstant_local (M : Type (max u v)) :
    Presheaf.IsLocallyInjective J ((unitConstant h).app M) ∧
    Presheaf.IsLocallySurjective J ((unitConstant h).app M) := by
  subst J
  constructor
  · constructor
    intro U x y e
    rw [S.mem_topology_iff]
    exact fun p t => ⟨_, t, 𝟙 _, S.map_id .., congrArg (fun z : (Sheets.const S M).Sec U.unop => z.app p t) e⟩
  · constructor
    intro U s
    change (Sheets.const S M).Sec U at s
    rw [S.mem_topology_iff]
    intro p t
    obtain ⟨V,t',i,e,x,hx⟩ := s.good p t
    exact ⟨V,t',i,e,x,Sheets.Hom.ext hx.symm⟩

def constantIso :
    constantSheaf J (Type (max u v)) ≅
      constantFunctor.{u,max u v} S ⋙ S.shFunctor h :=
  ToposInterop.associatedNatIso _ _ (unitConstant h) fun M =>
    (J.W_iff_isLocallyBijective _).mpr (unitConstant_local h M)

end Sh

namespace AbSh

@[implicit_reducible]
def constantFunctor (S : Site.{u}) : AddCommGrpCat.{v} ⥤ AbSh S where
  obj M := const S M
  map f := Hom.const S f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (constantFunctor S).Additive where
  map_add := rfl

def unitConstant : Functor.const _ ⟶
    (constantFunctor.{u,max u v} S ⋙ S.abFunctor h) ⋙ sheafToPresheaf J _ where
  app M := {
    app U := AddCommGrpCat.ofHom (AddMonoidHom.mk'
      (fun x : M => Sheets.mkSec _ _ (Sheets.global_const S x U.unop)) (fun _ _ => rfl))
    naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

lemma unitConstant_w (M : AddCommGrpCat.{max u v}) :
    J.W ((unitConstant h).app M) := by
  rw [J.W_iff_isLocallyBijective, Presheaf.isLocallySurjective_iff_whisker_forget]
  obtain ⟨⟨hi⟩,hs⟩ := Sh.unitConstant_local h M
  exact ⟨⟨hi⟩,hs⟩

def constantIso :
    constantSheaf J AddCommGrpCat.{max u v} ≅
      constantFunctor.{u,max u v} S ⋙ S.abFunctor h :=
  ToposInterop.associatedNatIso _ _ (unitConstant h) (unitConstant_w h)

theorem unit_constantIso (M : AddCommGrpCat.{max u v}) :
    toSheafify J ((Functor.const _).obj M) ≫ ((constantIso.{u,v} h).hom.app M).hom =
      (unitConstant.{u,v} h).app M :=
  ToposInterop.unit_associatedIso _ _ (unitConstant_w.{u,v} h M)

end AbSh

namespace Site

variable (S : Site.{u}) {J : GrothendieckTopology S.Obj} (h : S.topology = J)

@[implicit_reducible]
def yonFunctor : S.Obj ⥤ Sh S where
  obj := S.yon
  map f := S.yonMap f
  map_id _ := Sheets.Hom.ext (funext fun _ => funext fun _ => S.map_id ..)
  map_comp _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => S.map_comp ..)

def yonUnit : uliftYoneda.{u} ⟶
    (S.yonFunctor ⋙ S.shFunctor h) ⋙ sheafToPresheaf J _ where
  app _ := {
    app _ := ↾(fun f => S.yonMap f.down)
    naturality _ _ f := ConcreteCategory.hom_ext _ _ fun g =>
      S.yonFunctor.map_comp f.unop g.down }
  naturality _ _ f := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun g =>
    S.yonFunctor.map_comp g.down f)

lemma yonUnit_w (U : S.Obj) : J.W ((S.yonUnit h).app U) := by
  subst J
  rw [S.topology.W_iff_isLocallyBijective]
  constructor
  · constructor
    intro V f g e
    rw [S.mem_topology_iff]
    intro p x
    have eq := congrArg (fun a : (S.chart U).Sec V.unop => a p x) e
    obtain ⟨W,y,i,e',h⟩ := S.refine_eq f.down g.down x eq
    exact ⟨W,y,i,e',congrArg ULift.up h⟩
  · constructor
    intro V s
    change (S.chart U).Sec V at s
    rw [S.mem_topology_iff]
    intro p x
    obtain ⟨W,y,i,e,f,h⟩ := s.good p x
    exact ⟨W,y,i,e,⟨f⟩,Sheets.Hom.ext h⟩

def yonIso :
    uliftYoneda ⋙ presheafToSheaf J (Type u) ≅ S.yonFunctor ⋙ S.shFunctor h :=
  ToposInterop.associatedNatIso _ _ (S.yonUnit h) (S.yonUnit_w h)

end Site

lemma Sh.globalIso_res (A : Sh.{u,v} S) (U : S.Objᵒᵖ) :
    (Sh.globalIso h).hom.app A ≫ (A.toSheaf h).ΓRes U = A.globalCone.π.app U :=
  A.isLimitGlobalCone.conePointUniqueUpToIso_hom_comp (A.toSheaf h).isLimitConeΓ U

lemma AbSh.globalIso_res (A : AbSh.{u,v} S) (U : S.Objᵒᵖ) :
    (AbSh.globalIso h).hom.app A ≫ (A.toSheaf h).ΓRes U = A.globalCone.π.app U :=
  A.isLimitGlobalCone.conePointUniqueUpToIso_hom_comp (A.toSheaf h).isLimitConeΓ U

namespace AbSh

/-- Constant/global sections adjunction. -/
def constantGlobalAdj (S : Site.{u}) :
    constantFunctor.{u,max u v} S ⊣ globalFunctor S where
  unit :=
    { app := fun M => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun x : M => Sheets.mkGlobal _ _ (Sheets.global_const S x)) (fun _ _ => rfl))
      naturality := fun _ _ _ => rfl }
  counit :=
    { app := fun A => {
        app := fun p => Sheets.evalAdd _ A.sheets p ()
        map := Sheets.map_from_const (fun x : A.Sections => x.isGlobal) }
      naturality := fun _ _ _ => rfl }
  left_triangle_components _ := rfl
  right_triangle_components _ := rfl

end AbSh

namespace ToposInterop

lemma adj_res {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {D : Type*} [Category* D] [HasWeakSheafify J D] [HasGlobalSectionsFunctor J D]
    {X : D} {Y : Sheaf J D} (f : (constantSheaf J D).obj X ⟶ Y)
    (U : Cᵒᵖ) :
    ((constantSheafΓAdj J D).homEquiv X Y) f ≫ Y.ΓRes U =
      (toSheafify J ((Functor.const _).obj X) ≫ f.hom).app U := by
  have h : Sheaf.ΓHomEquiv (F := Y) (toSheafify J ((Functor.const _).obj X) ≫ f.hom) =
      ((constantSheafΓAdj J D).homEquiv X Y) f := by
    change ((constantSheafΓAdj J D).homEquiv X Y)
      (((sheafificationAdjunction J D).homEquiv _ Y).symm _) = _
    exact congrArg _ (((sheafificationAdjunction J D).homEquiv _ Y).symm_apply_apply f)
  rw [← h]
  exact Y.isLimitConeΓ.fac ⟨_, _⟩ U

end ToposInterop

lemma AbSh.constant_global_mate
    {M : AddCommGrpCat.{max u v}} {A : AbSh.{u,max u v} S}
    (f : (constantFunctor S).obj M ⟶ A) :
    ((constantSheafΓAdj J _).homEquiv M (A.toSheaf h))
      ((constantIso h).hom.app M ≫ (S.abFunctor h).map f) =
      ((constantGlobalAdj S).homEquiv M A) f ≫ (globalIso h).hom.app A := by
  apply (A.toSheaf h).isLimitConeΓ.hom_ext
  intro j
  erw [Sheaf.coneΓ_π_app, ToposInterop.adj_res,
    Category.assoc _ ((globalIso h).hom.app A), AbSh.globalIso_res h A j]
  change (toSheafify J ((Functor.const _).obj M) ≫ ((constantIso h).hom.app M).hom ≫
    ((S.abFunctor h).map f).hom).app j = _
  erw [← Category.assoc, unit_constantIso]
  rfl

end OAI.NumberTheory.Transcendence
