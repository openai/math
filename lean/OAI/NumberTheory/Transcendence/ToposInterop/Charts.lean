module

public import OAI.NumberTheory.Transcendence.Geom.AbelianSheaves
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Sites.Pullback

/-!
# Chart maps

If a geometric map is presented by a functor on charts, this
functor is continuous. Identify the induced direct image (by
evaluation on charts) and inverse image (mate).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

namespace ToposInterop

variable {C₁ C₂ D₁ D₂ : Type*}
variable [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
variable {L₁ : C₁ ⥤ D₁} {R₁ : D₁ ⥤ C₁}
variable {L₂ : C₂ ⥤ D₂} {R₂ : D₂ ⥤ C₂}
variable (a : L₁ ⊣ R₁) (b : L₂ ⊣ R₂)
variable {F : C₁ ⥤ C₂} {G : D₁ ⥤ D₂}
variable (e : R₁ ⋙ F ≅ G ⋙ R₂)


def leftAdjointMap : F ⋙ L₂ ⟶ L₁ ⋙ G :=
  (mateEquiv a b).symm e.hom

lemma leftAdjointMap_adj {X : C₁} {Y : D₁} (f : L₁.obj X ⟶ Y) :
    (b.homEquiv (F.obj X) (G.obj Y)) ((leftAdjointMap a b e).app X ≫ G.map f) =
      F.map ((a.homEquiv X Y) f) ≫ e.hom.app Y := by
  rw [b.homEquiv_unit, a.homEquiv_unit, F.map_comp, R₂.map_comp,
    Category.assoc, show F.map (R₁.map f) ≫ e.hom.app Y =
      e.hom.app _ ≫ R₂.map (G.map f) from e.hom.naturality f,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (fun t => t ≫ R₂.map (G.map f)) (unit_mateEquiv_symm a b e.hom X).symm

include a in
lemma rightAdjointAcross
    (P : C₁ ≌ C₂) (Q : D₁ ≌ D₂)
    (g : R₁ ⋙ P.functor ≅ Q.functor ⋙ R₂) :
    R₂.IsRightAdjoint := by
  have := a.isRightAdjoint
  exact Functor.isRightAdjoint_of_iso (Functor.isoWhiskerLeft Q.inverse g ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight Q.counitIso R₂ ≪≫
      Functor.leftUnitor R₂)

variable [F.Full] [F.Faithful] [G.IsEquivalence]

instance : IsIso (leftAdjointMap a b e) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  have H (Y : D₁) : Function.Bijective
      (fun f : G.obj (L₁.obj X) ⟶ G.obj Y => (leftAdjointMap a b e).app X ≫ f) := by
    have hf : Function.Bijective (F.map : (X ⟶ R₁.obj Y) → _) :=
      ⟨F.map_injective,F.map_surjective⟩
    have hg : Function.Bijective (G.map : (L₁.obj X ⟶ Y) → _) :=
      ⟨G.map_injective,G.map_surjective⟩
    rw [← hg.of_comp_iff, ← (b.homEquiv (F.obj X) (G.obj Y)).bijective.of_comp_iff']
    simp only [Function.comp_def, leftAdjointMap_adj]
    exact (e.app Y).homToEquiv.bijective.comp (hf.comp (a.homEquiv X Y).bijective)
  rw [isIso_iff_coyoneda_map_bijective]
  intro Y
  let i := G.objObjPreimageIso Y
  rw [← i.homToEquiv.bijective.of_comp_iff]
  change Function.Bijective (fun f => (leftAdjointMap a b e).app X ≫ f ≫ i.hom)
  simp only [← Category.assoc]
  exact i.homToEquiv.bijective.comp (H _)

def leftAdjointComparison : F ⋙ L₂ ≅ L₁ ⋙ G :=
  asIso (leftAdjointMap a b e)

end ToposInterop

namespace Geom

open scoped ToposInterop
open Opposite

universe u v w

variable {S : Site.{u}} {T : Site.{v}}

/-- Chart-level witness that a geometric map induces the usual map on
sheaves for a given functor on charts. The given sections identify
the two inverse images of each representable. -/
structure Models (f : Geom S T) (F : T.Obj ⥤ S.Obj) where
  sec (U : T.Obj) : (f.over U).Sec (F.obj U)
  bijective (U : T.Obj) (p : S.pt) : Function.Bijective (sec U p)
  natural {U V : T.Obj} (i : U ⟶ V) (p : S.pt) (x : S.ptOver (F.obj U) p) :
    T.map i (f p) (sec U p x) = sec V p (S.map (F.map i) p x)

namespace Models

variable {f : Geom S T} {F : T.Obj ⥤ S.Obj}
variable (m : Models f F)
variable {A : S.pt → Type*} {a : Sheets A}

def eval (U : T.Obj) (s : (f.pushSheets a).Sec U) : a.Sec (F.obj U) :=
  (f.fromPushSec s).comp (m.sec U)

lemma eval_app (U : T.Obj) (s : (f.pushSheets a).Sec U)
    (p : S.pt) (x : S.ptOver (F.obj U) p) :
    m.eval U s p x = f.counit a p (s (f p) (m.sec U p x)) :=
  rfl

lemma eval_res {U V : T.Obj} (i : U ⟶ V) (s : (f.pushSheets a).Sec V) :
    m.eval U (s.res i) = (m.eval V s).res (F.map i) := by
  ext
  simp only [eval_app, Sheets.Hom.res_app, m.natural]

lemma bijective_eval (U : T.Obj) : Function.Bijective (m.eval (a := a) U) := by
  constructor
  · intro s t e
    rw [← f.pushSec_fromPushSec s, ← f.pushSec_fromPushSec t]
    congr 1
    ext p x
    obtain ⟨x,rfl⟩ := (m.bijective U p).surjective x
    exact congrArg (fun v : a.Sec (F.obj U) => v p x) e
  · intro s
    let e p := Equiv.ofBijective _ (m.bijective U p)
    let t : (f.over U).Hom (S.chart (F.obj U)) :=
      ⟨fun p => (e p).symm,
       fun _ _ h => (m.sec U).map.reflect (fun p => (m.bijective U p).injective)
         (h.congr fun p _ => ((e p).apply_symm_apply _).symm)⟩
    refine ⟨f.pushSec (s.comp t), ?_⟩
    ext p x
    exact congrArg (s p) ((e p).symm_apply_apply x)

def evalAdd [∀ p, AddCommGroup (A p)] [a.Additive] (U : T.Obj) :
    (f.pushSheets a).Sec U →+ a.Sec (F.obj U) :=
  AddMonoidHom.mk' (m.eval U) (by intros; ext; exact f.counit_add ..)


def evalIso (A : Sh.{u,max u v w} S) :
    (f.pushSh A).presheaf ≅ F.op ⋙ A.presheaf :=
  NatIso.ofComponents (fun U => (Equiv.ofBijective _ (m.bijective_eval U.unop)).toIso)
    (fun i => ConcreteCategory.hom_ext _ _ (m.eval_res i.unop))

def evalIsoAdd (A : AbSh.{u,max u v w} S) :
    (f.pushAb A).presheaf ≅ F.op ⋙ A.presheaf :=
  NatIso.ofComponents (fun U =>
      (AddEquiv.ofBijective (m.evalAdd U.unop) (m.bijective_eval U.unop)).toAddCommGrpIso)
    (fun i => ConcreteCategory.hom_ext _ _ (m.eval_res i.unop))

variable {J : GrothendieckTopology S.Obj} {K : GrothendieckTopology T.Obj}
variable (h : S.topology = J) (k : T.topology = K)

include m h k in
lemma isContinuous : F.IsContinuous K J where
  op_comp_isSheaf_of_types X := by
    let A := S.assocSh X.obj
    rw [← isSheaf_iff_isSheaf_of_type]
    let e := (sheafToPresheaf _ _).mapIso (S.eqvAssocSh h X)
    exact (Presheaf.isSheaf_of_iso_iff
      (Functor.isoWhiskerLeft F.op e |>.trans (m.evalIso A).symm)).mpr
      ((f.pushSh A).toSheaf k).property

section

variable [F.IsContinuous K J]

def pushIso :
    pushFunctor.{u,v,max u v w} f ⋙ T.shFunctor k ≅
    Site.shFunctor.{u,max u v w} S h ⋙ F.sheafPushforwardContinuous _ K J :=
  NatIso.ofComponents
    (fun A => (fullyFaithfulSheafToPresheaf K _).preimageIso (m.evalIso A))
    (by
      intro X Y g
      refine Sheaf.hom_ext (NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun s =>
        Sheets.Hom.ext (funext fun p => funext fun x => ?_)))
      exact f.counit_pushHom g _)

def pushAbIso :
    pushAbFunctor.{u,v,max u v w} f ⋙ T.abFunctor k ≅
    Site.abFunctor.{u,max u v w} S h ⋙ F.sheafPushforwardContinuous _ K J :=
  NatIso.ofComponents
    (fun A => (fullyFaithfulSheafToPresheaf K _).preimageIso (m.evalIsoAdd A))
    (by
      intro X Y g
      refine Sheaf.hom_ext (NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun s =>
        Sheets.Hom.ext (funext fun p => funext fun x => ?_)))
      exact f.counit_pushAbHom g _ _)

def pullIso
    {L : Sheaf K (Type (max u v w)) ⥤ Sheaf J (Type (max u v w))}
    (adj : L ⊣ F.sheafPushforwardContinuous _ K J) :
    Site.shFunctor.{v,max u v w} T k ⋙ L ≅
    pullFunctor.{u,v,max u v w} f ⋙ S.shFunctor h :=
  letI : (Site.shFunctor.{u,max u v w} S h).IsEquivalence :=
    (Site.shEquivSheaf.{u,max v w} S h).isEquivalence_functor
  ToposInterop.leftAdjointComparison (adjunction.{u,v,w} f) adj (pushIso.{u,v,w} m h k)

include m h k in
lemma rightAdjoint :
    (F.sheafPushforwardContinuous (Type (max u v w)) K J).IsRightAdjoint :=
  ToposInterop.rightAdjointAcross (adjunction.{u,v,w} f)
    (Site.shEquivSheaf.{v,max u w} T k) (Site.shEquivSheaf.{u,max v w} S h)
    (pushIso.{u,v,w} m h k)

def pullbackIso :
    letI := rightAdjoint.{u,v,w} m h k
    Site.shFunctor.{v,max u v w} T k ⋙ F.sheafPullback _ K J ≅
      pullFunctor.{u,v,max u v w} f ⋙ S.shFunctor h :=
  letI := rightAdjoint.{u,v,w} m h k
  pullIso.{u,v,w} m h k (F.sheafAdjunctionContinuous _ K J)

def pullAbIso
    {L : Sheaf K AddCommGrpCat.{max u v w} ⥤ Sheaf J AddCommGrpCat.{max u v w}}
    (adj : L ⊣ F.sheafPushforwardContinuous _ K J) :
    Site.abFunctor.{v,max u v w} T k ⋙ L ≅
    pullAbFunctor.{u,v,max u v w} f ⋙ S.abFunctor h :=
  letI : (Site.abFunctor.{u,max u v w} S h).IsEquivalence :=
    (Site.abEquivSheaf.{u,max v w} S h).isEquivalence_functor
  ToposInterop.leftAdjointComparison (abAdjunction.{u,v,w} f) adj (pushAbIso.{u,v,w} m h k)

include m h k in
lemma rightAdjointAb :
    (F.sheafPushforwardContinuous AddCommGrpCat.{max u v w} K J).IsRightAdjoint :=
  ToposInterop.rightAdjointAcross (abAdjunction.{u,v,w} f)
    (Site.abEquivSheaf.{v,max u w} T k) (Site.abEquivSheaf.{u,max v w} S h)
    (pushAbIso.{u,v,w} m h k)

def pullbackAbIso :
    letI := rightAdjointAb.{u,v,w} m h k
    Site.abFunctor.{v,max u v w} T k ⋙ F.sheafPullback _ K J ≅
      pullAbFunctor.{u,v,max u v w} f ⋙ S.abFunctor h :=
  letI := rightAdjointAb.{u,v,w} m h k
  pullAbIso.{u,v,w} m h k (F.sheafAdjunctionContinuous _ K J)

end

end Models
end Geom
end OAI.NumberTheory.Transcendence
