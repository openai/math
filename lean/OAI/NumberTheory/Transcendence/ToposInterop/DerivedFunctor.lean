module

public import OAI.NumberTheory.Transcendence.CxSh.Universe
public import OAI.NumberTheory.Transcendence.ToposInterop.Godement

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory DerivedCategory ToposInterop

universe u v w
variable {S : Site.{u}} {J : GrothendieckTopology S.Obj}
variable (h : S.topology = J)
variable {A B : CxSh.{u,v} S}

namespace CxSh

def modelAug (A : CxSh S) :
    A.model h ⟶ A.god.model h :=
  A.augment.toModel h

lemma modelAug_naturality (g : A.Hom B) :
    A.modelAug h ≫ g.god.model h = g.model h ≫ B.modelAug h :=
  Hom.toModel_square h _ _ _ _ g.augment.symm

namespace BoundedBelow

lemma plus (hA : A.BoundedBelow) :
    CochainComplex.plus _ (A.model h) :=
  (A.plus_model_iff h).mpr hA

lemma quasiIso_modelAug (hA : A.BoundedBelow) :
    QuasiIso (A.modelAug h) :=
  (A.augment.quasiIso_toModel_iff h).mpr (A.augment_qiso hA)

end BoundedBelow

section

variable {D : Type*} [Category* D] [Abelian D]
variable (F : Sheaf J AddCommGrpCat.{max u v} ⥤ D) [F.Additive]

/-- A model for RF on a bounded-below complex. -/
structure RFModel (A : CxSh.{u,v} S) (X : CochainComplex D ℤ) where
  boundedBelow : A.BoundedBelow
  iso : X ≅ (onCx F).obj (A.god.model h)
  computes : Computes F (A.god.model h)

variable {h F}
variable [HasDerivedCategory (Sheaf J AddCommGrpCat.{max u v})] [HasDerivedCategory D]
variable {X Y : CochainComplex D ℤ}

/-- Canonical comparison with Mathlib's `rightDerivedFunctorPlus`. -/
def RFModel.compare (m : RFModel h F A X) :
    Q.obj X ≅ RF.obj F (m.boundedBelow.plus h) :=
  Q.mapIso m.iso ≪≫
    RF.byResolution F _ (A.modelAug h) (m.boundedBelow.quasiIso_modelAug h) m.computes

lemma RFModel.naturality (m : RFModel h F A X) (n : RFModel h F B Y)
    (f : A.Hom B) (g : X ⟶ Y)
    (e : g ≫ n.iso.hom = m.iso.hom ≫ (onCx F).map (f.god.model h)) :
    Q.map g ≫ n.compare.hom = m.compare.hom ≫ RF.map F _ _ (f.model h) := by
  unfold compare
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Q.map_comp_assoc, e, Q.map_comp, Category.assoc]
  congr 1
  exact RF.byResolution_naturality F _ _ _ _ _ _ _ _ _ _ (modelAug_naturality h f)

end

section Sections

variable (U : Sh.{u,w} S)
variable (F : Sheaf J AddCommGrpCat.{max u v} ⥤ AddCommGrpCat.{max u v w}) [F.Additive]
variable (e : AbSh.secFunctor U ≅ Site.abFunctor.{u,max u v} S h ⋙ F)

def secIso (X : CxSh.{u,max u v} S) :
    Cx.toCochain.obj (X.sectionCx U) ≅ (onCx F).obj (X.model h) :=
  X.sectionIso U ≪≫ (NatIso.mapHomologicalComplex e _).app X.complex

lemma secIso_naturality {X Y : CxSh.{u,max u v} S} (f : X.Hom Y) :
    Cx.toCochain.map (f.onSection U) ≫ (secIso h U F e Y).hom =
      (secIso h U F e X).hom ≫ (onCx F).map (f.model h) :=
  HomologicalComplex.hom_ext _ _ (fun i => e.hom.naturality (f.term i))

def secRFModel (hA : A.BoundedBelow) :
    RFModel h F A (Cx.toCochain.obj (A.cochains U)) where
  boundedBelow := hA
  iso := A.god.secIso h U F e
  computes := (hA.computes_sec_god U).transport_left (S.abFunctor h) F e

variable [HasDerivedCategory (Sheaf J AddCommGrpCat.{max u v})]
  [HasDerivedCategory AddCommGrpCat.{max u v w}]

lemma secRFModel_naturality (hA : A.BoundedBelow) (hB : B.BoundedBelow) (f : A.Hom B) :
    Q.map (Cx.toCochain.map (f.onCochains U)) ≫ (secRFModel h U F e hB).compare.hom =
      (secRFModel h U F e hA).compare.hom ≫ RF.map F _ _ (f.model h) :=
  RFModel.naturality _ _ f _ (secIso_naturality h U F e f.god)

end Sections

end CxSh

namespace ToposInterop

scoped instance gammaAdditive {C : Type u} [Category.{0} C] (J : GrothendieckTopology C) :
    (Sheaf.Γ J AddCommGrpCat.{max u v}).Additive :=
  Functor.additive_of_preserves_binary_products _

scoped instance secAdditive {C : Type u} [Category.{0} C] (J : GrothendieckTopology C) (U : Cᵒᵖ) :
    ((sheafSections J AddCommGrpCat.{max u v}).obj U).Additive where
  map_add := rfl


end ToposInterop

open scoped ToposInterop

namespace CxSh

section Global

def globalRFModel (hA : A.BoundedBelow) :
    RFModel h (Sheaf.Γ J AddCommGrpCat.{max u v}) A (Cx.toCochain.obj A.Rsections) :=
  secRFModel h (Sh.const S Unit) _ (AbSh.globalIso h) hA

variable [HasDerivedCategory (Sheaf J AddCommGrpCat.{max u v})]
  [HasDerivedCategory AddCommGrpCat.{max u v}]

lemma globalRFModel_naturality (hA : A.BoundedBelow) (hB : B.BoundedBelow) (f : A.Hom B) :
    Q.map (Cx.toCochain.map f.rg) ≫ (globalRFModel h hB).compare.hom =
      (globalRFModel h hA).compare.hom ≫ RF.map _ _ _ (f.model h) :=
  secRFModel_naturality h (Sh.const S Unit) _ (AbSh.globalIso h) hA hB f

end Global

def chartRFModel (hA : A.BoundedBelow) (U : S.Objᵒᵖ) :
    RFModel h ((sheafSections J AddCommGrpCat.{max u v}).obj U) A
      (Cx.toCochain.obj (A.cochains (S.yon U.unop))) :=
  secRFModel h (S.yon U.unop) ((sheafSections J _).obj U) (Iso.refl _) hA

end CxSh

namespace Geom

variable {T : Site.{w}} {K : GrothendieckTopology T.Obj}
variable (k : T.topology = K)
variable (f : Geom S T)
variable (F : Sheaf J AddCommGrpCat.{max u v} ⥤
  Sheaf K AddCommGrpCat.{max u v w}) [F.Additive]
variable (e : pushAbFunctor.{u,w,max u v} f ⋙ T.abFunctor k ≅ S.abFunctor h ⋙ F)

def modelPushIso (X : CxSh.{u,max u v} S) :
    (f.pushCx X).model k ≅ (onCx F).obj (X.model h) :=
  (onCx (T.abFunctor k)).mapIso (f.pushIso X) ≪≫
    (NatIso.mapHomologicalComplex e _).app X.complex

lemma modelPushIso_naturality {X Y : CxSh.{u,max u v} S} (g : X.Hom Y) :
    (g.push f).model k ≫ (modelPushIso h k f F e Y).hom =
      (modelPushIso h k f F e X).hom ≫ (onCx F).map (g.model h) :=
  HomologicalComplex.hom_ext _ _ (fun i => e.hom.naturality (g.term i))

def pushRFModel (hA : A.BoundedBelow) :
    CxSh.RFModel h F A ((f.Rpush A).model k) where
  boundedBelow := hA
  iso := modelPushIso h k f F e A.god
  computes := (hA.computes_push_god f).transport (S.abFunctor h) (T.abFunctor k) F e

lemma pushRFModel_naturality [HasDerivedCategory (Sheaf J AddCommGrpCat.{max u v})]
    [HasDerivedCategory (Sheaf K AddCommGrpCat.{max u v w})]
    (hA : A.BoundedBelow) (hB : B.BoundedBelow) (g : A.Hom B) :
    Q.map ((g.Rpush f).model k) ≫ (pushRFModel h k f F e hB).compare.hom =
      (pushRFModel h k f F e hA).compare.hom ≫ RF.map F _ _ (g.model h) :=
  CxSh.RFModel.naturality _ _ g _ (modelPushIso_naturality h k f F e g.god)

/-- If a pushforward is not already chosen, one can always transport. -/
theorem exists_mathlib_push :
    ∃ G : Sheaf J AddCommGrpCat.{max u v} ⥤ Sheaf K AddCommGrpCat.{max u v w},
      G.Additive ∧ Nonempty (pushAbFunctor.{u,w,max u v} f ⋙ T.abFunctor k ≅ S.abFunctor h ⋙ G) :=
  let E := Site.abEquivSheaf.{u,v} S h
  let H := pushAbFunctor.{u,w,max u v} f ⋙ T.abFunctor k
  have : E.inverse.Additive := Functor.additive_of_preserves_binary_products _
  ⟨E.inverse ⋙ H, inferInstance,
    ⟨H.leftUnitor.symm ≪≫ Functor.isoWhiskerRight E.unitIso H ≪≫ Functor.associator ..⟩⟩

end Geom
end OAI.NumberTheory.Transcendence
