module

public import OAI.NumberTheory.Transcendence.Geom.AbelianSheaves
public import OAI.NumberTheory.Transcendence.ToposInterop.GlobalSections
public import OAI.NumberTheory.Transcendence.Geo.Topos.SkySplit
public import OAI.NumberTheory.Transcendence.CxSh.CohomologySheaf
public import OAI.NumberTheory.Transcendence.ToposInterop.Acyclic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

/-!
# Godement resolutions compute derived functors

After the universe for stalks is big enough, there are enough
injectives and every bounded-below complex admits a quasi-isomorphism
to a bounded-below complex of injectives. Since an injective is a
retract of a skyscraper, the `SkySplit` results already proven imply
that applying this to `A.god` computes derived sections and derived
direct images, i.e. the quasi-isomorphism remains one on applying
the functor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory

universe u v w

namespace ToposInterop

scoped instance sheafGrothendieck {C : Type u} [Category.{0} C] (J : GrothendieckTopology C) :
    IsGrothendieckAbelian.{max u v} (Sheaf J AddCommGrpCat.{max u v}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall J _

scoped instance abGrothendieck (S : Site.{u}) :
    IsGrothendieckAbelian.{max u v} (AbSh.{u,max u v} S) :=
  .of_equivalence (S.abEquivSheaf rfl).symm

end ToposInterop
open ToposInterop

variable {S : Site.{u}}

namespace AbSh

theorem skySplit_of_injective (A : AbSh.{u,max u v} S) [Injective A] : A.SkySplit :=
  have : Mono (X := A) (Y := A.sky) A.coact :=
    (mono_iff (A.coact : A ⟶ A.sky)).mpr fun p => Function.LeftInverse.injective (A.sheets.extract_coact p)
  Injective.factors (𝟙 A) (A.coact : A ⟶ A.sky)

@[implicit_reducible]
def secFunctor (U : Sh.{u,w} S) :
    AbSh.{u,v} S ⥤ AddCommGrpCat.{max u v w} where
  obj A := AddCommGrpCat.of (U.sheets.Hom A.sheets)
  map f := AddCommGrpCat.ofHom (f.onSection U)
  map_id _ := rfl
  map_comp _ _ := rfl

instance (U : Sh S) : (secFunctor U).Additive where
  map_add := rfl

end AbSh

namespace CxSh

lemma BoundedBelow.exists_injective {A : CxSh.{u,max u v} S} (h : A.BoundedBelow) :
    ∃ (I : CxSh.{u,max u v} S) (j : A.Hom I), I.BoundedBelow ∧
      (∀ i, Injective (I.term i)) ∧ j.Qiso := by
  obtain ⟨I,k,⟨b,hI⟩,inj,q⟩ :=
    ToposInterop.exists_injective A.complex ((A.plus_iff).mpr h)
  obtain ⟨j,e⟩ := (toComplex S).map_surjective (k ≫ (isoOfComplex I).inv)
  refine ⟨ofComplex I,j,⟨b,((ofComplex I).isStrictlyGE_iff _).mp ?_⟩,inj,j.quasiIso_iff.mp ?_⟩
  · rw [CochainComplex.isStrictlyGE_iff] at hI ⊢; exact @hI
  · change QuasiIso ((toComplex S).map j)
    rw [e]
    infer_instance


def sectionIso (A : CxSh S) (U : Sh S) :
    Cx.toCochain.obj (A.sectionCx U) ≅ (onCx (AbSh.secFunctor U)).obj A.complex :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j h
    change 𝟙 _ ≫ (AbSh.secFunctor U).map (A.complex.d i j) = _ ≫ _
    rw [complex_d _ h, Cx.toCochain_obj_d_eq _ h]
    rfl)

lemma sectionIso_naturality {A B : CxSh S} (f : A.Hom B) (U : Sh S) :
    Cx.toCochain.map (f.onSection U) ≫ (B.sectionIso U).hom =
      (A.sectionIso U).hom ≫ (onCx (AbSh.secFunctor U)).map f.complex :=
  rfl

lemma quasiIso_onSection {A B : CxSh S} (f : A.Hom B) (U : Sh S)
    (h : (f.onSection U).Qiso) :
    QuasiIso ((onCx (AbSh.secFunctor U)).map f.complex) :=
  (quasiIso_iff_of_arrow_mk_iso _ _
    (CategoryTheory.Arrow.isoMk (A.sectionIso U) (B.sectionIso U)
      (sectionIso_naturality f U).symm)).mp ((Cx.qiso_toCochain_iff _).mpr h)

namespace BoundedBelow

theorem computes_sec {A : CxSh.{u,max u v} S} (h : A.BoundedBelow)
    (U : Sh S) (hU : (A.intoCochains U).Qiso) :
    Computes (AbSh.secFunctor U) A.complex := by
  obtain ⟨I,j,hI,inj,q⟩ := h.exists_injective
  refine ⟨A.plus_iff.mpr h, I.complex, j.complex, I.plus_iff.mpr hI,
    inj, j.quasiIso_iff.mpr q, quasiIso_onSection j U ?_⟩
  apply (I.intoCochains_qiso hI U (fun i =>
    ((I.term i).skySplit_of_injective).exactOn U)).cancel_left
  rw [j.intoCochains]
  exact (q.onCochains U).comp hU

theorem computes_sec_god {A : CxSh S} (h : A.BoundedBelow) (U : Sh S) :
    Computes (AbSh.secFunctor U) A.god.complex :=
  h.god.computes_sec U (A.god_intoCochains_qiso h U)

theorem computes_global_god {A : CxSh S} (h : A.BoundedBelow) :
    Computes (AbSh.globalFunctor S) A.god.complex :=
  h.computes_sec_god (Sh.const S Unit)

end BoundedBelow
end CxSh

variable {T : Site.{v}}

namespace Geom


variable (f : Geom S T)

def pushIso (A : CxSh S) :
    (f.pushCx A).complex ≅ (onCx f.pushAbFunctor).obj A.complex :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j h
    change 𝟙 _ ≫ f.pushAbFunctor.map (A.complex.d i j) = _ ≫ _
    rw [A.complex_d h, CxSh.complex_d _ h]
    rfl)

lemma pushIso_naturality {A B : CxSh S} (g : A.Hom B) :
    (g.push f).complex ≫ (f.pushIso B).hom =
      (f.pushIso A).hom ≫ (onCx f.pushAbFunctor).map g.complex :=
  rfl

lemma quasiIso_push {A B : CxSh S} (g : A.Hom B) (h : (g.push f).Qiso) :
    QuasiIso ((onCx f.pushAbFunctor).map g.complex) :=
  (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (f.pushIso A) (f.pushIso B) (f.pushIso_naturality g).symm)).mp
      ((g.push f).quasiIso_iff.mpr h)

end Geom

namespace CxSh.BoundedBelow

theorem computes_push {A : CxSh.{u,max u w} S} (h : A.BoundedBelow)
    (f : Geom S T) (hq : (f.pushToR A).Qiso) :
    Computes f.pushAbFunctor A.complex := by
  obtain ⟨I,j,hI,inj,q⟩ := h.exists_injective
  refine ⟨A.plus_iff.mpr h, I.complex, j.complex, I.plus_iff.mpr hI,
    inj, j.quasiIso_iff.mpr q, f.quasiIso_push j ?_⟩
  apply (f.pushToR_qiso_of_exactOn hI (fun _ i =>
    ((I.term i).skySplit_of_injective).exactOn _)).cancel_left
  rw [j.pushToR]
  exact (q.Rpush f).comp hq

theorem computes_push_god {A : CxSh S} (h : A.BoundedBelow) (f : Geom S T) :
    Computes f.pushAbFunctor A.god.complex :=
  h.god.computes_push f (f.pushToR_qiso (fun _ => A.god_intoCochains_qiso h _))

end CxSh.BoundedBelow

end OAI.NumberTheory.Transcendence
