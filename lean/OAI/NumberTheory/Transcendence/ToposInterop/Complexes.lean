module

public import OAI.NumberTheory.Transcendence.ToposInterop.ExactStalks
public import OAI.NumberTheory.Transcendence.Geo.Topos.Godement
public import OAI.NumberTheory.Transcendence.Cx.Cohomology
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.Algebra.Homology.HomotopyCategory.Plus
public import Mathlib.Algebra.Category.Grp.Zero

/-!
# Complexes of abelian sheaves

Compatibility with `CochainComplex` (both `AbSh` and Mathlib
abelian sheaves), exactness and boundedness. As in Cx, we freely
identify **objects** (terms, stalks) by definitional equality, but
need equalities on differentials (only defined for neighboring indices
in our library).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Limits

universe u v
variable {S : Site.{u}}

namespace ToposInterop

scoped instance (S : Site.{u}) : Category (CxSh.{u,v} S) where
  Hom := CxSh.Hom
  id := CxSh.Hom.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

scoped instance (S : Site.{u}) : Preadditive (CxSh.{u,v} S) where
  homGroup A B := (inferInstance : AddCommGroup (A.Hom B))
  add_comp A B C f g h := by
    refine CxSh.Hom.ext fun p => Cx.Hom.ext fun i x => ?_
    exact map_add ((h.app p).f i) _ _
  comp_add _ _ _ _ _ _ := rfl

end ToposInterop

open scoped ToposInterop
namespace CxSh

variable {A B : CxSh.{u,v} S}

@[implicit_reducible]
def complex (A : CxSh.{u,v} S) : CochainComplex (AbSh S) ℤ where
  X := A.term
  d i j := {
    app := fun p => ((Cx.toCochain.obj (A.stalk p)).d i j).hom
    map := by
      by_cases h : i+1=j
      · simp only [Cx.toCochain_obj_d_eq _ h]
        exact A.d_map h
      · simp only [(Cx.toCochain.obj _).shape i j h]
        exact fun _ _ _ => Sheets.good_zero _ _
  }
  shape i j h := AbSh.Hom.ext (funext fun p => congrArg AddCommGrpCat.Hom.hom ((Cx.toCochain.obj (A.stalk p)).shape _ _ h))
  d_comp_d' i j k _ _ := AbSh.Hom.ext (funext fun p =>
    congrArg AddCommGrpCat.Hom.hom ((Cx.toCochain.obj (A.stalk p)).d_comp_d i j k))

lemma complex_d (A : CxSh S) {i j} (h : i+1=j) :
    A.complex.d i j = A.d h :=
  AbSh.Hom.ext (funext fun _ => congrArg AddCommGrpCat.Hom.hom (Cx.toCochain_obj_d_eq _ h))

def Hom.complex (f : A.Hom B) : A.complex ⟶ B.complex where
  f := f.term
  comm' i j _ := AbSh.Hom.ext (funext fun p =>
    congrArg AddCommGrpCat.Hom.hom ((Cx.toCochain.map (f.app p)).comm i j))

@[implicit_reducible]
def toComplex (S : Site.{u}) : CxSh.{u,v} S ⥤ CochainComplex (AbSh S) ℤ where
  obj := complex
  map := Hom.complex
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (toComplex S).Additive where
  map_add := rfl

@[implicit_reducible]
def ofComplex (K : CochainComplex (AbSh.{u,v} S) ℤ) : CxSh S where
  stalk p := Cx.ofCochain.obj (((AbSh.stalkFunctor p).mapHomologicalComplex _).obj K)
  sheets i := (K.X i).sheets
  additive i := (K.X i).additive
  d_map {i j} _ := (K.d i j).map

def isoOfComplex (K : CochainComplex (AbSh.{u,v} S) ℤ) :
    (ofComplex K).complex ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (fun i => Iso.refl (K.X i))
    (fun _ _ h => by rw [complex_d _ h]; rfl)

instance : (toComplex S).Faithful where
  map_injective {A B _ _} h := Hom.ext fun p => Cx.Hom.ext fun i x =>
    congrArg (fun k : A.complex ⟶ B.complex => (k.f i).app p x) h

instance : (toComplex S).Full where
  map_surjective {A B} f :=
    ⟨{ app := fun p => {
        f := fun i => (f.f i).app p
        comm := by
          intro i j h x
          have e : f.f i ≫ B.d h = A.d h ≫ f.f j := by
            rw [← complex_d A h, ← complex_d B h]
            exact f.comm i j
          exact congrArg (fun k : (A.term i).Hom (B.term j) => k.app p x) e }
       map := fun i => (f.f i).map }, rfl⟩

instance : (toComplex S).IsEquivalence where
  essSurj := ⟨fun K => ⟨_, ⟨isoOfComplex K⟩⟩⟩

lemma Hom.quasiIso_iff (f : A.Hom B) :
    QuasiIso f.complex ↔ f.Qiso :=
  ((AbSh.jointIso_stalkFunctor S).quasiIso_iff _).trans
    (forall_congr' fun p => Cx.qiso_toCochain_iff (f.app p))

lemma isStrictlyGE_iff (A : CxSh S) (b : ℤ) :
    A.complex.IsStrictlyGE b ↔ A.IsGE b := by
  rw [CochainComplex.isStrictlyGE_iff]
  simp only [(AbSh.jointIso_stalkFunctor S).isZero_iff, AddCommGrpCat.isZero_iff_subsingleton]
  exact ⟨fun h p i hi => h i hi p, fun h i hi p => h p i hi⟩

lemma plus_iff (A : CxSh S) :
    CochainComplex.plus _ A.complex ↔ A.BoundedBelow :=
  exists_congr (isStrictlyGE_iff A)

variable {J : GrothendieckTopology S.Obj} (h : S.topology = J)

abbrev model (A : CxSh S) : CochainComplex (Sheaf J AddCommGrpCat) ℤ :=
  ((S.abFunctor h).mapHomologicalComplex _).obj A.complex

abbrev Hom.model (f : A.Hom B) : A.model h ⟶ B.model h :=
  ((S.abFunctor h).mapHomologicalComplex _).map f.complex

def toModel : CxSh.{u,v} S ⥤ CochainComplex (Sheaf J AddCommGrpCat) ℤ :=
  toComplex S ⋙ (S.abFunctor h).mapHomologicalComplex _

instance : (toModel h).Faithful := by unfold toModel; infer_instance
instance : (toModel h).Full := by unfold toModel; infer_instance
instance : (toModel h).Additive := by unfold toModel; infer_instance
instance : (toModel.{u,max u v} h).IsEquivalence :=
  ((toComplex S).asEquivalence.trans ((S.abFunctor h).asEquivalence.mapHomologicalComplex _)).isEquivalence_functor

lemma Hom.quasiIso_model_iff (f : A.Hom B) :
    QuasiIso (f.model h) ↔ f.Qiso :=
  (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ _).trans f.quasiIso_iff

lemma isStrictlyGE_model_iff (A : CxSh S) (b : ℤ) :
    (A.model h).IsStrictlyGE b ↔ A.IsGE b :=
  (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff ..).trans (A.isStrictlyGE_iff b)

lemma plus_model_iff (A : CxSh S) :
    CochainComplex.plus _ (A.model h) ↔ A.BoundedBelow :=
  exists_congr (isStrictlyGE_model_iff h A)

end CxSh
end OAI.NumberTheory.Transcendence
