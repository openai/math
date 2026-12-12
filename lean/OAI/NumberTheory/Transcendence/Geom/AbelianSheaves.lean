module

public import OAI.NumberTheory.Transcendence.ToposInterop.ExactStalks
public import OAI.NumberTheory.Transcendence.Geo.Topos.SkySplit

/-!
# Geometric morphisms and abelian sheaves

Each `Geom` witness gives a geometric morphism, i.e., an adjunction
with left-exact left adjoint. Also the induced adjunction of abelian
sheaves. Under the equivalences with Mathlib sheaves, this gives
geometric morphisms between ordinary Grothendieck topoi.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Geom

open CategoryTheory Limits
open scoped ToposInterop

universe u v w

variable {S : Site.{u}} {T : Site.{v}} (f : Geom S T)

@[implicit_reducible]
def pullFunctor : Sh.{v,w} T ⥤ Sh.{u,w} S where
  obj := f.pullSh
  map := f.pullHom
  map_id _ := rfl
  map_comp _ _ := rfl

@[implicit_reducible]
def pushFunctor : Sh.{u,w} S ⥤ Sh.{v,max u v w} T where
  obj := f.pushSh
  map := f.pushHom
  map_id _ := f.pushHom_id
  map_comp _ _ := f.pushHom_comp _ _

def adjunction : pullFunctor.{u,v,max u v w} f ⊣ f.pushFunctor :=
  Adjunction.mkOfHomEquiv {
    homEquiv A B := f.adj A.sheets B.sheets
    homEquiv_naturality_left_symm _ _ := rfl
    homEquiv_naturality_right a b := f.transpose_unique _ _ (fun p x =>
      (f.counit_pushHom b (f.transpose a (f p) x)).trans
        (congrArg (b.app p) (f.counit_transpose a p x))) }

lemma adjunction_counit (A : Sh.{u,max u v w} S) :
    (adjunction.{u,v,w} f).counit.app A = f.counit A.sheets := rfl

@[implicit_reducible]
def pullAbFunctor : AbSh.{v,w} T ⥤ AbSh.{u,w} S where
  obj := f.pullAb
  map := f.pullAbHom
  map_id _ := rfl
  map_comp _ _ := rfl

instance : f.pullAbFunctor.Additive where
  map_add := rfl

lemma counit_pushAbHom {A : AbSh S} {B : AbSh S} (a : A.Hom B) (p : S.pt) (x) :
    (f.counitAb B).app p ((f.pushAbHom a).app (f p) x) =
      a.app p ((f.counitAb A).app p x) :=
  f.counit_pushHom (a := A.sheets) (b := B.sheets) ⟨_,a.map⟩ x

@[implicit_reducible]
def pushAbFunctor : AbSh.{u,w} S ⥤ AbSh.{v,max u v w} T where
  obj := f.pushAb
  map := f.pushAbHom
  map_id _ := f.pushAb_ext fun p x => f.counit_pushAbHom _ p x
  map_comp a b := f.pushAb_ext fun p x =>
    (f.counit_pushAbHom _ p x).trans ((f.counit_pushAbHom b p _).trans
      (congrArg (b.app p) (f.counit_pushAbHom a p x))).symm

attribute [local implicit_reducible] pullAb

instance : f.pushAbFunctor.Additive where
  map_add {A B} a b := f.pushAb_ext fun p x => by
    change (f.counitAb B).app p ((f.pushAbHom (a+b)).app (f p) x) =
      (f.counitAb B).app p ((f.pushAbHom a).app (f p) x + (f.pushAbHom b).app (f p) x)
    rw [counit_pushAbHom, map_add, counit_pushAbHom, counit_pushAbHom]
    rfl

def abAdjEquiv (A : AbSh T) (B : AbSh S) :
    (f.pullAb A).Hom B ≃ A.Hom (f.pushAb B) where
  toFun := f.transposeAb
  invFun g := (f.counitAb B).comp (f.pullAbHom g)
  left_inv a := AbSh.Hom.ext (funext fun p => AddMonoidHom.ext (f.counit_transposeAb a p))
  right_inv _ := f.pushAb_ext fun p x => f.counit_transposeAb _ p x

def abAdjunction : pullAbFunctor.{u,v,max u v w} f ⊣ f.pushAbFunctor :=
  Adjunction.mkOfHomEquiv {
    homEquiv := f.abAdjEquiv
    homEquiv_naturality_left_symm _ _ := rfl
    homEquiv_naturality_right a b := f.pushAb_ext (fun p x =>
      (f.counit_transposeAb _ p x).trans
        ((f.counit_pushAbHom b p ((f.transposeAb a).app (f p) x)).trans
          (congrArg (b.app p) (f.counit_transposeAb a p x))).symm) }

lemma abAdjunction_counit (A : AbSh.{u,max u v w} S) :
    (abAdjunction.{u,v,w} f).counit.app A = f.counitAb A := rfl

instance : PreservesFiniteLimits (pullFunctor.{u,v,w} f) :=
  ToposInterop.checkLeftExact (Sh.jointIso_stalkFunctor.{u,w} S) _ (fun p => by
    change PreservesFiniteLimits (Sh.stalkFunctor (f p)); infer_instance)

instance : PreservesFiniteColimits (pullFunctor.{u,v,w} f) :=
  ToposInterop.checkRightExact (Sh.jointIso_stalkFunctor.{u,w} S) _ (fun p => by
    change PreservesFiniteColimits (Sh.stalkFunctor (f p)); infer_instance)

instance : PreservesFiniteLimits (pullAbFunctor.{u,v,w} f) :=
  ToposInterop.checkLeftExact (AbSh.jointIso_stalkFunctor.{u,w} S) _ (fun p => by
    change PreservesFiniteLimits (AbSh.stalkFunctor (f p)); infer_instance)

instance : PreservesFiniteColimits (pullAbFunctor.{u,v,w} f) :=
  ToposInterop.checkRightExact (AbSh.jointIso_stalkFunctor.{u,w} S) _ (fun p => by
    change PreservesFiniteColimits (AbSh.stalkFunctor (f p)); infer_instance)

end OAI.NumberTheory.Transcendence.Geom
