module

public import OAI.NumberTheory.Transcendence.ToposInterop.Complexes
public import OAI.NumberTheory.Transcendence.Geo.Topos.Rpush

/-!
# Raising universes

All our constructions are already natural for universe-polymorphic
maps, and we have functorial lifts with inverse up/down maps.
We also give the comparison on actual sheaves in Mathlib in the case
of lifting within a single target universe there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh
open CategoryTheory
open scoped OAI.NumberTheory.Transcendence.ToposInterop

universe w u v
variable {S : Site.{u}}

@[implicit_reducible]
def raise (A : CxSh.{u,v} S) : CxSh.{u,max v w} S where
  stalk p :=
    { E i := AddCommGrpCat.of (ULift.{w} ((A.stalk p).E i))
      d h := AddEquiv.ulift.symm.toAddMonoidHom.comp
        (((A.stalk p).d h).comp AddEquiv.ulift.toAddMonoidHom)
      d_d h h' x := congrArg ULift.up ((A.stalk p).d_d h h' x.down) }
  sheets i := (A.sheets i).reindex (fun _ => Equiv.ulift.symm)
  additive i := {
    zero := (A.sheets i).good_zero
    add := fun _ _ _ => Sheets.Good.add (a := A.sheets i)
    neg := fun _ _ => Sheets.Good.neg (a := A.sheets i) }
  d_map h := fun _ _ hs => A.d_map h hs

def up (A : CxSh S) : A.Hom (raise.{w} A) where
  app _ := {
    f := fun _ => AddEquiv.ulift.symm.toAddMonoidHom
    comm := fun _ _ => rfl }
  map _ _ _ hs := hs

def down (A : CxSh S) : (raise.{w} A).Hom A where
  app _ := {
    f := fun _ => AddEquiv.ulift.toAddMonoidHom
    comm := fun _ _ => rfl }
  map _ _ _ hs := hs

lemma up_down (A : CxSh S) : (up.{w} A).comp A.down = .id _ := rfl
lemma down_up (A : CxSh S) : (down.{w} A).comp A.up = .id _ := rfl

lemma qiso_down (A : CxSh S) : (down.{w} A).Qiso :=
  fun _ => Cx.Hom.qiso_of_bijective _ (fun _ => Equiv.ulift.bijective)

lemma BoundedBelow.raise {A : CxSh S} (h : A.BoundedBelow) :
    (CxSh.raise.{w} A).BoundedBelow :=
  let ⟨b,hb⟩ := h
  ⟨b, fun p i hi => by
    have := hb p i hi
    change Subsingleton (ULift.{w} _)
    infer_instance⟩

@[implicit_reducible]
def raising (S : Site.{u}) : CxSh.{u,v} S ⥤ CxSh.{u,max v w} S where
  obj := raise
  map {A B} f := (B.up.comp f).comp A.down
  map_id _ := rfl
  map_comp _ _ := rfl

variable {J : GrothendieckTopology S.Obj} (h : S.topology = J)

namespace Raising

def termIso (A : CxSh.{u,v} S) (i) :
    (A.model h).X i ≅ ((raise.{u} A).model h).X i where
  hom := ⟨{
    app U := AddCommGrpCat.ofHom (((up.{u} A).term i).onSection (S.yon U.unop))
    naturality := fun _ _ _ => rfl }⟩
  inv := ⟨{
    app U := AddCommGrpCat.ofHom (((down.{u} A).term i).onSection (S.yon U.unop))
    naturality := fun _ _ _ => rfl }⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

end Raising

def raisingIso (A : CxSh.{u,v} S) :
    A.model h ≅ (raise.{u} A).model h :=
  HomologicalComplex.Hom.isoOfComponents (Raising.termIso h A) (fun i j k => by
    change _ ≫ (S.abFunctor h).map ((raise.{u} A).complex.d i j) =
      (S.abFunctor h).map (A.complex.d i j) ≫ _
    rw [complex_d _ k, complex_d _ k]; rfl)

section

variable {A : CxSh.{u,v} S} {B : CxSh.{u,max u v} S}

/-- Mixed-universe case of `Hom.model`. -/
def Hom.toModel (f : A.Hom B) :
    A.model h ⟶ B.model h :=
  (raisingIso h A).hom ≫ (f.comp A.down).model h

lemma Hom.toModel_eval (f : A.Hom B) (i) (U : S.Objᵒᵖ) :
    ((f.toModel h).f i).hom.app U =
      AddCommGrpCat.ofHom ((f.term i).onSection (S.yon U.unop)) :=
  rfl

lemma Hom.quasiIso_toModel_iff (f : A.Hom B) :
    QuasiIso (f.toModel h) ↔ f.Qiso := by
  unfold toModel
  rw [quasiIso_iff_comp_left, quasiIso_model_iff]
  exact ⟨A.qiso_down.cancel_right, fun q => q.comp A.qiso_down⟩

end

lemma Hom.toModel_square
    {A A' : CxSh.{u,v} S} {B B' : CxSh.{u,max u v} S}
    (g : A.Hom B) (g' : A'.Hom B') (f : A.Hom A') (k : B.Hom B')
    (e : k.comp g = g'.comp f) :
    g.toModel h ≫ k.model h = f.model h ≫ g'.toModel h :=
  congrArg (toModel h) e

end OAI.NumberTheory.Transcendence.CxSh
