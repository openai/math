module

public import OAI.NumberTheory.Transcendence.ToposInterop.DerivedMorphisms
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbSingle
public import OAI.NumberTheory.Transcendence.ToposInterop.Complexes

/-! Comparison on placing a sheaf in a single degree. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.AbSh
open CategoryTheory Limits ToposInterop

universe u v
variable {S : Site.{u}} {J : GrothendieckTopology S.Obj}
variable (h : S.topology = J)

lemma isZero_single (A : AbSh S) {i n : ℤ} (hi : i ≠ n) :
    IsZero ((A.single n).term i) :=
  ((jointIso_stalkFunctor S).isZero_iff).mpr fun _ =>
    (AddCommGrpCat.isZero_iff_subsingleton).mpr (Cx.single.subsingleton hi)

lemma isZero_single_model (A : AbSh S) {i n : ℤ} (hi : i ≠ n) :
    IsZero (((A.single n).model h).X i) :=
  Functor.map_isZero (S.abFunctor h) (A.isZero_single hi)

def singleToModel (A : AbSh S) (n : ℤ) :
    pureAt (A.toSheaf h) n ⟶ (A.single n).model h :=
  (pureComponent_range ((S.abFunctor h).map (single.mk n A))
    ((A.isZero_single_model h (by omega)).eq_of_tgt _ _)).choose

lemma pureComponent_singleToModel (A : AbSh S) (n : ℤ) :
    pureComponent (A.singleToModel h n) = (S.abFunctor h).map (single.mk n A) :=
  (pureComponent_range _ ((A.isZero_single_model h (by omega)).eq_of_tgt _ _)).choose_spec

instance (A : AbSh S) (n : ℤ) : IsIso (A.singleToModel h n) := by
  suffices ∀ i, IsIso ((A.singleToModel h n).f i) from
    HomologicalComplex.Hom.isIso_of_components _
  intro i
  by_cases e : i = n
  · subst i
    have : IsIso (pureComponent (A.singleToModel h n)) := by
      rw [pureComponent_singleToModel]
      have : IsIso (X := A) (Y := (A.single n).term n) (single.mk n A) := ⟨⟨single.val n A n, rfl, rfl⟩⟩
      exact Functor.map_isIso (S.abFunctor h) (single.mk n A)
    unfold pureComponent at this
    exact IsIso.of_isIso_comp_left (pureIso (A.toSheaf h) n).inv _
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ e).isIso
      (A.isZero_single_model h e) _

lemma singleToModel_naturality {A B : AbSh S} (f : A.Hom B) (n : ℤ) :
    (CochainComplex.singleFunctor _ n).map ((S.abFunctor h).map f) ≫ B.singleToModel h n =
      A.singleToModel h n ≫ (f.single n).model h := by
  apply pureComponent_injective
  erw [pureComponent_precomp, pureComponent_comp, pureComponent_singleToModel,
    pureComponent_singleToModel]
  rfl

end OAI.NumberTheory.Transcendence.AbSh
